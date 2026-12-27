//! Typed high-level IR produced by the checker and consumed by the verifiers
//! and the C back end. All names are resolved; every expression carries its
//! fully inferred type (units included).

use std::collections::{HashMap, HashSet};

use crate::ast::{BinOp, UnOp};
use crate::diag::Span;
use crate::symbols;
use crate::units::{Scale, Unit};

/// What a type parameter is known to be: the bound in `T: Float`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum NumClass {
    Num,
    Signed,
    Int,
    Float,
}

impl NumClass {
    pub const ALL: [&'static str; 4] = ["Num", "Signed", "Int", "Float"];

    pub fn from_name(s: &str) -> Option<NumClass> {
        Some(match s {
            "Num" => NumClass::Num,
            "Signed" => NumClass::Signed,
            "Int" => NumClass::Int,
            "Float" => NumClass::Float,
            _ => return None,
        })
    }

    pub fn name(self) -> &'static str {
        NumClass::ALL[self as usize]
    }

    /// Whether every value of kind `k` belongs to this class.
    pub fn contains(self, k: NumKind) -> bool {
        match self {
            NumClass::Num => true,
            NumClass::Signed => k.is_signed() || k.is_float(),
            NumClass::Int => k.is_int(),
            NumClass::Float => k.is_float(),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum NumKind {
    I8,
    I16,
    I32,
    I64,
    U8,
    U16,
    U32,
    U64,
    F32,
    F64,
    /// An unsuffixed integer literal whose concrete type is not yet fixed.
    IntLit,
    /// An unsuffixed float literal whose concrete type is not yet fixed.
    FloatLit,
    /// A type parameter, in the body of a generic item.
    Param(u32, NumClass),
}

impl NumKind {
    pub fn from_name(s: &str) -> Option<NumKind> {
        Some(match s {
            "i8" => NumKind::I8,
            "i16" => NumKind::I16,
            "i32" => NumKind::I32,
            "i64" => NumKind::I64,
            "u8" => NumKind::U8,
            "u16" => NumKind::U16,
            "u32" => NumKind::U32,
            "u64" => NumKind::U64,
            "f32" => NumKind::F32,
            "f64" => NumKind::F64,
            _ => return None,
        })
    }

    pub fn name(self) -> &'static str {
        match self {
            NumKind::I8 => "i8",
            NumKind::I16 => "i16",
            NumKind::I32 => "i32",
            NumKind::I64 => "i64",
            NumKind::U8 => "u8",
            NumKind::U16 => "u16",
            NumKind::U32 => "u32",
            NumKind::U64 => "u64",
            NumKind::F32 => "f32",
            NumKind::F64 => "f64",
            NumKind::IntLit => "{integer}",
            NumKind::FloatLit => "{float}",
            NumKind::Param(id, _) => symbols::name(id),
        }
    }

    pub fn is_float(self) -> bool {
        matches!(self, NumKind::F32 | NumKind::F64 | NumKind::FloatLit | NumKind::Param(_, NumClass::Float))
    }

    /// Known to be an integer: `T: Num` is neither an integer nor a float.
    pub fn is_int(self) -> bool {
        match self {
            NumKind::Param(_, c) => c == NumClass::Int,
            k => !k.is_float(),
        }
    }

    pub fn is_soft(self) -> bool {
        matches!(self, NumKind::IntLit | NumKind::FloatLit)
    }

    pub fn is_signed(self) -> bool {
        matches!(
            self,
            NumKind::I8
                | NumKind::I16
                | NumKind::I32
                | NumKind::I64
                | NumKind::IntLit
                | NumKind::Param(_, NumClass::Signed)
        )
    }

    pub fn allows_units(self) -> bool {
        !matches!(self, NumKind::I8 | NumKind::I16 | NumKind::U8 | NumKind::U16 | NumKind::U32 | NumKind::U64)
    }

    /// The concrete kind an unconstrained literal defaults to.
    pub fn defaulted(self) -> NumKind {
        match self {
            NumKind::IntLit => NumKind::I32,
            NumKind::FloatLit => NumKind::F64,
            k => k,
        }
    }

    pub fn size(self) -> u64 {
        match self.defaulted() {
            NumKind::I8 | NumKind::U8 => 1,
            NumKind::I16 | NumKind::U16 => 2,
            NumKind::I32 | NumKind::U32 | NumKind::F32 => 4,
            _ => 8,
        }
    }

    /// Inclusive value range of an integer kind.
    pub fn int_range(self) -> (i128, i128) {
        match self.defaulted() {
            NumKind::I8 => (i8::MIN as i128, i8::MAX as i128),
            NumKind::I16 => (i16::MIN as i128, i16::MAX as i128),
            NumKind::I32 => (i32::MIN as i128, i32::MAX as i128),
            NumKind::I64 => (i64::MIN as i128, i64::MAX as i128),
            NumKind::U8 => (0, u8::MAX as i128),
            NumKind::U16 => (0, u16::MAX as i128),
            NumKind::U32 => (0, u32::MAX as i128),
            NumKind::U64 => (0, u64::MAX as i128),
            _ => (i128::MIN, i128::MAX),
        }
    }
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Type {
    Num(NumKind, Unit),
    Bool,
    Str,
    Void,
    Never,
    Struct(usize),
    Enum(usize),
    Fsm(usize),
    Array(Box<Type>, u64),
    RingBuf(Box<Type>, u64),
    Option(Box<Type>),
    Result(Box<Type>, Box<Type>),
    /// A type parameter without a bound, in the body of a generic item.
    Param(u32),
    /// Poison type after an error; compatible with everything.
    Error,
}

impl Type {
    /// Values passed/returned in memory rather than registers.
    pub fn is_aggregate(&self) -> bool {
        matches!(self, Type::Struct(_) | Type::Array(..) | Type::RingBuf(..) | Type::Option(_) | Type::Result(..))
    }

    pub fn num(k: NumKind) -> Type {
        Type::Num(k, Unit::DIMENSIONLESS)
    }

    pub fn is_error(&self) -> bool {
        matches!(self, Type::Error)
    }

    pub fn is_soft(&self) -> bool {
        match self {
            Type::Num(k, _) => k.is_soft(),
            Type::Array(t, _) | Type::RingBuf(t, _) | Type::Option(t) => t.is_soft(),
            Type::Result(a, b) => a.is_soft() || b.is_soft(),
            _ => false,
        }
    }

    /// Replace every soft literal kind with its default.
    pub fn defaulted(&self) -> Type {
        match self {
            Type::Num(k, u) => Type::Num(k.defaulted(), *u),
            Type::Array(t, n) => Type::Array(Box::new(t.defaulted()), *n),
            Type::RingBuf(t, n) => Type::RingBuf(Box::new(t.defaulted()), *n),
            Type::Option(t) => Type::Option(Box::new(t.defaulted())),
            Type::Result(a, b) => Type::Result(Box::new(a.defaulted()), Box::new(b.defaulted())),
            t => t.clone(),
        }
    }

    pub fn int_kind(&self) -> Option<NumKind> {
        match self {
            Type::Num(k, _) if k.is_int() => Some(*k),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LocalKind {
    Param,
    Let,
    PatBind,
    ForVar,
}

#[derive(Clone, Debug)]
pub struct Local {
    pub name: String,
    pub ty: Type,
    pub mutable: bool,
    /// `mut` parameters are passed by reference.
    pub by_ref: bool,
    pub kind: LocalKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct StructDef {
    pub name: String,
    pub fields: Vec<(String, Type)>,
    pub span: Span,
    /// Mentions a parameter of a generic item: it only exists for the checker.
    pub generic: bool,
}

#[derive(Clone, Debug)]
pub struct EnumDef {
    pub name: String,
    pub variants: Vec<String>,
    pub span: Span,
}

/// The transition proof keeps sets of states in a `u64`.
pub const MAX_STATES: usize = 64;

#[derive(Clone, Debug)]
pub struct FsmDef {
    pub name: String,
    pub states: Vec<String>,
    pub state_spans: Vec<Span>,
    pub initial: usize,
    pub terminal: Vec<bool>,
    pub succ: Vec<Vec<usize>>,
    pub span: Span,
}

impl FsmDef {
    pub fn state_index(&self, name: &str) -> Option<usize> {
        self.states.iter().position(|s| s == name)
    }

    /// The states in `bits`, as `A | B`.
    pub fn show(&self, bits: u64) -> String {
        let names: Vec<&str> =
            self.states.iter().enumerate().filter(|(i, _)| bits & (1 << i) != 0).map(|(_, s)| s.as_str()).collect();
        names.join(" | ")
    }

    pub fn all_states(&self) -> u64 {
        if self.states.len() >= 64 {
            u64::MAX
        } else {
            (1u64 << self.states.len()) - 1
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum ConstVal {
    Int(i128),
    Float(f64),
    Bool(bool),
    Struct(Vec<ConstVal>),
    Array(Vec<ConstVal>),
    Enum(usize),
    None,
    Some(Box<ConstVal>),
    /// `RingBuf::new()`
    EmptyRing,
}

#[derive(Clone, Debug)]
pub struct ConstDef {
    pub name: String,
    pub ty: Type,
    pub value: ConstVal,
    pub span: Span,
}

#[derive(Clone, Debug, Default)]
pub struct FnAttrs {
    pub realtime: bool,
    pub stack_max: Option<(u64, Span)>,
    pub task_rate_hz: Option<f64>,
    pub is_task: bool,
    /// `@isr(priority = N)`: an interrupt handler at priority `N` (higher preempts lower).
    pub isr_priority: Option<u32>,
    /// `@isr(.., rate = X)`: the interrupt comes at most this often.
    pub isr_rate_hz: Option<f64>,
    /// `@wcet_max(N)`: fn — verified worst-case execution time budget in
    /// cycles; extern — its declared worst case.
    pub wcet_max: Option<(u64, Span)>,
    /// `@test`: only there for `tyc test`.
    pub test: bool,
}

/// Code that something other than Tachyon code starts: `main`, a task or an
/// interrupt handler. Those of equal `priority` do not preempt each other.
#[derive(Clone, Copy, Debug)]
pub struct Context {
    pub func: usize,
    /// 0 = `main`, 1 = task, 2 = handler; then the rate or priority number.
    pub priority: (u8, f64),
    /// How often it runs, at most, if known.
    pub rate_hz: Option<f64>,
}

impl Program {
    /// `main` and every task and handler, lowest priority first.
    pub fn contexts(&self) -> Vec<Context> {
        let mut out: Vec<Context> =
            self.main.iter().map(|&func| Context { func, priority: (0, 0.0), rate_hz: None }).collect();
        for (func, d) in self.fns.iter().enumerate() {
            if let Some(p) = d.attrs.isr_priority {
                out.push(Context { func, priority: (2, p as f64), rate_hz: d.attrs.isr_rate_hz });
            } else if d.attrs.is_task {
                let rate = d.attrs.task_rate_hz;
                out.push(Context { func, priority: (1, rate.unwrap_or(0.0)), rate_hz: rate });
            }
        }
        out.sort_by(|a, b| a.priority.0.cmp(&b.priority.0).then(a.priority.1.total_cmp(&b.priority.1)));
        out
    }

    /// `` task `f` (100 Hz) ``
    pub fn describe_context(&self, func: usize) -> String {
        let f = &self.fns[func];
        match (f.attrs.isr_priority, f.attrs.task_rate_hz) {
            (Some(p), _) => format!("handler `{}` (priority {})", f.name, p),
            (_, Some(hz)) if f.attrs.is_task => format!("task `{}` ({} Hz)", f.name, hz),
            _ => format!("`{}`", f.name),
        }
    }
}

/// `static mut` global state.
#[derive(Clone, Debug)]
pub struct StaticDef {
    pub name: String,
    pub ty: Type,
    pub value: ConstVal,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct ParamSig {
    pub name: String,
    pub ty: Type,
    pub mutable: bool,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct FnDef {
    pub name: String,
    pub name_span: Span,
    pub params: Vec<ParamSig>,
    pub ret: Type,
    pub contracts: Vec<Contract>,
    pub attrs: FnAttrs,
    pub is_extern: bool,
    pub span: Span,
    /// For an instance of a generic function, the code that first asked for it.
    pub instance_of: Option<Span>,
    /// Locals; the first `params.len()` entries are the parameters.
    pub locals: Vec<Local>,
    pub body: Option<Block>,
}

impl FnDef {
    /// A test itself, not a helper of tests.
    pub fn is_test_case(&self) -> bool {
        self.attrs.test && self.params.is_empty() && self.ret == Type::Void && self.instance_of.is_none()
    }
}

/// States that a function accepts and leaves behind (`where p.m in A -> B`).
#[derive(Clone, Debug)]
pub struct Contract {
    pub param: usize,
    /// Fields from the parameter to the fsm.
    pub path: Vec<PathElem>,
    pub fsm: usize,
    /// Bitsets of states; `exit` is absent if nothing is promised.
    pub entry: u64,
    pub exit: Option<u64>,
    /// The place as written.
    pub shown: String,
    pub span: Span,
}

impl Contract {
    pub fn same(&self, o: &Contract) -> bool {
        (self.param, &self.path, self.entry, self.exit) == (o.param, &o.path, o.entry, o.exit)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Builtin {
    Abs,
    Min,
    Max,
    Clamp,
    Sqrt,
    Sin,
    Cos,
    Tan,
    Atan2,
}

impl Builtin {
    pub fn from_name(s: &str) -> Option<Builtin> {
        Some(match s {
            "abs" => Builtin::Abs,
            "min" => Builtin::Min,
            "max" => Builtin::Max,
            "clamp" => Builtin::Clamp,
            "sqrt" => Builtin::Sqrt,
            "sin" => Builtin::Sin,
            "cos" => Builtin::Cos,
            "tan" => Builtin::Tan,
            "atan2" => Builtin::Atan2,
            _ => return None,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Method {
    Value,
    ArrGet,
    ArrSet,
    RbPush,
    RbLen,
    RbCap,
    RbIsEmpty,
    RbIsFull,
    RbGet,
    RbLatest,
    RbAverage,
    RbClear,
    OptIsSome,
    OptIsNone,
    OptUnwrapOr,
    ResIsOk,
    ResIsErr,
    ResUnwrapOr,
}

impl Method {
    /// Methods that mutate their receiver (which must then be a mutable place).
    pub fn mutates(self) -> bool {
        matches!(self, Method::ArrSet | Method::RbPush | Method::RbClear)
    }
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub kind: ExprKind,
    pub ty: Type,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Arg {
    pub mutable: bool,
    pub expr: Expr,
}

#[derive(Clone, Debug)]
pub enum Pat {
    Wild,
    Bind(usize),
    Int(i128),
    Bool(bool),
    Enum(usize),
    Fsm(usize),
    None,
    Some(Box<Pat>),
    Ok(Box<Pat>),
    Err(Box<Pat>),
}

impl Pat {
    pub fn irrefutable(&self) -> bool {
        matches!(self, Pat::Wild | Pat::Bind(_))
    }
}

#[derive(Clone, Debug)]
pub struct Arm {
    pub pat: Pat,
    pub body: Expr,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum ExprKind {
    Int(i128),
    Float(f64),
    Bool(bool),
    Str(String),
    Local(usize),
    Const(usize),
    /// A `static mut` global (always a place).
    Static(usize),
    Field(Box<Expr>, usize),
    Index(Box<Expr>, Box<Expr>),
    Unary(UnOp, Box<Expr>),
    Binary(BinOp, Box<Expr>, Box<Expr>),
    Assign(Box<Expr>, Box<Expr>),
    /// `place -> State` (fsm id, state index)
    Transition(Box<Expr>, usize, usize),
    Call(usize, Vec<Arg>),
    Builtin(Builtin, Vec<Expr>),
    Print {
        newline: bool,
        /// Reports a failed `assert`; the text is for `testing::Outcome`.
        failure: bool,
        pieces: Vec<String>,
        args: Vec<Expr>,
    },
    Trace(String, Box<Expr>),
    Method(Method, Box<Expr>, Vec<Expr>),
    /// Unit rescale by an exact constant factor.
    Convert(Box<Expr>, Scale),
    /// A `const` parameter, in the body of a generic item; see `symbols`.
    Length(u64),
    /// Numeric cast to `self.ty`.
    Cast(Box<Expr>),
    StructLit(usize, Vec<Expr>),
    ArrayLit(Vec<Expr>),
    ArrayRepeat(Box<Expr>, u64),
    EnumVariant(usize, usize),
    FsmState(usize, usize),
    FsmNew(usize),
    Some(Box<Expr>),
    None,
    Ok(Box<Expr>),
    Err(Box<Expr>),
    RingNew,
    If(Box<Expr>, Box<Block>, Option<Box<Expr>>),
    Match(Box<Expr>, Vec<Arm>),
    Block(Box<Block>),
    Try(Box<Expr>),
    Return(Option<Box<Expr>>),
    Break,
    Continue,
    Error,
}

#[derive(Clone, Debug)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub tail: Option<Box<Expr>>,
    pub ty: Type,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum Stmt {
    Let(usize, Expr),
    Expr(Expr),
    While {
        cond: Expr,
        body: Block,
        span: Span,
    },
    For {
        var: usize,
        start: Expr,
        end: Expr,
        body: Block,
        const_bounds: Option<(i128, i128)>,
        span: Span,
    },
    Loop {
        max: Option<u64>,
        body: Block,
        span: Span,
    },
    /// `critical { .. }`: interrupts disabled for the duration of the block.
    Critical {
        body: Block,
        span: Span,
    },
}

#[derive(Clone, Debug, Default)]
pub struct Program {
    pub structs: Vec<StructDef>,
    pub enums: Vec<EnumDef>,
    pub fsms: Vec<FsmDef>,
    pub consts: Vec<ConstDef>,
    pub statics: Vec<StaticDef>,
    pub fns: Vec<FnDef>,
    pub main: Option<usize>,
}

/// Target description for the stack frame model.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Target {
    pub name: &'static str,
    pub ptr_size: u64,
    pub frame_overhead: u64,
    pub stack_align: u64,
    /// Worst-case padding a compiler may add to realign the stack for wide
    /// vector stores (e.g. AVX-512 realigns frames to 64 bytes).
    pub realign_slack: u64,
    /// Stack used below the calling frame by each class of library call.
    pub soft_stack: u64,
    pub math_stack: u64,
    pub trig32_stack: u64,
    pub trig64_stack: u64,
    /// Used by the port's `tyrt_irq_save` and `tyrt_irq_restore`.
    pub hook_stack: u64,
    /// Pushed by the processor when an interrupt is taken; `None` if this is
    /// not a target with interrupts.
    pub interrupt_entry: Option<u64>,
}

/// Library routine the C compiler may call to evaluate one operation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LibCall {
    None,
    /// `f64` arithmetic, 64-bit division and conversions: libgcc on Cortex-M,
    /// plain instructions on a 64-bit host.
    Soft,
    /// `sqrt`, `atan2`, `fmod`.
    Math,
    /// `sin` / `cos` / `tan`, whose argument reduction needs a large frame.
    Trig32,
    Trig64,
}

/// The library call needed by the node `e` itself, not by its operands.
pub fn lib_call(e: &Expr) -> LibCall {
    let kind = |t: &Type| match t {
        Type::Num(k, _) => Some(k.defaulted()),
        _ => None,
    };
    let is_f64 = |t: &Type| kind(t) == Some(NumKind::F64);
    let is_float = |t: &Type| kind(t).is_some_and(|k| k.is_float());
    let wide_int = |t: &Type| kind(t).is_some_and(|k| k.is_int() && k.size() == 8);
    let soft = |yes: bool| if yes { LibCall::Soft } else { LibCall::None };
    match &e.kind {
        ExprKind::Binary(op, l, _) => match op {
            BinOp::And | BinOp::Or => LibCall::None,
            BinOp::Rem if is_float(&l.ty) => LibCall::Math,
            BinOp::Div | BinOp::Rem => soft(is_f64(&l.ty) || wide_int(&l.ty)),
            _ => soft(is_f64(&l.ty)),
        },
        ExprKind::Convert(..) => soft(is_f64(&e.ty)),
        ExprKind::Cast(x) => {
            // float -> int goes through a `double` helper
            let to_int = is_float(&x.ty) && !is_float(&e.ty);
            let from_wide = wide_int(&x.ty) && is_float(&e.ty);
            soft(to_int || from_wide || is_f64(&x.ty) != is_f64(&e.ty))
        }
        ExprKind::Trace(..) => LibCall::Soft, // records a `double`
        ExprKind::Method(Method::RbAverage, r, _) => soft(matches!(&r.ty, Type::RingBuf(t, _) if is_f64(t))),
        ExprKind::Builtin(b, args) => {
            let wide = args.first().is_some_and(|a| is_f64(&a.ty));
            match b {
                Builtin::Sin | Builtin::Cos | Builtin::Tan if wide => LibCall::Trig64,
                Builtin::Sin | Builtin::Cos | Builtin::Tan => LibCall::Trig32,
                Builtin::Sqrt | Builtin::Atan2 => LibCall::Math,
                Builtin::Abs => LibCall::None,
                Builtin::Min | Builtin::Max | Builtin::Clamp => soft(wide),
            }
        }
        _ => LibCall::None,
    }
}

impl Target {
    /// AAPCS: worst-case prologue `push {r4-r11, lr}` (36 B) rounded to 8.
    ///
    /// Library costs are measured on newlib and libgcc (`tests/target.rs`) and
    /// rounded up; `sinf` alone needs about 480 B to reduce large arguments.
    pub const CORTEX_M: Target = Target {
        name: "cortex-m",
        ptr_size: 4,
        frame_overhead: 40,
        stack_align: 8,
        realign_slack: 0,
        soft_stack: 96,
        math_stack: 128,
        trig32_stack: 512,
        trig64_stack: 896,
        hook_stack: 32,
        // the frame with floating-point registers (26 words), and one word to
        // align it to 8 bytes
        interrupt_entry: Some(108),
    };
    /// SysV x86-64 / AAPCS64: return address + all callee-saved GPRs; frames may
    /// be realigned to 64 bytes for AVX-512 stores (x86-64-v4).
    pub const HOST: Target = Target {
        name: "host",
        ptr_size: 8,
        frame_overhead: 64,
        stack_align: 64,
        realign_slack: 64,
        soft_stack: 0,
        math_stack: 256,
        trig32_stack: 256,
        trig64_stack: 256,
        hook_stack: 0,
        interrupt_entry: None,
    };

    pub fn lib_stack(&self, c: LibCall) -> u64 {
        match c {
            LibCall::None => 0,
            LibCall::Soft => self.soft_stack,
            LibCall::Math => self.math_stack,
            LibCall::Trig32 => self.trig32_stack,
            LibCall::Trig64 => self.trig64_stack,
        }
    }

    pub fn from_name(s: &str) -> Option<Target> {
        match s {
            "cortex-m" | "cortex-m4" | "thumbv7em" => Some(Target::CORTEX_M),
            "host" | "x86_64" | "aarch64" => Some(Target::HOST),
            _ => None,
        }
    }
}

/// More bytes than any target has: larger types all count as this large.
pub const MAX_SIZE: u64 = 1 << 40;

pub fn align_up(v: u64, a: u64) -> u64 {
    if a <= 1 {
        v
    } else {
        v.div_ceil(a) * a
    }
}

impl Program {
    /// Source-level spelling of a type, units included.
    pub fn ty_str(&self, t: &Type) -> String {
        match t {
            // `T` stands for a type with its unit, and `T[1/s]` for `T` times `1/s`
            Type::Num(k @ NumKind::Param(id, _), u) => match u.try_div(&symbols::own_unit(*id)) {
                Some(rest) if rest.is_dimensionless() => k.name().to_string(),
                rest => format!("{}[{}]", k.name(), rest.unwrap_or(*u)),
            },
            Type::Num(k, u) => {
                if u.is_dimensionless() {
                    k.name().to_string()
                } else {
                    format!("{}[{}]", k.name(), u)
                }
            }
            Type::Bool => "bool".into(),
            Type::Str => "str".into(),
            Type::Void => "()".into(),
            Type::Never => "!".into(),
            Type::Struct(i) => self.structs[*i].name.clone(),
            Type::Enum(i) => self.enums[*i].name.clone(),
            Type::Fsm(i) => self.fsms[*i].name.clone(),
            Type::Array(t, n) => format!("Array<{}, {}>", self.ty_str(t), symbols::show_length(*n)),
            Type::RingBuf(t, n) => format!("RingBuf<{}, {}>", self.ty_str(t), symbols::show_length(*n)),
            Type::Option(t) => format!("Option<{}>", self.ty_str(t)),
            Type::Result(a, b) => format!("Result<{}, {}>", self.ty_str(a), self.ty_str(b)),
            Type::Param(id) => symbols::name(*id).into(),
            Type::Error => "{error}".into(),
        }
    }

    /// (size, align) in bytes, mirroring the C layout of the emitted type.
    /// Sizes stop at `MAX_SIZE`, so that sums of them cannot overflow.
    pub fn layout(&self, t: &Type, target: &Target) -> (u64, u64) {
        self.layout_in(t, target, &mut HashMap::new())
    }

    /// `known` holds the structs done so far: each is laid out once, however
    /// often it occurs.
    fn layout_in(&self, t: &Type, target: &Target, known: &mut HashMap<usize, (u64, u64)>) -> (u64, u64) {
        let (size, align) = match t {
            Type::Num(k, _) => {
                let s = k.size();
                (s, s)
            }
            Type::Bool => (1, 1),
            Type::Str => (target.ptr_size, target.ptr_size),
            Type::Void | Type::Never | Type::Error | Type::Param(_) => (0, 1),
            Type::Enum(_) | Type::Fsm(_) => (4, 4),
            Type::Struct(i) => {
                if let Some(l) = known.get(i) {
                    return *l;
                }
                let mut off = 0;
                let mut al = 1;
                for (_, ft) in &self.structs[*i].fields {
                    let (s, a) = self.layout_in(ft, target, known);
                    off = align_up(off, a) + s;
                    al = al.max(a);
                }
                let l = (align_up(off.max(1), al).min(MAX_SIZE), al);
                known.insert(*i, l);
                l
            }
            Type::Array(e, n) => {
                let (s, a) = self.layout_in(e, target, known);
                (align_up(s.saturating_mul(*n).min(MAX_SIZE), a).max(1), a)
            }
            Type::RingBuf(e, n) => {
                let (s, a) = self.layout_in(e, target, known);
                let al = a.max(4);
                (align_up(s.saturating_mul(*n).min(MAX_SIZE) + 8, al), al)
            }
            Type::Option(e) => {
                let (s, a) = self.layout_in(e, target, known);
                let s = s.max(1);
                (align_up(align_up(1, a) + s, a), a)
            }
            Type::Result(ok, err) => {
                let (s1, a1) = self.layout_in(ok, target, known);
                let (s2, a2) = self.layout_in(err, target, known);
                let al = a1.max(a2).max(1);
                let off = align_up(1, a1) + s1.max(1);
                let off = align_up(off, a2) + s2.max(1);
                (align_up(off, al), al)
            }
        };
        (size.min(MAX_SIZE), align)
    }

    /// Whether a type contains an fsm value anywhere (by value).
    pub fn contains_fsm(&self, t: &Type) -> bool {
        self.fsm_within(t, &mut HashSet::new())
    }

    fn fsm_within(&self, t: &Type, seen: &mut HashSet<usize>) -> bool {
        match t {
            Type::Fsm(_) => true,
            Type::Struct(i) => {
                seen.insert(*i) && self.structs[*i].fields.iter().any(|(_, ft)| self.fsm_within(ft, seen))
            }
            Type::Array(e, _) | Type::RingBuf(e, _) | Type::Option(e) => self.fsm_within(e, seen),
            Type::Result(a, b) => self.fsm_within(a, seen) || self.fsm_within(b, seen),
            _ => false,
        }
    }
}

// ------------------------------------------------------------------ places

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum PathElem {
    Field(usize),
    /// `Some(i)` for a statically known index, `None` for a dynamic one.
    Index(Option<i128>),
}

/// What a place is rooted at.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Root {
    Local(usize),
    Static(usize),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Place {
    pub root: Root,
    pub path: Vec<PathElem>,
}

impl Place {
    /// Two places overlap if one is a prefix of the other (dynamic indices
    /// overlap every index).
    pub fn overlaps(&self, other: &Place) -> bool {
        if self.root != other.root {
            return false;
        }
        for (a, b) in self.path.iter().zip(other.path.iter()) {
            match (a, b) {
                (PathElem::Field(x), PathElem::Field(y)) if x != y => return false,
                (PathElem::Index(Some(x)), PathElem::Index(Some(y))) if x != y => return false,
                _ => {}
            }
        }
        true
    }
}

/// The place denoted by an expression, if it is one.
pub fn place_of(e: &Expr) -> Option<Place> {
    match &e.kind {
        ExprKind::Local(id) => Some(Place { root: Root::Local(*id), path: Vec::new() }),
        ExprKind::Static(id) => Some(Place { root: Root::Static(*id), path: Vec::new() }),
        ExprKind::Field(b, i) => {
            let mut p = place_of(b)?;
            p.path.push(PathElem::Field(*i));
            Some(p)
        }
        ExprKind::Index(b, idx) => {
            let mut p = place_of(b)?;
            let k = match idx.kind {
                ExprKind::Int(v) => Some(v),
                _ => None,
            };
            p.path.push(PathElem::Index(k));
            Some(p)
        }
        _ => None,
    }
}

/// Every maximal place read (or written) by an expression.
pub fn places_accessed(e: &Expr, out: &mut Vec<(Place, Span)>) {
    if let Some(p) = place_of(e) {
        out.push((p, e.span));
        // index expressions inside the place are also reads
        let mut cur = e;
        loop {
            match &cur.kind {
                ExprKind::Field(b, _) => cur = b,
                ExprKind::Index(b, i) => {
                    places_accessed(i, out);
                    cur = b;
                }
                _ => break,
            }
        }
        return;
    }
    visit_children(e, &mut |c| places_accessed(c, out));
}

/// Calls `f` on every direct sub-expression of `e` (statement bodies included).
pub fn visit_children<'e>(e: &'e Expr, f: &mut dyn FnMut(&'e Expr)) {
    match &e.kind {
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::Local(_)
        | ExprKind::Const(_)
        | ExprKind::Static(_)
        | ExprKind::EnumVariant(..)
        | ExprKind::FsmState(..)
        | ExprKind::FsmNew(_)
        | ExprKind::None
        | ExprKind::RingNew
        | ExprKind::Break
        | ExprKind::Continue
        | ExprKind::Length(_)
        | ExprKind::Error => {}
        ExprKind::Field(b, _) => f(b),
        ExprKind::Index(a, b) | ExprKind::Binary(_, a, b) | ExprKind::Assign(a, b) => {
            f(a);
            f(b)
        }
        ExprKind::Unary(_, a)
        | ExprKind::Transition(a, ..)
        | ExprKind::Trace(_, a)
        | ExprKind::Convert(a, _)
        | ExprKind::Cast(a)
        | ExprKind::ArrayRepeat(a, _)
        | ExprKind::Some(a)
        | ExprKind::Ok(a)
        | ExprKind::Err(a)
        | ExprKind::Try(a) => f(a),
        ExprKind::Call(_, args) => args.iter().for_each(|a| f(&a.expr)),
        ExprKind::Builtin(_, args) | ExprKind::StructLit(_, args) | ExprKind::ArrayLit(args) => args.iter().for_each(f),
        ExprKind::Print { args, .. } => args.iter().for_each(f),
        ExprKind::Method(_, r, args) => {
            f(r);
            args.iter().for_each(f)
        }
        ExprKind::If(c, t, e2) => {
            f(c);
            visit_block(t, f);
            if let Some(e2) = e2 {
                f(e2)
            }
        }
        ExprKind::Match(s, arms) => {
            f(s);
            arms.iter().for_each(|a| f(&a.body))
        }
        ExprKind::Block(b) => visit_block(b, f),
        ExprKind::Return(v) => {
            if let Some(v) = v {
                f(v)
            }
        }
    }
}

/// Visits the expressions of `b` and of its nested blocks. This drops the
/// statements themselves: an analysis of loops or `critical` must walk blocks
/// on its own.
pub fn visit_block<'e>(b: &'e Block, f: &mut dyn FnMut(&'e Expr)) {
    for s in &b.stmts {
        match s {
            Stmt::Let(_, e) | Stmt::Expr(e) => f(e),
            Stmt::While { cond, body, .. } => {
                f(cond);
                visit_block(body, f);
            }
            Stmt::For { start, end, body, .. } => {
                f(start);
                f(end);
                visit_block(body, f);
            }
            Stmt::Loop { body, .. } | Stmt::Critical { body, .. } => visit_block(body, f),
        }
    }
    if let Some(t) = &b.tail {
        f(t);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn place_overlap() {
        let a = Place { root: Root::Local(0), path: vec![PathElem::Field(0)] };
        let b = Place { root: Root::Local(0), path: vec![PathElem::Field(1)] };
        let whole = Place { root: Root::Local(0), path: vec![] };
        assert!(!a.overlaps(&b));
        assert!(a.overlaps(&whole));
        let i1 = Place { root: Root::Local(1), path: vec![PathElem::Index(Some(1))] };
        let i2 = Place { root: Root::Local(1), path: vec![PathElem::Index(Some(2))] };
        let idyn = Place { root: Root::Local(1), path: vec![PathElem::Index(None)] };
        assert!(!i1.overlaps(&i2));
        assert!(i1.overlaps(&idyn));
    }
}
