//! Untyped abstract syntax tree produced by the parser.

use crate::diag::Span;

#[derive(Debug, Clone)]
pub struct Program {
    pub items: Vec<Item>,
}

#[derive(Debug, Clone)]
pub enum Item {
    Fn(FnDecl),
    Extern(ExternDecl),
    Struct(StructDecl),
    Enum(EnumDecl),
    Const(ConstDecl),
    Fsm(FsmDecl),
    Import(ImportDecl),
    Impl(ImplDecl),
    Trait(TraitDecl),
    Static(StaticDecl),
}

/// `static mut NAME: T = const_expr;` — mutable global state shared between
/// `main`, tasks and interrupt handlers.
#[derive(Debug, Clone)]
pub struct StaticDecl {
    pub attrs: Vec<Attr>,
    pub public: bool,
    pub name: Ident,
    pub ty: TypeExpr,
    pub value: Expr,
    pub span: Span,
}

/// `impl Type { fn .. }` — methods (first parameter `self` / `mut self`)
/// and associated functions of a struct, enum or fsm of the same module.
#[derive(Debug, Clone)]
pub struct ImplDecl {
    /// `impl Trait<..> for`
    pub of: Option<Bound>,
    /// Another module, as in `impl Trait for lidar::Tf02`.
    pub module: Option<Ident>,
    pub target: Ident,
    /// The parameters of a generic target, repeated: `impl Filter<T, [U]>`.
    pub args: Vec<GenericArg>,
    /// A unit after the target, which is an error.
    pub unit: Option<Span>,
    pub fns: Vec<FnDecl>,
    pub span: Span,
}

/// `trait Sensor<[U]> { fn read(mut self) -> f32[U]; }`
#[derive(Debug, Clone)]
pub struct TraitDecl {
    pub attrs: Vec<Attr>,
    pub public: bool,
    pub name: Ident,
    pub generics: Vec<GenericParam>,
    /// Those with a body are the default for types that do not define them.
    pub fns: Vec<FnDecl>,
    pub span: Span,
}

/// `import a::b::c [as x];` — loads `a/b/c.ty` relative to the root file.
#[derive(Debug, Clone)]
pub struct ImportDecl {
    pub path: Vec<Ident>,
    pub alias: Option<Ident>,
    pub span: Span,
}

impl ImportDecl {
    /// The name the importing module uses for the imported one.
    pub fn local_name(&self) -> &Ident {
        self.alias.as_ref().unwrap_or_else(|| self.path.last().expect("empty import path"))
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Ident {
    pub name: String,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct Attr {
    pub name: Ident,
    pub args: Vec<AttrArg>,
    pub has_parens: bool,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct AttrArg {
    pub key: Option<Ident>,
    pub value: Expr,
}

#[derive(Debug, Clone)]
pub struct Param {
    pub mutable: bool,
    pub name: Ident,
    pub ty: TypeExpr,
    pub span: Span,
}

/// `place in A | B -> C`, one part of a function's `where` clause.
#[derive(Debug, Clone)]
pub struct StateClause {
    /// A parameter and the fields that lead to the fsm.
    pub place: Vec<Ident>,
    /// States accepted on entry; `None` for `_`.
    pub entry: Option<Vec<Vec<Ident>>>,
    /// States promised on return, if any.
    pub exit: Option<Vec<Vec<Ident>>>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct FnDecl {
    pub attrs: Vec<Attr>,
    pub public: bool,
    /// The first parameter is the receiver `self` / `mut self`.
    pub has_self: bool,
    pub name: Ident,
    pub generics: Vec<GenericParam>,
    pub params: Vec<Param>,
    pub ret: Option<TypeExpr>,
    pub states: Vec<StateClause>,
    /// Absent only in a trait.
    pub body: Option<Block>,
    pub span: Span,
}

impl FnDecl {
    /// Only there for `tyc test`.
    pub fn is_test(&self) -> bool {
        self.attrs.iter().any(|a| a.name.name == "test")
    }

    /// A test itself, not a helper of tests.
    pub fn is_test_case(&self) -> bool {
        self.is_test() && self.params.is_empty() && self.ret.is_none()
    }
}

#[derive(Debug, Clone)]
pub struct ExternDecl {
    pub attrs: Vec<Attr>,
    pub public: bool,
    pub abi: String,
    pub name: Ident,
    pub params: Vec<Param>,
    pub ret: Option<TypeExpr>,
    pub states: Vec<StateClause>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct FieldDecl {
    pub name: Ident,
    pub ty: TypeExpr,
}

#[derive(Debug, Clone)]
pub struct StructDecl {
    pub attrs: Vec<Attr>,
    pub public: bool,
    pub name: Ident,
    pub generics: Vec<GenericParam>,
    pub fields: Vec<FieldDecl>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct EnumDecl {
    pub attrs: Vec<Attr>,
    pub public: bool,
    pub name: Ident,
    pub variants: Vec<Ident>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ConstDecl {
    pub attrs: Vec<Attr>,
    pub public: bool,
    pub name: Ident,
    pub ty: TypeExpr,
    pub value: Expr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct FsmStateDecl {
    pub name: Ident,
    pub terminal: bool,
    pub targets: Vec<Ident>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct FsmDecl {
    pub attrs: Vec<Attr>,
    pub public: bool,
    pub name: Ident,
    pub initial: Ident,
    pub states: Vec<FsmStateDecl>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct TypeExpr {
    pub kind: TypeExprKind,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum TypeExprKind {
    /// `()`
    Void,
    /// `name`, or `module::name` when `module` is set.
    Named { module: Option<Ident>, name: Ident, args: Vec<GenericArg>, unit: Option<UnitExpr> },
}

#[derive(Debug, Clone)]
pub enum GenericArg {
    Type(TypeExpr),
    Int(u128, Span),
    /// `[m/s]`
    Unit(UnitExpr),
}

impl GenericArg {
    pub fn span(&self) -> Span {
        match self {
            GenericArg::Type(t) => t.span,
            GenericArg::Int(_, sp) => *sp,
            GenericArg::Unit(u) => u.span,
        }
    }
}

/// One parameter of a generic item: `T`, `T: Float[1]`, `[U]` or `const N`.
#[derive(Debug, Clone)]
pub struct GenericParam {
    pub name: Ident,
    pub kind: GenericParamKind,
}

#[derive(Debug, Clone)]
pub enum GenericParamKind {
    Type { bounds: Vec<Bound> },
    Unit,
    Const,
}

/// `Float[m/s]` or `sensors::Sensor<[m]>`: what a type must be.
#[derive(Debug, Clone)]
pub struct Bound {
    pub module: Option<Ident>,
    pub name: Ident,
    pub args: Vec<GenericArg>,
    pub unit: Option<UnitExpr>,
    pub span: Span,
}

/// `::<..>` after segment `seg` of a path.
#[derive(Debug, Clone)]
pub struct PathArgs {
    pub seg: usize,
    pub args: Vec<GenericArg>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct UnitExpr {
    pub kind: UnitExprKind,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum UnitExprKind {
    One,
    Name(String),
    Mul(Box<UnitExpr>, Box<UnitExpr>),
    Div(Box<UnitExpr>, Box<UnitExpr>),
    Pow(Box<UnitExpr>, i32),
}

#[derive(Debug, Clone)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub tail: Option<Box<Expr>>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum Stmt {
    Let {
        mutable: bool,
        name: Ident,
        ty: Option<TypeExpr>,
        init: Expr,
        span: Span,
    },
    Expr(Expr),
    While {
        cond: Expr,
        body: Block,
        span: Span,
    },
    For {
        var: Ident,
        start: Expr,
        end: Expr,
        body: Block,
        span: Span,
    },
    Loop {
        max: Option<Expr>,
        body: Block,
        span: Span,
    },
    /// `critical { .. }` — runs with interrupts disabled.
    Critical {
        body: Block,
        span: Span,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
}

impl BinOp {
    pub fn symbol(self) -> &'static str {
        match self {
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Mul => "*",
            BinOp::Div => "/",
            BinOp::Rem => "%",
            BinOp::Eq => "==",
            BinOp::Ne => "!=",
            BinOp::Lt => "<",
            BinOp::Le => "<=",
            BinOp::Gt => ">",
            BinOp::Ge => ">=",
            BinOp::And => "&&",
            BinOp::Or => "||",
            BinOp::BitAnd => "&",
            BinOp::BitOr => "|",
            BinOp::BitXor => "^",
            BinOp::Shl => "<<",
            BinOp::Shr => ">>",
        }
    }

    pub fn is_comparison(self) -> bool {
        matches!(self, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnOp {
    Neg,
    Not,
}

#[derive(Debug, Clone)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct CallArg {
    pub mutable: bool,
    pub expr: Expr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct Arm {
    pub pat: Pattern,
    pub body: Expr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum ExprKind {
    Int(u128, Option<UnitExpr>),
    Float(f64, Option<UnitExpr>),
    Bool(bool),
    Str(String),
    Path(Vec<Ident>),
    /// A path with explicit generic arguments: `f::<f32>`, `Type::<f32>::f`.
    GenericPath(Vec<Ident>, Vec<PathArgs>),
    Unary(UnOp, Box<Expr>),
    Binary(BinOp, Box<Expr>, Box<Expr>),
    Assign(Option<BinOp>, Box<Expr>, Box<Expr>),
    Transition(Box<Expr>, Vec<Ident>),
    Call(Box<Expr>, Vec<CallArg>),
    Method {
        recv: Box<Expr>,
        name: Ident,
        /// `x.f::<..>(..)`
        targs: Option<PathArgs>,
        unit: Option<UnitExpr>,
        args: Vec<CallArg>,
    },
    Field(Box<Expr>, Ident),
    Index(Box<Expr>, Box<Expr>),
    /// `Name { .. }`, `module::Name { .. }` or `Name::<f32> { .. }`
    StructLit(Vec<Ident>, Vec<PathArgs>, Vec<(Ident, Expr)>),
    ArrayLit(Vec<Expr>),
    ArrayRepeat(Box<Expr>, Box<Expr>),
    If(Box<Expr>, Block, Option<Box<Expr>>),
    Match(Box<Expr>, Vec<Arm>),
    Block(Block),
    Try(Box<Expr>),
    Cast(Box<Expr>, TypeExpr),
    Return(Option<Box<Expr>>),
    Break,
    Continue,
    /// `()`
    Unit,
}

#[derive(Debug, Clone)]
pub struct Pattern {
    pub kind: PatKind,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum PatKind {
    Wild,
    /// A single identifier: a binding, `None`, or a bare variant/state name.
    Ident(Ident),
    /// `A::B`
    Path(Vec<Ident>),
    /// `Some(p)`, `Ok(p)`, `Err(p)`
    Ctor(Ident, Box<Pattern>),
    Int(i128),
    Bool(bool),
}
