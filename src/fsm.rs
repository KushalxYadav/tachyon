//! Flow-sensitive verification of fsm transitions (E4101).
//!
//! For every fsm-typed place we track the set of states it may hold
//! (a bitset; absent = any state). `match` arms and `==`/`!=` conditions
//! narrow the set, control-flow joins take the union, loops are iterated
//! to a fixpoint. `place -> S` is legal iff every possible current state
//! declares `S` as a successor.

use std::collections::{BTreeMap, HashMap, HashSet};

use crate::ast::{BinOp, UnOp};
use crate::diag::{Diagnostic, Diags, Span};
use crate::hir::*;

type Env = BTreeMap<Place, u64>;
type St = Option<Env>;

fn join(a: St, b: St) -> St {
    match (a, b) {
        (None, x) | (x, None) => x,
        (Some(a), Some(b)) => {
            let mut out = Env::new();
            for (k, va) in &a {
                if let Some(vb) = b.get(k) {
                    out.insert(k.clone(), va | vb);
                }
            }
            Some(out)
        }
    }
}

/// Rounds in which a loop is followed state by state. After that, a place
/// that is still changing is taken to be in any state, so that the analysis
/// always reaches a fixpoint: stopping short of one would prove nothing.
const PRECISE_ROUNDS: usize = 64;

/// Drops what is known about every place that differs between two rounds.
fn widen(old: St, new: St) -> St {
    match (old, new) {
        (Some(old), Some(mut new)) => {
            new.retain(|p, bits| old.get(p) == Some(bits));
            Some(new)
        }
        (_, new) => new,
    }
}

struct LoopFlow {
    breaks: St,
    conts: St,
}

struct Flow<'a> {
    prog: &'a Program,
    f: &'a FnDef,
    diags: &'a mut Diags,
    report: bool,
    /// Where, and which clause (0 for a transition).
    reported: HashSet<(Span, usize)>,
    /// Number of argument values being held during calls.
    held: usize,
    loops: Vec<LoopFlow>,
    /// What holds at the top of each loop, and the rounds it took.
    heads: HashMap<*const Block, (St, usize)>,
}

pub fn verify(prog: &Program, diags: &mut Diags) {
    // a machine can also be passed on without ever being in a variable
    let contracts = prog.fns.iter().any(|f| !f.contracts.is_empty());
    for f in &prog.fns {
        let Some(body) = &f.body else { continue };
        if !contracts && !f.locals.iter().any(|l| prog.contains_fsm(&l.ty)) {
            continue;
        }
        let from = diags.items.len();
        let mut fl = Flow {
            prog,
            f,
            diags,
            report: false,
            reported: HashSet::new(),
            held: 0,
            loops: Vec::new(),
            heads: HashMap::new(),
        };
        let entry: Env = f.contracts.iter().map(|c| (contract_place(c, Root::Local(c.param), &[]), c.entry)).collect();
        // first settle all loops, then check
        for report in [false, true] {
            fl.report = report;
            let end = fl.block(body, Some(entry.clone()));
            fl.leave(&end, None);
        }
        diags.in_instance(from, &f.name, f.instance_of);
    }
}

/// The machine that `c` describes, for an argument at `root` and `path`.
fn contract_place(c: &Contract, root: Root, path: &[PathElem]) -> Place {
    Place { root, path: path.iter().chain(&c.path).cloned().collect() }
}

impl<'a> Flow<'a> {
    /// Control leaves the function, at `at` or at the end of its body: every
    /// machine must be in a state that the `where` clause promises.
    fn leave(&mut self, st: &St, at: Option<Span>) {
        let Some(env) = st else { return };
        for (i, c) in self.f.contracts.iter().enumerate() {
            let Some(exit) = c.exit else { continue };
            let cur = self.lookup(env, &contract_place(c, Root::Local(c.param), &[]), c.fsm);
            if cur & !exit == 0 || !self.report || !self.reported.insert((at.unwrap_or(c.span), i + 1)) {
                continue;
            }
            let def = &self.prog.fsms[c.fsm];
            let place = &c.shown;
            let msg = format!("`{}` may be left in state {}, not {}", place, def.show(cur & !exit), def.show(exit));
            let d = match at {
                Some(sp) => Diagnostic::error("E4108", sp, msg).secondary(c.span, "promised here"),
                None => Diagnostic::error("E4108", c.span, msg).label("not true at the end of the function"),
            };
            self.diags.push(d.note(format!("at this point `{}` may be in: {}", place, def.show(cur))));
        }
    }

    /// A call: evaluates the arguments, checks them against the callee's
    /// `where` clause, and learns the states that it promises.
    fn call(&mut self, callee: usize, args: &[Arg], mut st: St) -> St {
        let prog = self.prog;
        let contracts = &prog.fns[callee].contracts;
        // A value argument is a copy, made when it is evaluated: hold it in a
        // place of its own until the call.
        let first = self.held;
        let mut roots = Vec::new();
        for (i, a) in args.iter().enumerate() {
            if a.mutable || !contracts.iter().any(|c| c.param == i) {
                st = self.expr(&a.expr, st);
                roots.push(if a.mutable { place_of(&a.expr) } else { None });
            } else {
                let p = Place { root: Root::Local(self.f.locals.len() + self.held), path: Vec::new() };
                self.held += 1;
                if let Some(env) = &mut st {
                    Self::kill(env, &p);
                }
                st = self.init(&p, &a.expr, st);
                roots.push(Some(p));
            }
        }
        let holds = self.held > first;
        self.held = first;
        let Some(env) = &mut st else { return None };
        for (i, c) in contracts.iter().enumerate() {
            let place = roots[c.param].as_ref().map(|p| contract_place(c, p.root, &p.path));
            let cur = match &place {
                Some(p) if Self::trackable(p) => self.lookup(env, p, c.fsm),
                _ => self.all(c.fsm),
            };
            let sp = args[c.param].expr.span;
            if cur & !c.entry == 0 || !self.report || !self.reported.insert((sp, i + 1)) {
                continue;
            }
            let def = &prog.fsms[c.fsm];
            let name = &prog.fns[callee].name;
            self.diags.push(
                Diagnostic::error(
                    "E4107",
                    sp,
                    format!(
                        "`{}` needs `{}` in state {}, but it may be in {}",
                        name,
                        c.shown,
                        def.show(c.entry),
                        def.show(cur & !c.entry)
                    ),
                )
                .secondary(c.span, "required here")
                .note(format!("at this point it may be in: {}", def.show(cur)))
                .help("narrow the state before the call, with `match` or `if .. == ..`"),
            );
        }
        for (a, p) in args.iter().zip(&roots) {
            if let (true, Some(p)) = (a.mutable, p) {
                Self::kill(env, p);
            }
        }
        for c in contracts {
            if let (Some(exit), Some(p)) = (c.exit, &roots[c.param]) {
                let q = contract_place(c, p.root, &p.path);
                if Self::trackable(&q) {
                    env.insert(q, exit);
                }
            }
        }
        if holds {
            let first = self.f.locals.len() + first;
            env.retain(|k, _| !matches!(k.root, Root::Local(l) if l >= first));
        }
        st
    }

    fn fsm_of(&self, t: &Type) -> Option<usize> {
        match t {
            Type::Fsm(i) => Some(*i),
            _ => None,
        }
    }

    fn all(&self, fid: usize) -> u64 {
        self.prog.fsms[fid].all_states()
    }

    fn lookup(&self, env: &Env, p: &Place, fid: usize) -> u64 {
        env.get(p).copied().unwrap_or_else(|| self.all(fid))
    }

    /// Forget everything known about places overlapping `p`.
    fn kill(env: &mut Env, p: &Place) {
        env.retain(|k, _| !k.overlaps(p));
    }

    fn trackable(p: &Place) -> bool {
        p.path.iter().all(|e| !matches!(e, PathElem::Index(None)))
    }

    fn place_str(&self, e: &Expr) -> String {
        match &e.kind {
            ExprKind::Local(id) => self.f.locals[*id].name.clone(),
            ExprKind::Static(id) => self.prog.statics[*id].name.clone(),
            ExprKind::Field(b, i) => match &b.ty {
                Type::Struct(s) => format!("{}.{}", self.place_str(b), self.prog.structs[*s].fields[*i].0),
                _ => self.place_str(b),
            },
            ExprKind::Index(b, i) => match i.kind {
                ExprKind::Int(v) => format!("{}[{}]", self.place_str(b), v),
                _ => format!("{}[..]", self.place_str(b)),
            },
            _ => "<value>".into(),
        }
    }

    fn names(&self, fid: usize, bits: u64) -> Vec<String> {
        let f = &self.prog.fsms[fid];
        (0..f.states.len()).filter(|i| bits & (1 << i) != 0).map(|i| f.states[i].clone()).collect()
    }

    /// The set of states an fsm-typed value expression may evaluate to.
    fn value_states(&self, env: &Env, e: &Expr) -> Option<u64> {
        let fid = self.fsm_of(&e.ty)?;
        match &e.kind {
            ExprKind::FsmNew(i) => Some(1 << self.prog.fsms[*i].initial),
            _ => {
                let p = place_of(e)?;
                if !Self::trackable(&p) {
                    return None;
                }
                Some(self.lookup(env, &p, fid))
            }
        }
    }

    /// Evaluate `e` into the new place `p`, about which nothing is known yet.
    /// Each part of a struct literal is recorded as soon as it is evaluated:
    /// a later field may move the machine that an earlier one was copied from.
    fn init(&mut self, p: &Place, e: &Expr, mut st: St) -> St {
        match &e.kind {
            ExprKind::StructLit(_, fields) => {
                for (i, fe) in fields.iter().enumerate() {
                    let mut q = p.clone();
                    q.path.push(PathElem::Field(i));
                    st = self.init(&q, fe, st);
                }
                return st;
            }
            ExprKind::Block(b) => {
                for s in &b.stmts {
                    st = self.stmt(s, st);
                }
                return match &b.tail {
                    Some(t) => self.init(p, t, st),
                    None => st,
                };
            }
            _ => {}
        }
        let mut st = self.expr(e, st);
        let Some(env) = &mut st else { return None };
        if matches!(e.ty, Type::Fsm(_)) {
            if let Some(bits) = self.value_states(env, e) {
                env.insert(p.clone(), bits);
            }
        } else if let Some(src) = place_of(e) {
            let copies: Vec<(Place, u64)> = env
                .iter()
                .filter(|(k, _)| k.root == src.root && k.path.starts_with(&src.path))
                .map(|(k, v)| {
                    let mut q = p.clone();
                    q.path.extend_from_slice(&k.path[src.path.len()..]);
                    (q, *v)
                })
                .collect();
            env.extend(copies);
        }
        st
    }

    /// Narrow by a single comparison of a place with a state.
    fn narrow(&self, cond: &Expr, st: St) -> (St, St) {
        let Some(env) = st else { return (None, None) };
        match &cond.kind {
            ExprKind::Binary(op @ (BinOp::Eq | BinOp::Ne), l, r) => {
                let (place_e, state) = match (&l.kind, &r.kind) {
                    (_, ExprKind::FsmState(_, s)) => (l, *s),
                    (ExprKind::FsmState(_, s), _) => (r, *s),
                    _ => return (Some(env.clone()), Some(env)),
                };
                let Some(fid) = self.fsm_of(&place_e.ty) else { return (Some(env.clone()), Some(env)) };
                let Some(p) = place_of(place_e).filter(Self::trackable) else {
                    return (Some(env.clone()), Some(env));
                };
                let cur = self.lookup(&env, &p, fid);
                let bit = 1u64 << state;
                let mk = |bits: u64| -> St {
                    if bits == 0 {
                        None
                    } else {
                        let mut e = env.clone();
                        e.insert(p.clone(), bits);
                        Some(e)
                    }
                };
                let (eq, ne) = (mk(cur & bit), mk(cur & !bit));
                if *op == BinOp::Eq {
                    (eq, ne)
                } else {
                    (ne, eq)
                }
            }
            _ => (Some(env.clone()), Some(env)),
        }
    }

    /// Analyse a condition in execution order; returns the environments in
    /// which it is true and false. Knowledge gained from a comparison is
    /// dropped again if a later part of the condition changes the place
    /// (`m == M::A && step(mut m)`), and the right-hand side of `&&` / `||`
    /// is analysed only under the outcome that evaluates it.
    fn cond(&mut self, c: &Expr, st: St) -> (St, St) {
        match &c.kind {
            ExprKind::Binary(BinOp::And, a, b) => {
                let (at, af) = self.cond(a, st);
                let (bt, bf) = self.cond(b, at);
                (bt, join(af, bf))
            }
            ExprKind::Binary(BinOp::Or, a, b) => {
                let (at, af) = self.cond(a, st);
                let (bt, bf) = self.cond(b, af);
                (join(at, bt), bf)
            }
            ExprKind::Unary(UnOp::Not, x) => {
                let (t, f) = self.cond(x, st);
                (f, t)
            }
            _ => {
                let st = self.expr(c, st);
                self.narrow(c, st)
            }
        }
    }

    fn exprs<'e>(&mut self, xs: impl IntoIterator<Item = &'e Expr>, mut st: St) -> St {
        for x in xs {
            st = self.expr(x, st);
        }
        st
    }

    fn expr(&mut self, e: &Expr, st: St) -> St {
        st.as_ref()?;
        match &e.kind {
            ExprKind::Assign(place, val) => {
                let mut st = self.expr(val, st);
                if let (Some(env), Some(p)) = (&mut st, place_of(place)) {
                    // a type that contains an fsm cannot be assigned (E4105)
                    Self::kill(env, &p);
                }
                st
            }
            ExprKind::Transition(place, fid, target) => {
                let mut st = self.expr(place, st);
                let Some(env) = &mut st else { return None };
                let p = place_of(place);
                let cur = match &p {
                    Some(p) if Self::trackable(p) => self.lookup(env, p, *fid),
                    _ => self.all(*fid),
                };
                let def = &self.prog.fsms[*fid];
                let illegal: u64 = (0..def.states.len())
                    .filter(|&s| cur & (1 << s) != 0 && !def.succ[s].contains(target))
                    .fold(0, |acc, s| acc | (1 << s));
                if illegal != 0 && self.report && self.reported.insert((e.span, 0)) {
                    let pname = self.place_str(place);
                    let bad = self.names(*fid, illegal);
                    let possible = self.names(*fid, cur);
                    let tname = &def.states[*target];
                    let mut d = Diagnostic::error(
                        "E4101",
                        e.span,
                        format!(
                            "illegal transition `{} -> {}`: fsm `{}` declares no transition {} -> {}",
                            pname,
                            tname,
                            def.name,
                            bad.join(" | "),
                            tname
                        ),
                    )
                    .note(format!(
                        "at this point `{}` may be in state{}: {}",
                        pname,
                        if possible.len() > 1 { "s" } else { "" },
                        possible.join(", ")
                    ));
                    for s in 0..def.states.len() {
                        if illegal & (1 << s) != 0 {
                            let succ: Vec<&str> = def.succ[s].iter().map(|&t| def.states[t].as_str()).collect();
                            let succ = if succ.is_empty() { "none (terminal)".to_string() } else { succ.join(" | ") };
                            d = d.note(format!("legal transitions from {}: {}", def.states[s], succ));
                        }
                    }
                    if possible.len() > bad.len() || possible.len() > 1 {
                        d = d.help(format!(
                            "narrow the current state first, e.g. `match {} {{ .. }}` or `if {} == {}::X {{ .. }}`",
                            pname, pname, def.name
                        ));
                    }
                    self.diags.push(d.secondary(def.span, "fsm declared here"));
                }
                if let Some(p) = p {
                    Self::kill(env, &p);
                    if Self::trackable(&p) {
                        env.insert(p, 1 << target);
                    }
                }
                st
            }
            ExprKind::Call(callee, args) => self.call(*callee, args, st),
            ExprKind::Try(x) => {
                let st = self.expr(x, st);
                self.leave(&st, Some(e.span));
                st
            }
            ExprKind::Method(m, recv, args) => {
                let st = self.expr(recv, st);
                let mut st = self.exprs(args.iter(), st);
                if m.mutates() {
                    if let (Some(env), Some(p)) = (&mut st, place_of(recv)) {
                        Self::kill(env, &p);
                    }
                }
                st
            }
            ExprKind::If(c, t, els) => {
                let (ts, fs) = self.cond(c, st);
                let t_out = self.block(t, ts);
                let f_out = match els {
                    Some(x) => self.expr(x, fs),
                    None => fs,
                };
                join(t_out, f_out)
            }
            ExprKind::Match(s, arms) => {
                let st = self.expr(s, st);
                let fsm = self.fsm_of(&s.ty);
                let place = place_of(s).filter(Self::trackable);
                let mut covered = 0u64;
                let mut out: St = None;
                for arm in arms {
                    let arm_st = match (&st, fsm, &place) {
                        (Some(env), Some(fid), Some(p)) => {
                            let cur = self.lookup(env, p, fid);
                            let bits = match arm.pat {
                                Pat::Fsm(k) => cur & (1 << k),
                                _ => cur & !covered,
                            };
                            if let Pat::Fsm(k) = arm.pat {
                                covered |= 1 << k;
                            }
                            if bits == 0 {
                                None
                            } else {
                                let mut e2 = env.clone();
                                e2.insert(p.clone(), bits);
                                Some(e2)
                            }
                        }
                        _ => st.clone(),
                    };
                    let r = self.expr(&arm.body, arm_st);
                    out = join(out, r);
                }
                out
            }
            ExprKind::Block(b) => self.block(b, st),
            ExprKind::Binary(BinOp::And | BinOp::Or, l, r) => {
                let st = self.expr(l, st);
                let r_out = self.expr(r, st.clone());
                join(st, r_out)
            }
            ExprKind::Return(v) => {
                let st = match v {
                    Some(v) => self.expr(v, st),
                    None => st,
                };
                self.leave(&st, Some(e.span));
                None
            }
            ExprKind::Break => {
                if let Some(l) = self.loops.last_mut() {
                    l.breaks = join(l.breaks.take(), st);
                }
                None
            }
            ExprKind::Continue => {
                if let Some(l) = self.loops.last_mut() {
                    l.conts = join(l.conts.take(), st);
                }
                None
            }
            _ => {
                let mut kids: Vec<&Expr> = Vec::new();
                visit_children(e, &mut |c| kids.push(c));
                let out = self.exprs(kids, st);
                if e.ty == Type::Never {
                    None
                } else {
                    out
                }
            }
        }
    }

    fn block(&mut self, b: &Block, mut st: St) -> St {
        for s in &b.stmts {
            st = self.stmt(s, st);
        }
        if let Some(t) = &b.tail {
            st = self.expr(t, st);
        }
        st
    }

    /// Analyses a loop until what holds at its top no longer changes; `round`
    /// runs it once. What holds at the top is kept for the next time that the
    /// loop is analysed as part of an outer one: starting anew each time would
    /// double the work with every level of nesting.
    fn fix(&mut self, body: &Block, entry: St, mut round: impl FnMut(&mut Self, St) -> St) -> (St, LoopFlow) {
        let key: *const Block = body;
        let (seen, mut rounds) = self.heads.remove(&key).unwrap_or_default();
        let mut inp = join(seen, entry);
        loop {
            self.loops.push(LoopFlow { breaks: None, conts: None });
            let out = round(self, inp.clone());
            let mut lf = self.loops.pop().unwrap();
            lf.conts = join(lf.conts, out);
            let next = join(inp.clone(), lf.conts.clone());
            if next == inp {
                self.heads.insert(key, (inp.clone(), rounds));
                return (inp, lf);
            }
            inp = if rounds < PRECISE_ROUNDS { next } else { widen(inp, next) };
            rounds += 1;
        }
    }

    fn stmt(&mut self, s: &Stmt, st: St) -> St {
        st.as_ref()?;
        match s {
            Stmt::Let(id, e) => {
                // in a loop, forget the variable of the previous iteration
                let mut st = st;
                let p = Place { root: Root::Local(*id), path: Vec::new() };
                if let Some(env) = &mut st {
                    Self::kill(env, &p);
                }
                self.init(&p, e, st)
            }
            Stmt::Expr(e) => self.expr(e, st),
            Stmt::While { cond, body, .. } => {
                let mut done = None;
                let (_, lf) = self.fix(body, st, |fl, s| {
                    let (t, f) = fl.cond(cond, s);
                    done = f;
                    fl.block(body, t)
                });
                join(done, lf.breaks)
            }
            Stmt::For { start, end, body, .. } => {
                let st = self.expr(start, st);
                let st = self.expr(end, st);
                let (inp, lf) = self.fix(body, st, |fl, s| fl.block(body, s));
                join(inp, lf.breaks)
            }
            Stmt::Critical { body, .. } => self.block(body, st),
            Stmt::Loop { max, body, .. } => {
                let (inp, lf) = self.fix(body, st, |fl, s| fl.block(body, s));
                if max.is_some() {
                    join(inp, lf.breaks)
                } else {
                    lf.breaks
                }
            }
        }
    }
}
