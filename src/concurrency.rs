//! Interrupt-safety proof for shared state (E4201).
//!
//! Execution contexts are the roots of the call graph: `main` (background),
//! every `@task` and every `@isr`. Each context has a preemption priority:
//!
//! ```text
//! main  <  tasks (ordered by rate: a faster task preempts a slower one)
//!       <  interrupt handlers (ordered by `priority = N`)
//! ```
//!
//! A function that none of these reach is still callable from C and counts as
//! a background context of its own.
//!
//! Every access to a `static mut` is attributed to the contexts that can reach
//! it, together with whether interrupts are masked on that path (lexically
//! inside `critical { .. }`, or in a function only reached from inside one).
//! An access is a data race if it is *unprotected* while a context that can
//! preempt it also accesses the same static, and at least one of the two
//! accesses writes. Accesses made by the highest-priority accessor need no
//! protection: nothing that touches the data can interrupt them.

use std::collections::{HashMap, HashSet, VecDeque};

use crate::diag::{Diagnostic, Diags, Span};
use crate::hir::*;

#[derive(Clone, Copy, Debug)]
struct Access {
    static_id: usize,
    span: Span,
    write: bool,
    in_critical: bool,
}

#[derive(Clone, Copy, Debug)]
struct Call {
    callee: usize,
    in_critical: bool,
}

#[derive(Default)]
struct FnFacts {
    accesses: Vec<Access>,
    calls: Vec<Call>,
}

struct Walk {
    facts: FnFacts,
    critical: u32,
}

impl Walk {
    fn access(&mut self, id: usize, span: Span, write: bool) {
        self.facts.accesses.push(Access { static_id: id, span, write, in_critical: self.critical > 0 });
    }

    /// Visit `e`; `write` is true when `e` is a place being written.
    fn expr(&mut self, e: &Expr, write: bool) {
        match &e.kind {
            ExprKind::Static(id) => self.access(*id, e.span, write),
            ExprKind::Field(b, _) => self.expr(b, write),
            ExprKind::Index(b, i) => {
                self.expr(b, write);
                self.expr(i, false);
            }
            ExprKind::Assign(place, val) => {
                self.expr(val, false);
                self.expr(place, true);
            }
            ExprKind::Transition(place, ..) => self.expr(place, true),
            ExprKind::Call(fid, args) => {
                for a in args {
                    self.expr(&a.expr, a.mutable);
                }
                self.facts.calls.push(Call { callee: *fid, in_critical: self.critical > 0 });
            }
            ExprKind::Method(m, recv, args) => {
                self.expr(recv, m.mutates());
                for a in args {
                    self.expr(a, false);
                }
            }
            // nested blocks keep their own `critical` sections
            ExprKind::If(c, t, els) => {
                self.expr(c, false);
                self.block(t);
                if let Some(x) = els {
                    self.expr(x, false);
                }
            }
            ExprKind::Block(b) => self.block(b),
            _ => visit_children(e, &mut |c| self.expr(c, false)),
        }
    }

    fn block(&mut self, b: &Block) {
        for s in &b.stmts {
            match s {
                Stmt::Let(_, e) | Stmt::Expr(e) => self.expr(e, false),
                Stmt::While { cond, body, .. } => {
                    self.expr(cond, false);
                    self.block(body);
                }
                Stmt::For { start, end, body, .. } => {
                    self.expr(start, false);
                    self.expr(end, false);
                    self.block(body);
                }
                Stmt::Loop { body, .. } => self.block(body),
                Stmt::Critical { body, .. } => {
                    self.critical += 1;
                    self.block(body);
                    self.critical -= 1;
                }
            }
        }
        if let Some(t) = &b.tail {
            self.expr(t, false);
        }
    }
}

/// An execution context: a root of the call graph.
#[derive(Clone, Debug)]
struct Context {
    root: usize,
    /// (level, key): 0 = main, 1 = task (key = rate), 2 = interrupt (key = priority)
    level: u8,
    key: f64,
}

impl Context {
    fn preempts(&self, other: &Context) -> bool {
        self.level > other.level || (self.level == other.level && self.key > other.key)
    }

    fn describe(&self, p: &Program) -> String {
        let f = &p.fns[self.root];
        match self.level {
            0 if p.main == Some(self.root) => format!("`{}` (background)", f.name),
            0 => format!("`{}` (callable from C, background)", f.name),
            1 => format!("task `{}` ({} Hz)", f.name, self.key),
            _ => format!("interrupt handler `{}` (priority {})", f.name, self.key),
        }
    }
}

/// An access as seen from one context.
#[derive(Clone, Copy)]
struct Reached {
    ctx: usize,
    access: Access,
    protected: bool,
}

pub fn verify(prog: &Program, diags: &mut Diags) {
    if prog.statics.is_empty() {
        return;
    }
    let facts: Vec<FnFacts> = prog
        .fns
        .iter()
        .map(|f| {
            let mut w = Walk { facts: FnFacts::default(), critical: 0 };
            // while a test runs, nothing else does
            if let Some(b) = f.body.as_ref().filter(|_| !f.attrs.test) {
                w.block(b);
            }
            // calling a handler is already E4204; following the call would only
            // repeat the handler's accesses under the wrong context
            w.facts.calls.retain(|c| prog.fns[c.callee].attrs.isr_priority.is_none());
            w.facts
        })
        .collect();

    let mut contexts = Vec::new();
    if let Some(m) = prog.main {
        contexts.push(Context { root: m, level: 0, key: 0.0 });
    }
    for (fid, f) in prog.fns.iter().enumerate() {
        if let Some(p) = f.attrs.isr_priority {
            contexts.push(Context { root: fid, level: 2, key: p as f64 });
        } else if f.attrs.is_task {
            contexts.push(Context { root: fid, level: 1, key: f.attrs.task_rate_hz.unwrap_or(0.0) });
        }
    }

    // Every function has external linkage, so one that no context reaches can
    // still be called from C (a super-loop, a HAL callback). It is analysed as
    // a background context of its own: callers first, so that a helper used
    // only inside their critical sections stays protected.
    let mut covered: Vec<bool> = prog.fns.iter().map(|f| f.attrs.test).collect();
    let cover = |root: usize, covered: &mut Vec<bool>| {
        let mut stack = vec![root];
        while let Some(f) = stack.pop() {
            if !std::mem::replace(&mut covered[f], true) {
                stack.extend(facts[f].calls.iter().map(|c| c.callee));
            }
        }
    };
    for c in &contexts {
        cover(c.root, &mut covered);
    }
    let called: HashSet<usize> = (0..prog.fns.len())
        .flat_map(|f| facts[f].calls.iter().filter(move |c| c.callee != f).map(|c| c.callee))
        .collect();
    for pass in 0..2 {
        for f in 0..prog.fns.len() {
            // second pass: whatever is left only sits in uncalled cycles
            if prog.fns[f].body.is_some() && !covered[f] && (pass == 1 || !called.contains(&f)) {
                contexts.push(Context { root: f, level: 0, key: 0.0 });
                cover(f, &mut covered);
            }
        }
    }

    // Which accesses each context reaches, and whether interrupts are masked.
    let mut reached: Vec<Reached> = Vec::new();
    for (ci, c) in contexts.iter().enumerate() {
        let mut seen: HashSet<(usize, bool)> = HashSet::new();
        let mut queue = VecDeque::from([(c.root, false)]);
        while let Some((f, prot)) = queue.pop_front() {
            if !seen.insert((f, prot)) {
                continue;
            }
            for a in &facts[f].accesses {
                reached.push(Reached { ctx: ci, access: *a, protected: prot || a.in_critical });
            }
            for call in &facts[f].calls {
                if prog.fns[call.callee].body.is_some() {
                    queue.push_back((call.callee, prot || call.in_critical));
                }
            }
        }
    }

    // Group by static and look for an unprotected access that a preempting
    // context can interleave with (at least one side writing).
    let mut by_static: HashMap<usize, Vec<Reached>> = HashMap::new();
    for r in reached {
        by_static.entry(r.access.static_id).or_default().push(r);
    }
    let mut reported: HashSet<Span> = HashSet::new();
    let mut ids: Vec<usize> = by_static.keys().copied().collect();
    ids.sort_unstable();
    for sid in ids {
        let rs = &by_static[&sid];
        for x in rs.iter().filter(|r| !r.protected) {
            let cx = &contexts[x.ctx];
            let conflict = rs.iter().find(|y| {
                let cy = &contexts[y.ctx];
                cy.preempts(cx) && (x.access.write || y.access.write)
            });
            let Some(y) = conflict else { continue };
            if !reported.insert(x.access.span) {
                continue;
            }
            let name = &prog.statics[sid].name;
            let cy = &contexts[y.ctx];
            let (xk, yk) =
                (if x.access.write { "written" } else { "read" }, if y.access.write { "writes" } else { "reads" });
            diags.push(
                Diagnostic::error(
                    "E4201",
                    x.access.span,
                    format!("data race on `{}`: {} here without masking interrupts", name, xk),
                )
                .label(format!("in {}", cx.describe(prog)))
                .secondary(y.access.span, format!("{} can preempt it and {} `{}` here", cy.describe(prog), yk, name))
                .help("wrap the access in `critical { .. }`, or touch the data only from one context"),
            );
        }
    }
}
