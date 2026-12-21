//! Hard real-time static verifier (E4001–E4005).
//!
//! Operates on the typed HIR. Builds the whole-program call graph, finds
//! recursion with Tarjan's SCC algorithm, checks loop bounds and callee
//! trust, and computes worst-case stack depth under an explicit abstract
//! frame model (see SPEC.md §7.1).

use std::collections::HashMap;
use std::fmt::Write as _;

use crate::diag::{Diagnostic, Diags, Span};
use crate::hir::*;

#[derive(Clone, Copy, Debug)]
pub struct CallSite {
    pub callee: usize,
    pub span: Span,
}

/// Per-function stack frame breakdown under the frame model.
#[derive(Clone, Debug, Default)]
pub struct Frame {
    pub params: u64,
    pub locals: u64,
    pub temps: u64,
    pub overhead: u64,
    /// Frame size after alignment.
    pub total: u64,
    /// Largest stack use of a library call made from this frame.
    pub lib_cost: u64,
}

#[derive(Clone, Debug)]
pub struct StackEntry {
    pub func: usize,
    pub frame: Frame,
    /// Worst-case depth in bytes, including callees; `None` if unknown.
    pub worst: Option<u64>,
    /// Worst-case call chain starting at `func`.
    pub chain: Vec<usize>,
}

pub struct RtAnalysis {
    pub calls: Vec<Vec<CallSite>>,
    pub stack: Vec<StackEntry>,
    pub target: Target,
}

fn is_rt(f: &FnDef) -> bool {
    !f.is_extern && f.attrs.realtime
}

// ------------------------------------------------------------------ collection

struct Collect<'a> {
    calls: Vec<CallSite>,
    prints: Vec<Span>,
    lib_cost: u64,
    target: &'a Target,
    temps: Vec<Type>,
    loops: Vec<(Span, &'static str)>,
    prog: &'a Program,
    locals: &'a [Local],
}

impl<'a> Collect<'a> {
    fn expr(&mut self, e: &Expr) {
        // operands the back end evaluates into temporaries to keep their order
        let ops = crate::order::operands(e);
        for (o, h) in ops.iter().zip(crate::order::hoisted(&ops, self.locals)) {
            if h {
                self.temps.push(o.expr.ty.clone());
            }
        }
        self.lib_cost = self.lib_cost.max(self.target.lib_stack(lib_call(e)));
        match &e.kind {
            ExprKind::Call(fid, args) => {
                // By-value arguments are pushed by the caller. A Tachyon callee
                // counts them as its parameters; an extern's declared budget
                // covers only its own frame.
                if self.prog.fns[*fid].is_extern {
                    let words = args.len() > 4;
                    for a in args.iter().filter(|a| !a.mutable && (words || a.expr.ty.is_aggregate())) {
                        self.temps.push(a.expr.ty.clone());
                    }
                }
                self.calls.push(CallSite { callee: *fid, span: e.span });
                // aggregate results are materialised in the caller's frame
                if e.ty.is_aggregate() {
                    self.temps.push(e.ty.clone());
                }
            }
            ExprKind::Print { .. } => self.prints.push(e.span),
            // helpers take and return aggregates by value
            ExprKind::Method(m, r, _) => {
                if e.ty.is_aggregate() {
                    self.temps.push(e.ty.clone());
                }
                if matches!(m, Method::OptUnwrapOr | Method::ResUnwrapOr) {
                    self.temps.push(r.ty.clone());
                }
            }
            ExprKind::Match(s, _) => {
                self.temps.push(s.ty.clone());
                if !matches!(e.ty, Type::Void | Type::Never) {
                    self.temps.push(e.ty.clone());
                }
            }
            ExprKind::If(..) if !matches!(e.ty, Type::Void | Type::Never) => self.temps.push(e.ty.clone()),
            ExprKind::Try(x) => self.temps.push(x.ty.clone()),
            // an aggregate literal is an object in the frame of its own
            ExprKind::ArrayRepeat(x, _) => {
                self.temps.extend([Type::num(NumKind::U32), x.ty.clone(), e.ty.clone()]);
            }
            ExprKind::StructLit(..)
            | ExprKind::ArrayLit(_)
            | ExprKind::RingNew
            | ExprKind::Some(_)
            | ExprKind::None
            | ExprKind::Ok(_)
            | ExprKind::Err(_) => self.temps.push(e.ty.clone()),
            _ => {}
        }
        match &e.kind {
            // nested blocks have loops and critical sections of their own
            ExprKind::If(c, t, els) => {
                self.expr(c);
                self.block(t);
                if let Some(x) = els {
                    self.expr(x);
                }
            }
            ExprKind::Block(b) => self.block(b),
            _ => visit_children(e, &mut |c| self.expr(c)),
        }
    }

    fn block(&mut self, b: &Block) {
        for s in &b.stmts {
            match s {
                Stmt::Let(_, e) | Stmt::Expr(e) => self.expr(e),
                Stmt::Critical { body, .. } => {
                    self.temps.push(Type::num(NumKind::U32)); // saved interrupt state
                    self.block(body);
                }
                Stmt::While { cond, body, span } => {
                    self.loops.push((*span, "`while` loop"));
                    self.expr(cond);
                    self.block(body);
                }
                Stmt::For { start, end, body, const_bounds, span, .. } => {
                    if const_bounds.is_none() {
                        self.loops.push((*span, "`for` loop with non-constant bounds"));
                    }
                    self.temps.push(end.ty.clone());
                    self.expr(start);
                    self.expr(end);
                    self.block(body);
                }
                Stmt::Loop { max, body, span } => {
                    if max.is_none() {
                        self.loops.push((*span, "unbounded `loop`"));
                    } else {
                        self.temps.push(Type::num(NumKind::U32));
                    }
                    self.block(body);
                }
            }
        }
        if let Some(t) = &b.tail {
            self.expr(t);
        }
    }
}

// ------------------------------------------------------------------ Tarjan

struct Tarjan<'g> {
    graph: &'g [Vec<usize>],
    index: Vec<Option<usize>>,
    low: Vec<usize>,
    on_stack: Vec<bool>,
    stack: Vec<usize>,
    next: usize,
    comp: Vec<usize>,
    ncomp: usize,
}

impl<'g> Tarjan<'g> {
    fn run(graph: &'g [Vec<usize>]) -> (Vec<usize>, usize) {
        let n = graph.len();
        let mut t = Tarjan {
            graph,
            index: vec![None; n],
            low: vec![0; n],
            on_stack: vec![false; n],
            stack: Vec::new(),
            next: 0,
            comp: vec![usize::MAX; n],
            ncomp: 0,
        };
        for v in 0..n {
            if t.index[v].is_none() {
                t.strong(v);
            }
        }
        (t.comp, t.ncomp)
    }

    // Iterative to stay safe on deep call graphs.
    fn strong(&mut self, root: usize) {
        let mut work: Vec<(usize, usize)> = vec![(root, 0)];
        self.visit(root);
        while let Some(&mut (v, ref mut i)) = work.last_mut() {
            if *i < self.graph[v].len() {
                let w = self.graph[v][*i];
                *i += 1;
                if self.index[w].is_none() {
                    self.visit(w);
                    work.push((w, 0));
                } else if self.on_stack[w] {
                    self.low[v] = self.low[v].min(self.index[w].unwrap());
                }
            } else {
                work.pop();
                if let Some(&(u, _)) = work.last() {
                    self.low[u] = self.low[u].min(self.low[v]);
                }
                if self.low[v] == self.index[v].unwrap() {
                    loop {
                        let w = self.stack.pop().unwrap();
                        self.on_stack[w] = false;
                        self.comp[w] = self.ncomp;
                        if w == v {
                            break;
                        }
                    }
                    self.ncomp += 1;
                }
            }
        }
    }

    fn visit(&mut self, v: usize) {
        self.index[v] = Some(self.next);
        self.low[v] = self.next;
        self.next += 1;
        self.stack.push(v);
        self.on_stack[v] = true;
    }
}

// ------------------------------------------------------------------ verifier

pub fn verify(prog: &Program, target: &Target, diags: &mut Diags) -> RtAnalysis {
    let n = prog.fns.len();
    let mut calls = vec![Vec::new(); n];
    let mut frames = vec![Frame::default(); n];
    let mut per_fn: Vec<Option<Collect>> = (0..n).map(|_| None).collect();
    for (fid, f) in prog.fns.iter().enumerate() {
        let Some(body) = &f.body else { continue };
        let mut c = Collect {
            calls: Vec::new(),
            prints: Vec::new(),
            lib_cost: 0,
            target,
            temps: Vec::new(),
            loops: Vec::new(),
            prog,
            locals: &f.locals,
        };
        c.block(body);
        calls[fid] = c.calls.clone();
        frames[fid] = frame_of(prog, f, &c.temps, c.lib_cost, target);
        per_fn[fid] = Some(c);
    }

    // Interrupt handlers are invoked by hardware only (E4204): a call from
    // code would hide the handler's real execution context from the race proof.
    for f in prog.fns.iter() {
        for cs in calls_of(&per_fn, prog, f) {
            let g = &prog.fns[cs.callee];
            if g.attrs.isr_priority.is_some() {
                diags.push(
                    Diagnostic::error(
                        "E4204",
                        cs.span,
                        format!("interrupt handler `{}` cannot be called directly", g.name),
                    )
                    .secondary(g.name_span, "declared `@isr` here")
                    .help("move the shared logic into a `@realtime` function called by both"),
                );
            }
        }
    }

    // Rules 2-4: callee trust and loop bounds, per real-time function.
    for (fid, f) in prog.fns.iter().enumerate() {
        if !is_rt(f) {
            continue;
        }
        let c = per_fn[fid].as_ref().unwrap();
        for cs in &c.calls {
            let g = &prog.fns[cs.callee];
            if g.is_extern && !g.attrs.realtime {
                diags.push(
                    Diagnostic::error(
                        "E4004",
                        cs.span,
                        format!("real-time function `{}` calls untrusted FFI function `{}`", f.name, g.name),
                    )
                    .secondary(g.name_span, "declared without `@realtime`")
                    .note("foreign code may allocate, block or take locks")
                    .help(format!(
                        "if `{}` is real-time safe, declare it `@realtime extern \"C\" fn {}(..)`",
                        g.name, g.name
                    )),
                );
            } else if !g.is_extern && !g.attrs.realtime {
                diags.push(
                    Diagnostic::error(
                        "E4002",
                        cs.span,
                        format!("real-time function `{}` calls non-real-time function `{}`", f.name, g.name),
                    )
                    .secondary(g.name_span, format!("`{}` is not marked `@realtime`", g.name))
                    .help(format!("mark `{}` with `@realtime` so it is verified too", g.name)),
                );
            }
        }
        for sp in &c.prints {
            diags.push(
                Diagnostic::error("E4004", *sp, format!("`print`/`println` in real-time function `{}`", f.name))
                    .note("formatted I/O may block and allocate inside libc")
                    .help("use `trace(\"tag\", value)`, which writes to a lock-free fixed-size ring"),
            );
        }
        for (sp, what) in &c.loops {
            diags.push(
                Diagnostic::error("E4003", *sp, format!("{} in real-time function `{}`", what, f.name))
                    .label("iteration count is not statically bounded")
                    .help("use `for i in 0..N` with constant bounds, or `loop(max = N) { .. }`"),
            );
        }
    }

    // Rule 1: recursion (Tarjan SCC over user functions).
    let graph: Vec<Vec<usize>> = calls
        .iter()
        .map(|cs| {
            let mut v: Vec<usize> = cs.iter().map(|c| c.callee).filter(|&g| !prog.fns[g].is_extern).collect();
            v.sort_unstable();
            v.dedup();
            v
        })
        .collect();
    let (comp, ncomp) = Tarjan::run(&graph);
    let mut comp_size = vec![0usize; ncomp];
    for &c in &comp {
        comp_size[c] += 1;
    }
    let cyclic = |v: usize| comp_size[comp[v]] > 1 || graph[v].contains(&v);
    for (fid, f) in prog.fns.iter().enumerate() {
        if !is_rt(f) || !cyclic(fid) {
            continue;
        }
        let cycle = find_cycle(&graph, &comp, fid);
        let site = calls[fid].iter().find(|c| comp[c.callee] == comp[fid]).copied();
        let names: Vec<&str> = cycle.iter().map(|&i| prog.fns[i].name.as_str()).collect();
        let span = site.map(|s| s.span).unwrap_or(f.name_span);
        diags.push(
            Diagnostic::error("E4001", span, format!("recursion in real-time function `{}`", f.name))
                .label("this call closes a cycle in the call graph")
                .note(format!("cycle: {}", names.join(" -> ")))
                .help("rewrite the recursion as a bounded `for` loop or `loop(max = N)`"),
        );
    }

    // Rule 5: worst-case stack depth.
    let mut memo: HashMap<usize, Option<(u64, Vec<usize>)>> = HashMap::new();
    let mut stack = Vec::new();
    for (fid, f) in prog.fns.iter().enumerate() {
        if f.is_extern {
            continue;
        }
        let w = worst(prog, fid, &calls, &frames, &mut memo, &mut Vec::new(), &cyclic);
        stack.push(StackEntry {
            func: fid,
            frame: frames[fid].clone(),
            worst: w.as_ref().map(|x| x.0),
            chain: w.map(|x| x.1).unwrap_or_default(),
        });
    }
    for e in &stack {
        let f = &prog.fns[e.func];
        let Some((max, attr_span)) = f.attrs.stack_max else { continue };
        if cyclic(e.func) {
            continue; // already reported as E4001
        }
        match e.worst {
            Some(w) if w > max => {
                let mut chain = String::new();
                let _ = writeln!(chain, "worst-case call chain (target `{}`):", target.name);
                let mut acc = 0;
                for (i, &g) in e.chain.iter().enumerate() {
                    let gf = &prog.fns[g];
                    let arrow = if i == 0 { "   " } else { "-> " };
                    if gf.is_extern {
                        let b = gf.attrs.stack_max.map(|s| s.0).unwrap_or(0);
                        acc += b;
                        let _ = writeln!(chain, "  {}{:<24} {:>5} B  (declared @stack_max)", arrow, gf.name, b);
                    } else {
                        let fr = &frames[g];
                        acc += fr.total;
                        let _ = writeln!(
                            chain,
                            "  {}{:<24} {:>5} B  (params {}, locals {}, temps {}, overhead {})",
                            arrow, gf.name, fr.total, fr.params, fr.locals, fr.temps, fr.overhead
                        );
                    }
                }
                if acc < w {
                    let _ = writeln!(chain, "  -> {:<24} {:>5} B  (library call)", "<library>", w - acc);
                }
                let _ = write!(chain, "  total {} B > budget {} B (over by {} B)", w, max, w - max);
                diags.push(
                    Diagnostic::error(
                        "E4005",
                        f.name_span,
                        format!("stack budget exceeded: worst case {} bytes > @stack_max({})", w, max),
                    )
                    .secondary(attr_span, "budget declared here")
                    .note(chain)
                    .help("reduce frame sizes (smaller locals, fewer by-value aggregates, pass `mut` by reference) or raise the budget"),
                );
            }
            None => {
                // find the extern with unknown usage on some path
                let unknown = unknown_extern(prog, e.func, &calls);
                let mut d =
                    Diagnostic::error("E4005", f.name_span, format!("cannot bound the stack usage of `{}`", f.name))
                        .secondary(attr_span, "budget declared here");
                if let Some(u) = unknown {
                    let g = &prog.fns[u];
                    d = d.secondary(g.name_span, format!("`{}` has no declared stack usage", g.name)).help(format!(
                        "declare its worst case, e.g. `@realtime @stack_max(64) extern \"C\" fn {}(..)`",
                        g.name
                    ));
                }
                diags.push(d);
            }
            _ => {}
        }
    }

    RtAnalysis { calls, stack, target: *target }
}

fn calls_of(per_fn: &[Option<Collect>], prog: &Program, f: &FnDef) -> Vec<CallSite> {
    let fid = prog.fns.iter().position(|g| std::ptr::eq(g, f)).unwrap();
    per_fn[fid].as_ref().map(|c| c.calls.clone()).unwrap_or_default()
}

fn find_cycle(graph: &[Vec<usize>], comp: &[usize], start: usize) -> Vec<usize> {
    // BFS inside the SCC from `start` back to `start`.
    let c = comp[start];
    let mut prev: HashMap<usize, usize> = HashMap::new();
    let mut queue = std::collections::VecDeque::new();
    for &w in &graph[start] {
        if comp[w] == c && !prev.contains_key(&w) {
            prev.insert(w, start);
            queue.push_back(w);
        }
    }
    while let Some(v) = queue.pop_front() {
        if v == start {
            break;
        }
        for &w in &graph[v] {
            if comp[w] == c && !prev.contains_key(&w) {
                prev.insert(w, v);
                queue.push_back(w);
            }
        }
    }
    let mut path = vec![start];
    let mut cur = start;
    for _ in 0..graph.len() + 1 {
        let p = prev[&cur];
        path.push(p);
        if p == start {
            break;
        }
        cur = p;
    }
    path.reverse();
    path
}

fn unknown_extern(prog: &Program, f: usize, calls: &[Vec<CallSite>]) -> Option<usize> {
    let mut seen = vec![false; prog.fns.len()];
    let mut stack = vec![f];
    while let Some(v) = stack.pop() {
        if seen[v] {
            continue;
        }
        seen[v] = true;
        for c in &calls[v] {
            let g = &prog.fns[c.callee];
            if g.is_extern && g.attrs.stack_max.is_none() {
                return Some(c.callee);
            }
            stack.push(c.callee);
        }
    }
    None
}

#[allow(clippy::type_complexity)]
fn worst(
    prog: &Program,
    f: usize,
    calls: &[Vec<CallSite>],
    frames: &[Frame],
    memo: &mut HashMap<usize, Option<(u64, Vec<usize>)>>,
    path: &mut Vec<usize>,
    cyclic: &dyn Fn(usize) -> bool,
) -> Option<(u64, Vec<usize>)> {
    if let Some(m) = memo.get(&f) {
        return m.clone();
    }
    let fd = &prog.fns[f];
    if fd.is_extern {
        let r = fd.attrs.stack_max.map(|(b, _)| (b, vec![f]));
        memo.insert(f, r.clone());
        return r;
    }
    if path.contains(&f) || cyclic(f) && path.len() > 64 {
        return Some((frames[f].total, vec![f])); // recursion: reported separately
    }
    path.push(f);
    let mut best: Option<(u64, Vec<usize>)> = Some((frames[f].lib_cost, Vec::new()));
    for c in &calls[f] {
        if path.contains(&c.callee) {
            continue;
        }
        match worst(prog, c.callee, calls, frames, memo, path, cyclic) {
            Some((w, chain)) => {
                if let Some((bw, _)) = &best {
                    if w > *bw {
                        best = Some((w, chain));
                    }
                }
            }
            None => best = None,
        }
        if best.is_none() {
            break;
        }
    }
    path.pop();
    let r = best.map(|(w, mut chain)| {
        chain.insert(0, f);
        (w + frames[f].total, chain)
    });
    memo.insert(f, r.clone());
    r
}

fn frame_of(prog: &Program, f: &FnDef, temps: &[Type], lib_cost: u64, target: &Target) -> Frame {
    let mut off = target.frame_overhead;
    let mut params = 0;
    let mut locals = 0;
    let mut tmp = 0;
    let slot = |off: &mut u64, size: u64, align: u64| -> u64 {
        let before = *off;
        *off = align_up(*off, align) + size;
        *off - before
    };
    for (i, l) in f.locals.iter().enumerate() {
        let (s, a) = if l.by_ref { (target.ptr_size, target.ptr_size) } else { prog.layout(&l.ty, target) };
        if i < f.params.len() {
            params += slot(&mut off, s, a);
        } else {
            locals += slot(&mut off, s, a);
        }
    }
    // the function's own aggregate return value is built in a frame slot
    if f.ret.is_aggregate() {
        let (s, a) = prog.layout(&f.ret, target);
        tmp += slot(&mut off, s, a);
    }
    for t in temps {
        let (s, a) = prog.layout(t, target);
        tmp += slot(&mut off, s, a);
    }
    let total = align_up(off + target.realign_slack, target.stack_align);
    Frame { params, locals, temps: tmp, overhead: target.frame_overhead + (total - off), total, lib_cost }
}

/// Human-readable stack report for `tyc check --stack-report`.
pub fn report(prog: &Program, rt: &RtAnalysis) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "stack report (target `{}`, frame model SPEC.md §7.1)", rt.target.name);
    let w = rt.stack.iter().map(|e| prog.fns[e.func].name.len()).max().unwrap_or(0).max(28);
    let _ = writeln!(out, "{:<w$} {:>8} {:>10} {:>8}  worst-case chain", "function", "frame", "worst", "budget");
    for e in &rt.stack {
        let f = &prog.fns[e.func];
        if !f.attrs.realtime {
            continue;
        }
        let worst = e.worst.map(|w| format!("{} B", w)).unwrap_or_else(|| "unknown".into());
        let budget = f.attrs.stack_max.map(|(b, _)| format!("{} B", b)).unwrap_or_else(|| "-".into());
        let chain: Vec<&str> = e.chain.iter().map(|&g| prog.fns[g].name.as_str()).collect();
        let _ =
            writeln!(out, "{:<w$} {:>6} B {:>10} {:>8}  {}", f.name, e.frame.total, worst, budget, chain.join(" -> "));
    }
    out
}
