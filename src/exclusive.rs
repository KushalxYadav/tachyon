//! The Law of Exclusivity (E3001) for statics.
//!
//! `check/calls.rs` compares the arguments of a call with each other. A static
//! passed `mut` can also be reached by its own name: by the function that is
//! called, or by a call in another argument. This pass knows every static that
//! a function uses, itself or through other functions, and refuses both. With
//! that, a `mut` parameter is the only name of its memory while the function
//! runs, on which the bounds proof and the evaluation order rely.

use std::collections::{HashMap, HashSet, VecDeque};

use crate::diag::{Diagnostic, Diags, Span};
use crate::hir::*;

/// What a function does itself.
#[derive(Default)]
struct Own {
    /// The places in statics that it uses, and where.
    places: Vec<(Place, Span)>,
    calls: Vec<usize>,
}

/// How a function gets to a use of a static: the functions on the way,
/// starting with itself, and the place in the last one.
type Way = (Vec<usize>, Span);

fn calls<'e>(e: &'e Expr, f: &mut dyn FnMut(&'e Expr)) {
    if matches!(e.kind, ExprKind::Call(..) | ExprKind::Method(..)) {
        f(e);
    }
    visit_children(e, &mut |x| calls(x, f));
}

fn body_calls<'e>(b: &'e Block, f: &mut dyn FnMut(&'e Expr)) {
    visit_block(b, &mut |e| calls(e, f));
}

fn own(f: &FnDef) -> Own {
    let mut own = Own::default();
    if let Some(b) = &f.body {
        visit_block(b, &mut |e| places_accessed(e, &mut own.places));
        own.places.retain(|(p, _)| matches!(p.root, Root::Static(_)));
        body_calls(b, &mut |e| own.calls.extend(callee(e)));
        own.calls.sort_unstable();
        own.calls.dedup();
    }
    own
}

fn callee(e: &Expr) -> Option<usize> {
    match e.kind {
        ExprKind::Call(f, _) => Some(f),
        _ => None,
    }
}

struct Checker<'a> {
    prog: &'a Program,
    own: Vec<Own>,
    diags: &'a mut Diags,
}

impl Checker<'_> {
    /// The shortest way from `func` to a use of something in `place`.
    fn way(&self, func: usize, place: &Place) -> Option<Way> {
        let mut from: HashMap<usize, usize> = HashMap::new();
        let mut seen = HashSet::from([func]);
        let mut queue = VecDeque::from([func]);
        while let Some(f) = queue.pop_front() {
            if let Some((_, span)) = self.own[f].places.iter().find(|(p, _)| p.overlaps(place)) {
                let mut path = vec![f];
                while let Some(&caller) = from.get(&path[path.len() - 1]) {
                    path.push(caller);
                }
                path.reverse();
                return Some((path, *span));
            }
            for &g in &self.own[f].calls {
                if seen.insert(g) {
                    from.insert(g, f);
                    queue.push_back(g);
                }
            }
        }
        None
    }

    /// Refuses `func` if it can reach what is passed `mut` as `arg`.
    /// `callee`: it is the function that is called, not one in an argument.
    fn conflict(&mut self, arg: &Expr, place: &Place, func: usize, callee: bool, at: Span) -> bool {
        let Root::Static(id) = place.root else { return false };
        let Some((path, used)) = self.way(func, place) else { return false };
        let (name, fname) = (&self.prog.statics[id].name, &self.prog.fns[func].name);
        let path: Vec<String> = path.iter().map(|f| format!("`{}`", self.prog.fns[*f].name)).collect();
        let mut d = Diagnostic::error(
            "E3001",
            arg.span,
            format!("overlapping access to `{}` violates the Law of Exclusivity", name),
        )
        .label(format!("`{}` is passed as `mut` here", name));
        if !callee {
            d = d.secondary(at, format!("and this argument calls `{}`, which uses it too", fname));
        }
        d = d.secondary(used, if callee { "but it is also used by its own name here" } else { "used here" });
        if path.len() > 1 {
            d = d.note(format!("the access is reached through {}", path.join(" -> ")));
        }
        d = d.note("a `mut` argument must be the only access to its memory for the duration of the call");
        self.diags.push(if callee {
            d.help(format!("use only the parameter in `{}`, or pass a local copy and store it afterwards", fname))
        } else {
            d.help("call the function first and put its result into a `let` binding")
        });
        true
    }

    fn call(&mut self, e: &Expr) {
        let args: Vec<(bool, &Expr)> = match &e.kind {
            ExprKind::Call(_, args) => args.iter().map(|a| (a.mutable, &a.expr)).collect(),
            ExprKind::Method(m, r, args) if m.mutates() => {
                std::iter::once((true, &**r)).chain(args.iter().map(|a| (false, a))).collect()
            }
            _ => return,
        };
        for (i, (mutable, arg)) in args.iter().enumerate() {
            let Some(place) = place_of(arg).filter(|p| *mutable && matches!(p.root, Root::Static(_))) else {
                continue;
            };
            if callee(e).is_some_and(|f| self.conflict(arg, &place, f, true, e.span)) {
                continue;
            }
            let mut inner = Vec::new();
            for (_, other) in args.iter().enumerate().filter(|(j, _)| *j != i).map(|(_, a)| a) {
                calls(other, &mut |c| inner.extend(callee(c).map(|f| (f, c.span))));
            }
            let _ = inner.into_iter().any(|(f, sp)| self.conflict(arg, &place, f, false, sp));
        }
    }
}

pub fn verify(prog: &Program, diags: &mut Diags) {
    if prog.statics.is_empty() {
        return;
    }
    let mut c = Checker { prog, own: prog.fns.iter().map(own).collect(), diags };
    for f in &prog.fns {
        if let Some(b) = &f.body {
            let from = c.diags.items.len();
            body_calls(b, &mut |e| c.call(e));
            c.diags.in_instance(from, &f.name, f.instance_of);
        }
    }
}
