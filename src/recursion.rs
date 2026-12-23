//! Recursion that can never return (E2022).
//!
//! A function on a cycle of calls must be able to return without going round
//! it again. It is not enough to refuse functions in which every path leads
//! back to them: GCC (`-Winfinite-recursion`) also rejects the C code if the
//! other paths end in an endless loop or in `exit`, and it sees through small
//! functions, which it inlines first. "Can return" covers all of these.
//!
//! `bounds.rs` finds the paths that are impossible. What it does not see, a C
//! compiler may: that `a < b && a >= b` never holds for two variables.
//!
//! Real-time functions may not be recursive at all (E4001).

use crate::bounds;
use crate::diag::{Diagnostic, Diags};
use crate::hir::*;
use crate::realtime::{call_graph, find_cycle, CallSite, Tarjan};

/// C functions that never return, which GCC and Clang know by name.
const ENDS_PROGRAM: [&str; 3] = ["abort", "exit", "_Exit"];

pub fn verify(prog: &Program, calls: &[Vec<CallSite>], diags: &mut Diags) {
    let graph = call_graph(prog, calls);
    let (comp, ncomp) = Tarjan::run(&graph);
    let mut members = vec![Vec::new(); ncomp];
    for (f, c) in comp.iter().enumerate() {
        members[*c].push(f);
    }
    let recursive = |f: usize| members[comp[f]].len() > 1 || graph[f].contains(&f);
    if !(0..graph.len()).any(recursive) {
        return;
    }
    let mut callers = vec![Vec::new(); graph.len()];
    for (f, callees) in graph.iter().enumerate() {
        callees.iter().for_each(|g| callers[*g].push(f));
    }

    // No function returns until it is shown to. What a component calls is
    // settled before it; within one, a function that turns out to return may
    // let its callers do so.
    let mut stuck: Vec<bool> =
        prog.fns.iter().map(|f| !f.is_extern || ENDS_PROGRAM.contains(&f.name.as_str())).collect();
    for m in &members {
        let mut todo = m.clone();
        while let Some(f) = todo.pop() {
            if stuck[f] && bounds::can_return(prog, &prog.fns[f], &stuck) {
                stuck[f] = false;
                todo.extend(callers[f].iter().filter(|g| comp[**g] == comp[f]));
            }
        }
    }

    // one report for each cycle, not for each function on it
    let mut shown = vec![false; graph.len()];
    for (fid, f) in prog.fns.iter().enumerate() {
        let realtime = || members[comp[fid]].iter().any(|g| prog.fns[*g].attrs.realtime);
        if !stuck[fid] || shown[fid] || !recursive(fid) || realtime() {
            continue;
        }
        let cycle = find_cycle(&graph, &comp, fid);
        cycle.iter().for_each(|g| shown[*g] = true);
        let names: Vec<&str> = cycle.iter().map(|&i| prog.fns[i].name.as_str()).collect();
        let direct = names.len() == 2;
        let through = if direct { String::new() } else { format!(" through `{}`", names[1]) };
        let site = calls[fid].iter().find(|c| c.callee == cycle[1]).unwrap();
        let from = diags.items.len();
        let mut d = Diagnostic::error(
            "E2022",
            f.name_span,
            format!("`{}` calls itself{} and can never return", f.name, through),
        )
        .label("no path through this function returns without calling it again")
        .secondary(site.span, format!("this call leads back to `{}`", f.name));
        // another reason why a path does not return
        if let Some(c) = calls[fid].iter().find(|c| stuck[c.callee] && comp[c.callee] != comp[fid]) {
            d = d.secondary(c.span, format!("`{}` never returns either", prog.fns[c.callee].name));
        }
        if !direct {
            d = d.note(format!("cycle: {}", names.join(" -> ")));
        }
        diags.push(
            d.help("return before the call when there is nothing left to do, or use `loop` for work that never ends"),
        );
        diags.in_instance(from, &f.name, f.instance_of);
    }
}
