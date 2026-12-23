//! Patterns and exhaustiveness checking.

use super::{ide, suggest, Checker};
use crate::ast;
use crate::diag::{Diagnostic, Span};
use crate::hir::*;

impl<'a> Checker<'a> {
    fn pat_mismatch(&mut self, sp: Span, what: &str, ty: &Type) -> Pat {
        if !ty.is_error() {
            let msg = format!("pattern `{}` cannot match a value of type `{}`", what, self.ts(ty));
            self.err(Diagnostic::error("E2001", sp, msg));
        }
        Pat::Wild
    }

    pub(crate) fn pat(&mut self, p: &ast::Pattern, ty: &Type) -> Pat {
        match &p.kind {
            ast::PatKind::Wild => Pat::Wild,
            ast::PatKind::Ident(id) => {
                let n = id.name.as_str();
                if ide::is_cursor(id) {
                    self.complete_pattern(ty);
                }
                if n == "None" {
                    return match ty {
                        Type::Option(_) => Pat::None,
                        _ => self.pat_mismatch(p.span, n, ty),
                    };
                }
                match ty {
                    Type::Enum(i) => {
                        if let Some(v) = self.p.enums[*i].variants.iter().position(|x| x == n) {
                            self.note_member(id, self.p.enums[*i].span, None);
                            return Pat::Enum(v);
                        }
                    }
                    Type::Fsm(i) => {
                        if let Some(s) = self.p.fsms[*i].state_index(n) {
                            self.note_member(id, self.p.fsms[*i].span, None);
                            return Pat::Fsm(s);
                        }
                    }
                    _ => {}
                }
                if n.starts_with(|c: char| c.is_ascii_uppercase()) {
                    // capitalised names are never bindings: catch typos like `Hovr`
                    let (cands, what): (Vec<String>, String) = match ty {
                        Type::Enum(i) => {
                            (self.p.enums[*i].variants.clone(), format!("enum `{}`", self.p.enums[*i].name))
                        }
                        Type::Fsm(i) => (self.p.fsms[*i].states.clone(), format!("fsm `{}`", self.p.fsms[*i].name)),
                        _ => (Vec::new(), format!("type `{}`", self.ts(ty))),
                    };
                    let mut d =
                        Diagnostic::error("E1001", p.span, format!("{} has no variant or state named `{}`", what, n));
                    if let Some(s) = suggest(n, cands.iter().map(String::as_str)) {
                        d = d.help(format!("did you mean `{}`?", s));
                    }
                    if !ty.is_error() {
                        self.err(d);
                    }
                    return Pat::Wild;
                }
                self.note_variable(id, ty, false, LocalKind::PatBind, true);
                let id = self.declare(n, ty.clone(), false, LocalKind::PatBind, p.span);
                Pat::Bind(id)
            }
            ast::PatKind::Path(segs) => {
                let shown = segs.iter().map(|s| s.name.as_str()).collect::<Vec<_>>().join("::");
                if segs.len() < 2 {
                    return self.pat_mismatch(p.span, &shown, ty);
                }
                let prefix = &segs[..segs.len() - 1];
                if ide::is_cursor(&segs[segs.len() - 1]) {
                    self.complete_path(prefix, true);
                }
                let resolved = match self.type_prefix(prefix) {
                    Some((t, used)) if used == prefix.len() => {
                        self.note_member(&segs[used], self.span_of(t), None);
                        Some(t.to_type())
                    }
                    _ => None,
                };
                let tn = &prefix.iter().map(|s| s.name.as_str()).collect::<Vec<_>>().join("::");
                let vn = &segs[segs.len() - 1].name;
                let vspan = segs[segs.len() - 1].span;
                match ty {
                    Type::Enum(i) if resolved.as_ref() == Some(ty) => {
                        match self.p.enums[*i].variants.iter().position(|x| x == vn) {
                            Some(v) => Pat::Enum(v),
                            None => {
                                self.err(Diagnostic::error(
                                    "E1001",
                                    vspan,
                                    format!("enum `{}` has no variant `{}`", tn, vn),
                                ));
                                Pat::Wild
                            }
                        }
                    }
                    Type::Fsm(i) if resolved.as_ref() == Some(ty) => match self.p.fsms[*i].state_index(vn) {
                        Some(s) => Pat::Fsm(s),
                        None => {
                            let mut d =
                                Diagnostic::error("E1001", vspan, format!("fsm `{}` has no state `{}`", tn, vn));
                            if let Some(s) = suggest(vn, self.p.fsms[*i].states.iter().map(String::as_str)) {
                                d = d.help(format!("did you mean `{}`?", s));
                            }
                            self.err(d);
                            Pat::Wild
                        }
                    },
                    _ => self.pat_mismatch(p.span, &shown, ty),
                }
            }
            ast::PatKind::Ctor(name, sub) => match (name.name.as_str(), ty) {
                ("Some", Type::Option(t)) => {
                    let t = (**t).clone();
                    Pat::Some(Box::new(self.pat(sub, &t)))
                }
                ("Ok", Type::Result(t, _)) => {
                    let t = (**t).clone();
                    Pat::Ok(Box::new(self.pat(sub, &t)))
                }
                ("Err", Type::Result(_, e)) => {
                    let e = (**e).clone();
                    Pat::Err(Box::new(self.pat(sub, &e)))
                }
                ("Some" | "Ok" | "Err", _) => {
                    let n = format!("{}(..)", name.name);
                    self.pat_mismatch(p.span, &n, ty)
                }
                _ => {
                    self.err(Diagnostic::error(
                        "E1001",
                        name.span,
                        format!("unknown pattern constructor `{}`", name.name),
                    ));
                    Pat::Wild
                }
            },
            ast::PatKind::Int(v) => match ty {
                Type::Num(k, u) if k.is_int() && u.is_dimensionless() => Pat::Int(*v),
                _ => self.pat_mismatch(p.span, &v.to_string(), ty),
            },
            ast::PatKind::Bool(b) => match ty {
                Type::Bool => Pat::Bool(*b),
                _ => self.pat_mismatch(p.span, &b.to_string(), ty),
            },
        }
    }

    /// Whether `pats` (in order) cover every value of `ty`. Every constructor
    /// has at most one field, so per-constructor recursion is exact.
    fn covers(&self, pats: &[&Pat], ty: &Type) -> bool {
        if pats.iter().any(|p| p.irrefutable()) {
            return true;
        }
        match ty {
            Type::Error => true,
            Type::Bool => {
                pats.iter().any(|p| matches!(p, Pat::Bool(true))) && pats.iter().any(|p| matches!(p, Pat::Bool(false)))
            }
            Type::Enum(i) => {
                (0..self.p.enums[*i].variants.len()).all(|v| pats.iter().any(|p| matches!(p, Pat::Enum(x) if *x == v)))
            }
            Type::Fsm(i) => {
                (0..self.p.fsms[*i].states.len()).all(|v| pats.iter().any(|p| matches!(p, Pat::Fsm(x) if *x == v)))
            }
            Type::Option(t) => {
                let subs: Vec<&Pat> =
                    pats.iter().filter_map(|p| if let Pat::Some(s) = p { Some(&**s) } else { None }).collect();
                pats.iter().any(|p| matches!(p, Pat::None)) && self.covers(&subs, t)
            }
            Type::Result(a, b) => {
                let oks: Vec<&Pat> =
                    pats.iter().filter_map(|p| if let Pat::Ok(s) = p { Some(&**s) } else { None }).collect();
                let errs: Vec<&Pat> =
                    pats.iter().filter_map(|p| if let Pat::Err(s) = p { Some(&**s) } else { None }).collect();
                self.covers(&oks, a) && self.covers(&errs, b)
            }
            _ => false,
        }
    }

    fn missing(&self, pats: &[&Pat], ty: &Type) -> Vec<String> {
        match ty {
            Type::Bool => [true, false]
                .iter()
                .filter(|b| !pats.iter().any(|p| matches!(p, Pat::Bool(x) if x == *b)))
                .map(|b| b.to_string())
                .collect(),
            Type::Enum(i) => {
                let e = &self.p.enums[*i];
                (0..e.variants.len())
                    .filter(|v| !pats.iter().any(|p| matches!(p, Pat::Enum(x) if x == v)))
                    .map(|v| format!("{}::{}", e.name, e.variants[v]))
                    .collect()
            }
            Type::Fsm(i) => {
                let f = &self.p.fsms[*i];
                (0..f.states.len())
                    .filter(|v| !pats.iter().any(|p| matches!(p, Pat::Fsm(x) if x == v)))
                    .map(|v| f.states[v].clone())
                    .collect()
            }
            Type::Option(t) => {
                let mut out = Vec::new();
                if !pats.iter().any(|p| matches!(p, Pat::None)) {
                    out.push("None".to_string());
                }
                let subs: Vec<&Pat> =
                    pats.iter().filter_map(|p| if let Pat::Some(s) = p { Some(&**s) } else { None }).collect();
                if !self.covers(&subs, t) {
                    let inner = self.missing(&subs, t);
                    if inner.is_empty() {
                        out.push("Some(_)".into());
                    }
                    out.extend(inner.into_iter().map(|m| format!("Some({})", m)));
                }
                out
            }
            Type::Result(a, b) => {
                let mut out = Vec::new();
                let oks: Vec<&Pat> =
                    pats.iter().filter_map(|p| if let Pat::Ok(s) = p { Some(&**s) } else { None }).collect();
                let errs: Vec<&Pat> =
                    pats.iter().filter_map(|p| if let Pat::Err(s) = p { Some(&**s) } else { None }).collect();
                if !self.covers(&oks, a) {
                    let inner = self.missing(&oks, a);
                    if inner.is_empty() {
                        out.push("Ok(_)".into());
                    }
                    out.extend(inner.into_iter().map(|m| format!("Ok({})", m)));
                }
                if !self.covers(&errs, b) {
                    let inner = self.missing(&errs, b);
                    if inner.is_empty() {
                        out.push("Err(_)".into());
                    }
                    out.extend(inner.into_iter().map(|m| format!("Err({})", m)));
                }
                out
            }
            _ => vec!["_".into()],
        }
    }

    pub(crate) fn check_exhaustive(&mut self, arms: &[Arm], ty: &Type, sp: Span, scrut_span: Span) {
        let pats: Vec<&Pat> = arms.iter().map(|a| &a.pat).collect();
        if self.covers(&pats, ty) {
            return;
        }
        let missing = self.missing(&pats, ty);
        let list = missing.iter().map(|m| format!("`{}`", m)).collect::<Vec<_>>().join(", ");
        let d = if let Type::Fsm(i) = ty {
            Diagnostic::error(
                "E4104",
                sp,
                format!(
                    "non-exhaustive match on fsm `{}`: state{} {} not covered",
                    self.p.fsms[*i].name,
                    if missing.len() > 1 { "s" } else { "" },
                    list
                ),
            )
            .secondary(scrut_span, "every state of a verified fsm must be handled")
            .help("add arms for the missing states, or a `_` arm")
        } else {
            Diagnostic::error("E2009", sp, format!("non-exhaustive match on `{}`: {} not covered", self.ts(ty), list))
                .help("add the missing arms, or a `_` arm")
        };
        self.err(d);
    }
}
