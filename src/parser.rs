//! Recursive-descent parser producing the AST.
//!
//! Unit annotations are LL(1): `[` directly after a numeric literal (in
//! expressions) or after a type name (in types) always starts a unit.

use crate::ast::*;
use crate::diag::{Diagnostic, Diags, Span};
use crate::lexer::{Tok, Token};

type PResult<T> = Result<T, ()>;

/// Maximum syntactic nesting depth; bounds recursion in every later pass.
pub const MAX_DEPTH: u32 = 256;

pub struct Parser<'d> {
    toks: Vec<Token>,
    pos: usize,
    diags: &'d mut Diags,
    no_struct: bool,
    depth: u32,
    depth_reported: bool,
    /// The type of `self` while parsing an `impl` block or a trait.
    self_ty: Option<TypeExprKind>,
}

pub fn parse(toks: Vec<Token>, diags: &mut Diags) -> Program {
    let mut p = Parser { toks, pos: 0, diags, no_struct: false, depth: 0, depth_reported: false, self_ty: None };
    p.program()
}

impl<'d> Parser<'d> {
    // ---------------------------------------------------------------- utils
    fn enter(&mut self) -> PResult<()> {
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            self.depth -= 1;
            if !self.depth_reported {
                self.depth_reported = true;
                let sp = self.span();
                self.diags.push(Diagnostic::error(
                    "E0101",
                    sp,
                    format!("nesting is too deep (limit {} levels)", MAX_DEPTH),
                ));
            }
            // skip the rest of the input: recovery inside a pathological
            // nest would only produce cascading errors
            self.pos = self.toks.len() - 1;
            return Err(());
        }
        Ok(())
    }

    fn peek(&self) -> &Tok {
        &self.toks[self.pos].tok
    }

    fn peek_at(&self, n: usize) -> &Tok {
        let i = (self.pos + n).min(self.toks.len() - 1);
        &self.toks[i].tok
    }

    fn span(&self) -> Span {
        self.toks[self.pos].span
    }

    fn prev_span(&self) -> Span {
        if self.pos == 0 {
            Span::DUMMY
        } else {
            self.toks[self.pos - 1].span
        }
    }

    fn bump(&mut self) -> Token {
        let t = self.toks[self.pos].clone();
        if self.pos < self.toks.len() - 1 {
            self.pos += 1;
        }
        t
    }

    fn at(&self, t: &Tok) -> bool {
        self.peek() == t
    }

    fn eat(&mut self, t: &Tok) -> bool {
        if self.at(t) {
            self.bump();
            true
        } else {
            false
        }
    }

    fn err_expected(&mut self, what: &str) {
        let found = self.peek().describe();
        let sp = self.span();
        self.diags.push(
            Diagnostic::error("E0101", sp, format!("expected {}, found {}", what, found))
                .label(format!("expected {}", what)),
        );
    }

    fn expect(&mut self, t: Tok) -> PResult<Span> {
        if self.at(&t) {
            Ok(self.bump().span)
        } else {
            self.err_expected(&format!("`{}`", t.text()));
            Err(())
        }
    }

    fn ident(&mut self) -> PResult<Ident> {
        if let Tok::Ident(name) = self.peek().clone() {
            let span = self.bump().span;
            Ok(Ident { name, span })
        } else {
            self.err_expected("identifier");
            Err(())
        }
    }

    fn at_contextual(&self, word: &str) -> bool {
        matches!(self.peek(), Tok::Ident(s) if s == word)
    }

    /// `trait` is a word of its own only before the name of one.
    fn at_trait(&self) -> bool {
        self.at_contextual("trait") && matches!(self.peek_at(1), Tok::Ident(_))
    }

    /// `>` that is immediately followed (no whitespace) by another `>`.
    fn adjacent(&self, n: usize) -> bool {
        let a = self.toks[(self.pos + n).min(self.toks.len() - 1)].span;
        let b = self.toks[(self.pos + n + 1).min(self.toks.len() - 1)].span;
        a.hi == b.lo
    }

    fn sync_item(&mut self) {
        loop {
            match self.peek() {
                Tok::Eof
                | Tok::Fn
                | Tok::Struct
                | Tok::Enum
                | Tok::Const
                | Tok::Fsm
                | Tok::Extern
                | Tok::At
                | Tok::Pub
                | Tok::Import
                | Tok::Impl
                | Tok::Static => return,
                _ if self.at_trait() => return,
                _ => {
                    self.bump();
                }
            }
        }
    }

    // ---------------------------------------------------------------- items
    fn program(&mut self) -> Program {
        let mut items = Vec::new();
        while !self.at(&Tok::Eof) {
            let start = self.pos;
            match self.item() {
                Ok(it) => items.push(it),
                Err(()) => {
                    if self.pos == start {
                        self.bump();
                    }
                    self.sync_item();
                }
            }
        }
        Program { items }
    }

    fn attrs(&mut self) -> PResult<Vec<Attr>> {
        let mut attrs = Vec::new();
        while self.at(&Tok::At) {
            let lo = self.bump().span;
            let name = self.ident()?;
            let mut args = Vec::new();
            let mut has_parens = false;
            if self.eat(&Tok::LParen) {
                has_parens = true;
                while !self.at(&Tok::RParen) {
                    let key = if matches!(self.peek(), Tok::Ident(_)) && self.peek_at(1) == &Tok::Eq {
                        let k = self.ident()?;
                        self.bump();
                        Some(k)
                    } else {
                        None
                    };
                    let value = self.expr()?;
                    args.push(AttrArg { key, value });
                    if !self.eat(&Tok::Comma) {
                        break;
                    }
                }
                self.expect(Tok::RParen)?;
            }
            attrs.push(Attr { name, args, has_parens, span: lo.to(self.prev_span()) });
        }
        Ok(attrs)
    }

    fn item(&mut self) -> PResult<Item> {
        let lo = self.span();
        if self.at(&Tok::Import) {
            return self.import_decl().map(Item::Import);
        }
        if self.at(&Tok::Impl) {
            return self.impl_decl().map(Item::Impl);
        }
        let attrs = self.attrs()?;
        let lo = if attrs.is_empty() { lo } else { self.span() };
        let public = self.eat(&Tok::Pub);
        match self.peek() {
            Tok::Fn => self.fn_decl(attrs, public, lo, false).map(Item::Fn),
            Tok::Extern => self.extern_decl(attrs, public, lo).map(Item::Extern),
            Tok::Struct => self.struct_decl(attrs, public, lo).map(Item::Struct),
            Tok::Enum => self.enum_decl(attrs, public, lo).map(Item::Enum),
            Tok::Const => self.const_decl(attrs, public, lo).map(Item::Const),
            Tok::Fsm => self.fsm_decl(attrs, public, lo).map(Item::Fsm),
            Tok::Static => self.static_decl(attrs, public, lo).map(Item::Static),
            Tok::Import => {
                let sp = self.span();
                self.diags.push(Diagnostic::error("E0101", sp, "`import` cannot take attributes or `pub`"));
                Err(())
            }
            _ if self.at_trait() => self.trait_decl(attrs, public, lo).map(Item::Trait),
            _ => {
                self.err_expected("an item (`fn`, `struct`, `enum`, `const`, `fsm`, `trait`, `extern` or `import`)");
                Err(())
            }
        }
    }

    fn impl_decl(&mut self) -> PResult<ImplDecl> {
        let lo = self.expect(Tok::Impl)?;
        if self.at(&Tok::Lt) {
            let sp = self.span();
            self.diags.push(
                Diagnostic::error("E0101", sp, "`impl` takes no generic parameters of its own")
                    .help("repeat the parameters of the type after its name: `impl Filter<T, [U]> { .. }`"),
            );
            self.generic_params()?;
        }
        let mut named = self.bound(false)?;
        let mut of = None;
        if self.eat(&Tok::For) {
            of = Some(std::mem::replace(&mut named, self.bound(true)?));
        }
        let Bound { module, name: target, args, unit, .. } = named;
        let unit = unit.map(|u| u.span);
        let me = TypeExprKind::Named { module: module.clone(), name: target.clone(), args: args.clone(), unit: None };
        let fns = self.members(me, if of.is_some() { "`impl` of a trait" } else { "`impl`" })?;
        Ok(ImplDecl { of, module, target, args, unit, fns, span: lo.to(self.prev_span()) })
    }

    /// `trait` at this place is an ordinary identifier to the lexer.
    fn trait_decl(&mut self, attrs: Vec<Attr>, public: bool, lo: Span) -> PResult<TraitDecl> {
        self.bump();
        let name = self.ident()?;
        let generics = self.generic_params()?;
        if self.at(&Tok::Colon) {
            self.diags.push(
                Diagnostic::error("E0101", self.span(), "a trait cannot require another one")
                    .help("ask for both where they are needed: `fn f<T: A + B>(..)`"),
            );
            while matches!(self.peek(), Tok::Colon | Tok::Plus) {
                self.bump();
                self.bound(false)?;
            }
        }
        let me = TypeExprKind::Named {
            module: None,
            name: Ident { name: "Self".into(), span: name.span },
            args: Vec::new(),
            unit: None,
        };
        let fns = self.members(me, "trait")?;
        Ok(TraitDecl { attrs, public, name, generics, fns, span: lo.to(self.prev_span()) })
    }

    /// The functions in the braces of an `impl` block or a trait.
    fn members(&mut self, me: TypeExprKind, what: &str) -> PResult<Vec<FnDecl>> {
        self.expect(Tok::LBrace)?;
        let saved = self.self_ty.replace(me);
        let mut fns = Vec::new();
        let mut result = Ok(());
        while !self.at(&Tok::RBrace) && !self.at(&Tok::Eof) {
            let flo = self.span();
            let r = self.attrs().and_then(|attrs| {
                let flo = if attrs.is_empty() { flo } else { self.span() };
                let sp = self.span();
                let public = self.eat(&Tok::Pub);
                if !self.at(&Tok::Fn) {
                    self.err_expected(&format!("`fn` inside {}", what));
                    return Err(());
                }
                if public && what != "`impl`" {
                    let msg = "the functions of a trait are as visible as the trait itself";
                    self.diags.push(Diagnostic::error("E0101", sp, msg).help("remove `pub`"));
                }
                self.fn_decl(attrs, public, flo, what == "trait")
            });
            match r {
                Ok(f) => fns.push(f),
                Err(()) => {
                    result = Err(());
                    break;
                }
            }
        }
        self.self_ty = saved;
        result?;
        self.expect(Tok::RBrace)?;
        Ok(fns)
    }

    fn static_decl(&mut self, attrs: Vec<Attr>, public: bool, lo: Span) -> PResult<StaticDecl> {
        self.expect(Tok::Static)?;
        if !self.eat(&Tok::Mut) {
            let sp = self.span();
            self.diags.push(
                Diagnostic::error("E0101", sp, "expected `mut` after `static`")
                    .help("statics are mutable shared state (`static mut X: T = ..;`); use `const` for constants"),
            );
            return Err(());
        }
        let name = self.ident()?;
        self.expect(Tok::Colon)?;
        let ty = self.ty()?;
        self.expect(Tok::Eq)?;
        let value = self.expr()?;
        self.expect(Tok::Semi)?;
        Ok(StaticDecl { attrs, public, name, ty, value, span: lo.to(self.prev_span()) })
    }

    fn import_decl(&mut self) -> PResult<ImportDecl> {
        let lo = self.expect(Tok::Import)?;
        let mut path = vec![self.ident()?];
        while self.eat(&Tok::ColonColon) {
            path.push(self.ident()?);
        }
        let alias = if self.eat(&Tok::As) { Some(self.ident()?) } else { None };
        self.expect(Tok::Semi)?;
        Ok(ImportDecl { path, alias, span: lo.to(self.prev_span()) })
    }

    fn params(&mut self) -> PResult<Vec<Param>> {
        self.expect(Tok::LParen)?;
        let mut params = Vec::new();
        while !self.at(&Tok::RParen) {
            let lo = self.span();
            let mutable = self.eat(&Tok::Mut);
            let name = self.ident()?;
            // receiver: `self` / `mut self` as the first parameter of a method
            if name.name == "self" && !self.at(&Tok::Colon) {
                match (&self.self_ty, params.is_empty()) {
                    (Some(t), true) => {
                        let ty = TypeExpr { kind: t.clone(), span: name.span };
                        params.push(Param { mutable, name, ty, span: lo.to(self.prev_span()) });
                    }
                    _ => {
                        self.diags.push(Diagnostic::error(
                            "E0101",
                            name.span,
                            "`self` is only allowed as the first parameter of a method in an `impl` block or a trait",
                        ));
                        return Err(());
                    }
                }
                if !self.eat(&Tok::Comma) {
                    break;
                }
                continue;
            }
            self.expect(Tok::Colon)?;
            let ty = self.ty()?;
            params.push(Param { mutable, name, ty, span: lo.to(self.prev_span()) });
            if !self.eat(&Tok::Comma) {
                break;
            }
        }
        self.expect(Tok::RParen)?;
        Ok(params)
    }

    fn ret_type(&mut self) -> PResult<Option<TypeExpr>> {
        if self.eat(&Tok::Arrow) {
            Ok(Some(self.ty()?))
        } else {
            Ok(None)
        }
    }

    /// `where m in A | B -> C, s.n in _ -> D`
    fn state_clauses(&mut self) -> PResult<Vec<StateClause>> {
        let mut out = Vec::new();
        if !self.at_contextual("where") {
            return Ok(out);
        }
        self.bump();
        loop {
            let lo = self.span();
            let mut place = vec![self.ident()?];
            while self.eat(&Tok::Dot) {
                place.push(self.ident()?);
            }
            self.expect(Tok::In)?;
            let entry = if self.at_contextual("_") {
                self.bump();
                None
            } else {
                Some(self.state_set()?)
            };
            let exit = if self.eat(&Tok::Arrow) { Some(self.state_set()?) } else { None };
            out.push(StateClause { place, entry, exit, span: lo.to(self.prev_span()) });
            if !self.eat(&Tok::Comma) || !matches!(self.peek(), Tok::Ident(_)) {
                return Ok(out);
            }
        }
    }

    /// `A | m::F::B`
    fn state_set(&mut self) -> PResult<Vec<Vec<Ident>>> {
        let mut out = Vec::new();
        loop {
            let mut path = vec![self.ident()?];
            while self.eat(&Tok::ColonColon) {
                path.push(self.ident()?);
            }
            out.push(path);
            if !self.eat(&Tok::Pipe) {
                return Ok(out);
            }
        }
    }

    fn fn_decl(&mut self, attrs: Vec<Attr>, public: bool, lo: Span, in_trait: bool) -> PResult<FnDecl> {
        self.expect(Tok::Fn)?;
        let name = self.ident()?;
        let generics = self.generic_params()?;
        let params = self.params()?;
        let has_self = params.first().is_some_and(|p| p.name.name == "self" && p.ty.span == p.name.span);
        let ret = self.ret_type()?;
        let states = self.state_clauses()?;
        let body = if in_trait && self.eat(&Tok::Semi) {
            None
        } else {
            if in_trait && !self.at(&Tok::LBrace) {
                self.err_expected("`;`, or a default body in `{ .. }`");
                return Err(());
            }
            Some(self.block()?)
        };
        Ok(FnDecl { attrs, public, has_self, name, generics, params, ret, states, body, span: lo.to(self.prev_span()) })
    }

    fn extern_decl(&mut self, attrs: Vec<Attr>, public: bool, lo: Span) -> PResult<ExternDecl> {
        self.expect(Tok::Extern)?;
        let abi = match self.peek().clone() {
            Tok::Str(s) => {
                let sp = self.bump().span;
                if s != "C" {
                    self.diags.push(
                        Diagnostic::error("E0101", sp, format!("unsupported ABI \"{}\"", s))
                            .help("only `extern \"C\"` is supported"),
                    );
                }
                s
            }
            _ => {
                self.err_expected("ABI string `\"C\"`");
                return Err(());
            }
        };
        self.expect(Tok::Fn)?;
        let name = self.ident()?;
        let params = self.params()?;
        let ret = self.ret_type()?;
        let states = self.state_clauses()?;
        self.expect(Tok::Semi)?;
        Ok(ExternDecl { attrs, public, abi, name, params, ret, states, span: lo.to(self.prev_span()) })
    }

    fn struct_decl(&mut self, attrs: Vec<Attr>, public: bool, lo: Span) -> PResult<StructDecl> {
        self.expect(Tok::Struct)?;
        let name = self.ident()?;
        let generics = self.generic_params()?;
        self.expect(Tok::LBrace)?;
        let mut fields = Vec::new();
        while !self.at(&Tok::RBrace) {
            let fname = self.ident()?;
            self.expect(Tok::Colon)?;
            let ty = self.ty()?;
            fields.push(FieldDecl { name: fname, ty });
            if !self.eat(&Tok::Comma) {
                break;
            }
        }
        self.expect(Tok::RBrace)?;
        Ok(StructDecl { attrs, public, name, generics, fields, span: lo.to(self.prev_span()) })
    }

    fn not_generic(&mut self, what: &str) -> PResult<()> {
        if !self.at(&Tok::Lt) {
            return Ok(());
        }
        let msg = format!("an {} cannot be generic", what);
        self.diags.push(
            Diagnostic::error("E0101", self.span(), msg).help("functions, methods and structs can have parameters"),
        );
        Err(())
    }

    fn enum_decl(&mut self, attrs: Vec<Attr>, public: bool, lo: Span) -> PResult<EnumDecl> {
        self.expect(Tok::Enum)?;
        let name = self.ident()?;
        self.not_generic("enum")?;
        self.expect(Tok::LBrace)?;
        let mut variants = Vec::new();
        while !self.at(&Tok::RBrace) {
            variants.push(self.ident()?);
            if !self.eat(&Tok::Comma) {
                break;
            }
        }
        self.expect(Tok::RBrace)?;
        Ok(EnumDecl { attrs, public, name, variants, span: lo.to(self.prev_span()) })
    }

    fn const_decl(&mut self, attrs: Vec<Attr>, public: bool, lo: Span) -> PResult<ConstDecl> {
        self.expect(Tok::Const)?;
        let name = self.ident()?;
        self.expect(Tok::Colon)?;
        let ty = self.ty()?;
        self.expect(Tok::Eq)?;
        let value = self.expr()?;
        self.expect(Tok::Semi)?;
        Ok(ConstDecl { attrs, public, name, ty, value, span: lo.to(self.prev_span()) })
    }

    fn fsm_decl(&mut self, attrs: Vec<Attr>, public: bool, lo: Span) -> PResult<FsmDecl> {
        self.expect(Tok::Fsm)?;
        let name = self.ident()?;
        self.not_generic("fsm")?;
        if !self.at_contextual("initial") {
            self.err_expected("`initial(State)`");
            return Err(());
        }
        self.bump();
        self.expect(Tok::LParen)?;
        let initial = self.ident()?;
        self.expect(Tok::RParen)?;
        self.expect(Tok::LBrace)?;
        let mut states = Vec::new();
        while !self.at(&Tok::RBrace) && !self.at(&Tok::Eof) {
            let slo = self.span();
            let terminal = if self.at_contextual("terminal") {
                self.bump();
                true
            } else {
                false
            };
            if !self.at_contextual("state") {
                self.err_expected("`state` or `terminal state`");
                return Err(());
            }
            self.bump();
            let sname = self.ident()?;
            let mut targets = Vec::new();
            if self.eat(&Tok::Arrow) {
                targets.push(self.ident()?);
                while self.eat(&Tok::Pipe) {
                    targets.push(self.ident()?);
                }
            }
            self.expect(Tok::Semi)?;
            states.push(FsmStateDecl { name: sname, terminal, targets, span: slo.to(self.prev_span()) });
        }
        self.expect(Tok::RBrace)?;
        Ok(FsmDecl { attrs, public, name, initial, states, span: lo.to(self.prev_span()) })
    }

    // ---------------------------------------------------------------- types
    fn ty(&mut self) -> PResult<TypeExpr> {
        let saved = self.depth;
        self.enter()?;
        let r = self.ty_inner();
        self.depth = saved;
        r
    }

    fn ty_inner(&mut self) -> PResult<TypeExpr> {
        let lo = self.span();
        if self.eat(&Tok::LParen) {
            self.expect(Tok::RParen)?;
            return Ok(TypeExpr { kind: TypeExprKind::Void, span: lo.to(self.prev_span()) });
        }
        if self.eat(&Tok::Impl) {
            self.diags.push(
                Diagnostic::error("E0101", lo, "`impl` is not part of a type")
                    .help("name the type and what it implements: `fn f<T: Trait>(x: T)`"),
            );
        }
        let mut name = self.ident()?;
        let mut module = None;
        if self.eat(&Tok::ColonColon) {
            module = Some(name);
            name = self.ident()?;
        }
        let args = if self.at(&Tok::Lt) { self.generic_args()? } else { Vec::new() };
        let unit = if self.at(&Tok::LBracket) { Some(self.unit_brackets()?) } else { None };
        Ok(TypeExpr { kind: TypeExprKind::Named { module, name, args, unit }, span: lo.to(self.prev_span()) })
    }

    /// `<f32[m], 8, [m/s]>`
    fn generic_args(&mut self) -> PResult<Vec<GenericArg>> {
        self.expect(Tok::Lt)?;
        let mut args = Vec::new();
        loop {
            if let Tok::Int(v) = *self.peek() {
                let sp = self.bump().span;
                args.push(GenericArg::Int(v, sp));
            } else if self.at(&Tok::LBracket) {
                let lo = self.span();
                let mut u = self.unit_brackets()?;
                u.span = lo.to(self.prev_span());
                args.push(GenericArg::Unit(u));
            } else {
                args.push(GenericArg::Type(self.ty()?));
            }
            if !self.eat(&Tok::Comma) {
                break;
            }
        }
        self.expect(Tok::Gt)?;
        Ok(args)
    }

    /// `<T, S: Float[1], [U], const N>` after the name of an item.
    fn generic_params(&mut self) -> PResult<Vec<GenericParam>> {
        let mut out = Vec::new();
        if !self.eat(&Tok::Lt) {
            return Ok(out);
        }
        loop {
            let p = if self.eat(&Tok::LBracket) {
                let name = self.ident()?;
                self.expect(Tok::RBracket)?;
                GenericParam { name, kind: GenericParamKind::Unit }
            } else if self.eat(&Tok::Const) {
                let name = self.ident()?;
                if self.at(&Tok::Colon) {
                    let sp = self.span();
                    self.diags.push(
                        Diagnostic::error("E0101", sp, "a `const` parameter has no type")
                            .help("it is a size, and adapts to the integer type it is used with, like a literal"),
                    );
                    return Err(());
                }
                GenericParam { name, kind: GenericParamKind::Const }
            } else {
                let name = self.ident()?;
                let mut bounds = Vec::new();
                if self.eat(&Tok::Colon) {
                    bounds.push(self.bound(true)?);
                    while self.eat(&Tok::Plus) {
                        bounds.push(self.bound(true)?);
                    }
                }
                GenericParam { name, kind: GenericParamKind::Type { bounds } }
            };
            out.push(p);
            if !self.eat(&Tok::Comma) || self.at(&Tok::Gt) {
                break;
            }
        }
        self.expect(Tok::Gt)?;
        Ok(out)
    }

    /// `m::Name<..>`, and `[..]` if a unit may follow.
    fn bound(&mut self, unit: bool) -> PResult<Bound> {
        let lo = self.span();
        let mut name = self.ident()?;
        let mut module = None;
        if self.eat(&Tok::ColonColon) {
            module = Some(std::mem::replace(&mut name, self.ident()?));
        }
        let args = if self.at(&Tok::Lt) { self.generic_args()? } else { Vec::new() };
        let unit = if unit && self.at(&Tok::LBracket) { Some(self.unit_brackets()?) } else { None };
        Ok(Bound { module, name, args, unit, span: lo.to(self.prev_span()) })
    }

    fn unit_brackets(&mut self) -> PResult<UnitExpr> {
        self.expect(Tok::LBracket)?;
        let u = self.unit_expr()?;
        self.expect(Tok::RBracket)?;
        Ok(u)
    }

    fn unit_expr(&mut self) -> PResult<UnitExpr> {
        let saved = self.depth;
        let r = self.unit_expr_inner();
        self.depth = saved;
        r
    }

    fn unit_expr_inner(&mut self) -> PResult<UnitExpr> {
        let mut lhs = self.unit_pow()?;
        loop {
            if matches!(self.peek(), Tok::Star | Tok::Slash) {
                self.enter()?;
            }
            let mul = if self.at(&Tok::Star) {
                true
            } else if self.at(&Tok::Slash) {
                false
            } else {
                break;
            };
            self.bump();
            let rhs = self.unit_pow()?;
            let span = lhs.span.to(rhs.span);
            let kind = if mul {
                UnitExprKind::Mul(Box::new(lhs), Box::new(rhs))
            } else {
                UnitExprKind::Div(Box::new(lhs), Box::new(rhs))
            };
            lhs = UnitExpr { kind, span };
        }
        Ok(lhs)
    }

    fn unit_pow(&mut self) -> PResult<UnitExpr> {
        let saved = self.depth;
        self.enter()?;
        let r = self.unit_pow_inner();
        self.depth = saved;
        r
    }

    fn unit_pow_inner(&mut self) -> PResult<UnitExpr> {
        let atom = self.unit_atom()?;
        if self.eat(&Tok::Caret) {
            let neg = self.eat(&Tok::Minus);
            if let Tok::Int(v) = *self.peek() {
                let sp = self.bump().span;
                if v > 127 {
                    self.diags.push(Diagnostic::error("E2007", sp, "unit exponent is out of range (at most 127)"));
                }
                let e = v.min(127) as i32;
                let e = if neg { -e } else { e };
                let span = atom.span.to(sp);
                return Ok(UnitExpr { kind: UnitExprKind::Pow(Box::new(atom), e), span });
            }
            self.err_expected("integer exponent");
            return Err(());
        }
        Ok(atom)
    }

    fn unit_atom(&mut self) -> PResult<UnitExpr> {
        let lo = self.span();
        match self.peek().clone() {
            Tok::Int(1) => {
                self.bump();
                Ok(UnitExpr { kind: UnitExprKind::One, span: lo })
            }
            Tok::Ident(name) => {
                self.bump();
                Ok(UnitExpr { kind: UnitExprKind::Name(name), span: lo })
            }
            Tok::LParen => {
                self.bump();
                let u = self.unit_expr()?;
                self.expect(Tok::RParen)?;
                Ok(UnitExpr { kind: u.kind, span: lo.to(self.prev_span()) })
            }
            _ => {
                self.err_expected("unit (e.g. `m`, `m/s^2`, `1`)");
                Err(())
            }
        }
    }

    // ---------------------------------------------------------------- blocks & statements
    fn block(&mut self) -> PResult<Block> {
        let saved = self.depth;
        self.enter()?;
        let r = self.block_inner();
        self.depth = saved;
        r
    }

    fn block_inner(&mut self) -> PResult<Block> {
        let lo = self.expect(Tok::LBrace)?;
        let saved = self.no_struct;
        self.no_struct = false;
        let mut stmts = Vec::new();
        let mut tail = None;
        while !self.at(&Tok::RBrace) && !self.at(&Tok::Eof) {
            let start = self.pos;
            match self.stmt(&mut stmts, &mut tail) {
                Ok(true) => break,
                Ok(false) => {}
                Err(()) => {
                    // recover: skip to the end of this statement
                    if self.pos == start {
                        self.bump();
                    }
                    let mut depth = 0i32;
                    loop {
                        match self.peek() {
                            Tok::Eof => break,
                            Tok::LBrace => depth += 1,
                            Tok::RBrace => {
                                if depth == 0 {
                                    break;
                                }
                                depth -= 1;
                            }
                            Tok::Semi if depth == 0 => {
                                self.bump();
                                break;
                            }
                            _ => {}
                        }
                        self.bump();
                    }
                }
            }
        }
        self.no_struct = saved;
        self.expect(Tok::RBrace)?;
        Ok(Block { stmts, tail, span: lo.to(self.prev_span()) })
    }

    /// Parses one statement. Returns Ok(true) if a tail expression ended the block.
    fn stmt(&mut self, stmts: &mut Vec<Stmt>, tail: &mut Option<Box<Expr>>) -> PResult<bool> {
        let lo = self.span();
        match self.peek() {
            Tok::Let => {
                self.bump();
                let mutable = self.eat(&Tok::Mut);
                let name = self.ident()?;
                let ty = if self.eat(&Tok::Colon) { Some(self.ty()?) } else { None };
                self.expect(Tok::Eq)?;
                let init = self.expr()?;
                self.expect(Tok::Semi)?;
                stmts.push(Stmt::Let { mutable, name, ty, init, span: lo.to(self.prev_span()) });
                Ok(false)
            }
            Tok::While => {
                self.bump();
                let cond = self.expr_no_struct()?;
                let body = self.block()?;
                stmts.push(Stmt::While { cond, body, span: lo.to(self.prev_span()) });
                Ok(false)
            }
            Tok::For => {
                self.bump();
                let var = self.ident()?;
                self.expect(Tok::In)?;
                let start = self.expr_no_struct()?;
                self.expect(Tok::DotDot)?;
                let end = self.expr_no_struct()?;
                let body = self.block()?;
                stmts.push(Stmt::For { var, start, end, body, span: lo.to(self.prev_span()) });
                Ok(false)
            }
            Tok::Critical => {
                self.bump();
                let body = self.block()?;
                stmts.push(Stmt::Critical { body, span: lo.to(self.prev_span()) });
                Ok(false)
            }
            Tok::Loop => {
                self.bump();
                let mut max = None;
                if self.eat(&Tok::LParen) {
                    if !self.at_contextual("max") {
                        self.err_expected("`max = N`");
                        return Err(());
                    }
                    self.bump();
                    self.expect(Tok::Eq)?;
                    max = Some(self.expr()?);
                    self.expect(Tok::RParen)?;
                }
                let body = self.block()?;
                stmts.push(Stmt::Loop { max, body, span: lo.to(self.prev_span()) });
                Ok(false)
            }
            Tok::Semi => {
                self.bump();
                Ok(false)
            }
            Tok::If | Tok::Match | Tok::LBrace => {
                let e = self.expr()?;
                if self.at(&Tok::RBrace) {
                    *tail = Some(Box::new(e));
                    return Ok(true);
                }
                self.eat(&Tok::Semi);
                stmts.push(Stmt::Expr(e));
                Ok(false)
            }
            _ => {
                let e = self.assign_expr()?;
                if self.at(&Tok::RBrace) {
                    *tail = Some(Box::new(e));
                    return Ok(true);
                }
                self.expect(Tok::Semi)?;
                stmts.push(Stmt::Expr(e));
                Ok(false)
            }
        }
    }

    /// Expression possibly followed by `=`, `op=` or `-> State`.
    fn assign_expr(&mut self) -> PResult<Expr> {
        let lhs = self.expr()?;
        let op = match self.peek() {
            Tok::Eq => Some(None),
            Tok::PlusEq => Some(Some(BinOp::Add)),
            Tok::MinusEq => Some(Some(BinOp::Sub)),
            Tok::StarEq => Some(Some(BinOp::Mul)),
            Tok::SlashEq => Some(Some(BinOp::Div)),
            Tok::PercentEq => Some(Some(BinOp::Rem)),
            Tok::Arrow => {
                self.bump();
                let mut path = vec![self.ident()?];
                while self.eat(&Tok::ColonColon) {
                    path.push(self.ident()?);
                }
                let span = lhs.span.to(self.prev_span());
                return Ok(Expr { kind: ExprKind::Transition(Box::new(lhs), path), span });
            }
            _ => None,
        };
        if let Some(op) = op {
            self.bump();
            let rhs = self.expr()?;
            let span = lhs.span.to(rhs.span);
            return Ok(Expr { kind: ExprKind::Assign(op, Box::new(lhs), Box::new(rhs)), span });
        }
        Ok(lhs)
    }

    // ---------------------------------------------------------------- expressions
    fn expr(&mut self) -> PResult<Expr> {
        self.binary(0)
    }

    fn expr_no_struct(&mut self) -> PResult<Expr> {
        let saved = self.no_struct;
        self.no_struct = true;
        let r = self.expr();
        self.no_struct = saved;
        r
    }

    /// Returns (op, precedence, token count) for the binary operator at the cursor.
    fn binop(&self) -> Option<(BinOp, u8, usize)> {
        Some(match self.peek() {
            Tok::OrOr => (BinOp::Or, 1, 1),
            Tok::AndAnd => (BinOp::And, 2, 1),
            Tok::EqEq => (BinOp::Eq, 3, 1),
            Tok::Ne => (BinOp::Ne, 3, 1),
            Tok::Lt if self.peek_at(1) == &Tok::Lt && self.adjacent(0) => (BinOp::Shl, 7, 2),
            Tok::Gt if self.peek_at(1) == &Tok::Gt && self.adjacent(0) => (BinOp::Shr, 7, 2),
            Tok::Lt => (BinOp::Lt, 3, 1),
            Tok::Le => (BinOp::Le, 3, 1),
            Tok::Gt => (BinOp::Gt, 3, 1),
            Tok::Ge => (BinOp::Ge, 3, 1),
            Tok::Pipe => (BinOp::BitOr, 4, 1),
            Tok::Caret => (BinOp::BitXor, 5, 1),
            Tok::Amp => (BinOp::BitAnd, 6, 1),
            Tok::Plus => (BinOp::Add, 8, 1),
            Tok::Minus => (BinOp::Sub, 8, 1),
            Tok::Star => (BinOp::Mul, 9, 1),
            Tok::Slash => (BinOp::Div, 9, 1),
            Tok::Percent => (BinOp::Rem, 9, 1),
            _ => return None,
        })
    }

    /// Whether the `<` here can only start generic arguments, as in `S<f32> {`
    /// or `f<f32>(`: comparisons cannot be chained.
    fn at_generic_args(&self) -> bool {
        let (mut open, mut list) = (0, false);
        for i in 0..64 {
            match self.peek_at(i) {
                Tok::Lt => open += 1,
                Tok::Gt => open -= 1,
                Tok::Comma => list = true,
                Tok::Ident(_) | Tok::Int(_) | Tok::LBracket | Tok::RBracket => {}
                Tok::Slash | Tok::Star | Tok::Caret | Tok::Minus => {}
                _ => return false,
            }
            if open == 0 {
                // `f(a < b, c > (d))` compares twice
                return match self.peek_at(i + 1) {
                    Tok::ColonColon | Tok::LBrace => true,
                    Tok::LParen => !list,
                    _ => false,
                };
            }
        }
        false
    }

    fn binary(&mut self, min_prec: u8) -> PResult<Expr> {
        let saved = self.depth;
        let r = self.binary_inner(min_prec);
        self.depth = saved;
        r
    }

    fn binary_inner(&mut self, min_prec: u8) -> PResult<Expr> {
        let mut lhs = self.cast()?;
        while let Some((op, prec, ntok)) = self.binop() {
            if prec < min_prec {
                break;
            }
            if op == BinOp::Lt && matches!(lhs.kind, ExprKind::Path(_)) && self.at_generic_args() {
                let d =
                    Diagnostic::error("E0101", self.span(), "generic arguments in an expression are written `::<..>`")
                        .help("without the `::`, `<` is a comparison");
                self.diags.push(d);
                return Err(());
            }
            self.enter()?;
            for _ in 0..ntok {
                self.bump();
            }
            let rhs = self.binary(prec + 1)?;
            let span = lhs.span.to(rhs.span);
            lhs = Expr { kind: ExprKind::Binary(op, Box::new(lhs), Box::new(rhs)), span };
        }
        Ok(lhs)
    }

    fn cast(&mut self) -> PResult<Expr> {
        let saved = self.depth;
        let r = self.cast_inner();
        self.depth = saved;
        r
    }

    fn cast_inner(&mut self) -> PResult<Expr> {
        let mut e = self.unary()?;
        while self.eat(&Tok::As) {
            self.enter()?;
            let ty = self.ty()?;
            let span = e.span.to(ty.span);
            e = Expr { kind: ExprKind::Cast(Box::new(e), ty), span };
        }
        Ok(e)
    }

    fn unary(&mut self) -> PResult<Expr> {
        let saved = self.depth;
        self.enter()?;
        let r = self.unary_inner();
        self.depth = saved;
        r
    }

    fn unary_inner(&mut self) -> PResult<Expr> {
        let lo = self.span();
        let op = match self.peek() {
            Tok::Minus => Some(UnOp::Neg),
            Tok::Bang => Some(UnOp::Not),
            _ => None,
        };
        if let Some(op) = op {
            self.bump();
            let e = self.unary()?;
            let span = lo.to(e.span);
            return Ok(Expr { kind: ExprKind::Unary(op, Box::new(e)), span });
        }
        self.postfix()
    }

    fn call_args(&mut self) -> PResult<Vec<CallArg>> {
        self.expect(Tok::LParen)?;
        let saved = self.no_struct;
        self.no_struct = false;
        let mut args = Vec::new();
        while !self.at(&Tok::RParen) {
            let lo = self.span();
            let mutable = self.eat(&Tok::Mut);
            let expr = self.expr()?;
            args.push(CallArg { mutable, span: lo.to(expr.span), expr });
            if !self.eat(&Tok::Comma) {
                break;
            }
        }
        self.no_struct = saved;
        self.expect(Tok::RParen)?;
        Ok(args)
    }

    fn postfix(&mut self) -> PResult<Expr> {
        let saved = self.depth;
        let r = self.postfix_inner();
        self.depth = saved;
        r
    }

    fn postfix_inner(&mut self) -> PResult<Expr> {
        let mut e = self.primary()?;
        loop {
            if matches!(self.peek(), Tok::LParen | Tok::Dot | Tok::LBracket | Tok::Question) {
                self.enter()?;
            }
            match self.peek() {
                Tok::LParen => {
                    let args = self.call_args()?;
                    let span = e.span.to(self.prev_span());
                    e = Expr { kind: ExprKind::Call(Box::new(e), args), span };
                }
                Tok::Dot => {
                    self.bump();
                    let name = self.ident()?;
                    let mut targs = None;
                    if self.at(&Tok::ColonColon) && self.peek_at(1) == &Tok::Lt {
                        self.bump();
                        let alo = self.span();
                        let args = self.generic_args()?;
                        targs = Some(PathArgs { seg: 0, args, span: alo.to(self.prev_span()) });
                        if !self.at(&Tok::LParen) {
                            self.err_expected("the arguments of the method call");
                            return Err(());
                        }
                    }
                    if self.at(&Tok::LBracket) && name.name == "to" {
                        let unit = self.unit_brackets()?;
                        let args = self.call_args()?;
                        let span = e.span.to(self.prev_span());
                        e = Expr {
                            kind: ExprKind::Method { recv: Box::new(e), name, targs, unit: Some(unit), args },
                            span,
                        };
                    } else if self.at(&Tok::LParen) {
                        let args = self.call_args()?;
                        let span = e.span.to(self.prev_span());
                        e = Expr { kind: ExprKind::Method { recv: Box::new(e), name, targs, unit: None, args }, span };
                    } else {
                        let span = e.span.to(name.span);
                        e = Expr { kind: ExprKind::Field(Box::new(e), name), span };
                    }
                }
                Tok::LBracket => {
                    self.bump();
                    let saved = self.no_struct;
                    self.no_struct = false;
                    let idx = self.expr();
                    self.no_struct = saved;
                    let idx = idx?;
                    self.expect(Tok::RBracket)?;
                    let span = e.span.to(self.prev_span());
                    e = Expr { kind: ExprKind::Index(Box::new(e), Box::new(idx)), span };
                }
                Tok::Question => {
                    let sp = self.bump().span;
                    let span = e.span.to(sp);
                    e = Expr { kind: ExprKind::Try(Box::new(e)), span };
                }
                _ => break,
            }
        }
        Ok(e)
    }

    fn can_start_expr(&self) -> bool {
        !matches!(self.peek(), Tok::Semi | Tok::RBrace | Tok::RParen | Tok::Comma | Tok::RBracket | Tok::Eof)
    }

    fn primary(&mut self) -> PResult<Expr> {
        let lo = self.span();
        match self.peek().clone() {
            Tok::Int(v) => {
                self.bump();
                let unit = if self.at(&Tok::LBracket) { Some(self.unit_brackets()?) } else { None };
                Ok(Expr { kind: ExprKind::Int(v, unit), span: lo.to(self.prev_span()) })
            }
            Tok::Float(v) => {
                self.bump();
                let unit = if self.at(&Tok::LBracket) { Some(self.unit_brackets()?) } else { None };
                Ok(Expr { kind: ExprKind::Float(v, unit), span: lo.to(self.prev_span()) })
            }
            Tok::True | Tok::False => {
                let b = self.bump().tok == Tok::True;
                Ok(Expr { kind: ExprKind::Bool(b), span: lo })
            }
            Tok::Str(s) => {
                self.bump();
                Ok(Expr { kind: ExprKind::Str(s), span: lo })
            }
            Tok::Ident(_) => {
                let mut path = vec![self.ident()?];
                let mut targs: Vec<PathArgs> = Vec::new();
                while self.at(&Tok::ColonColon) {
                    self.bump();
                    let seg = path.len() - 1;
                    if self.at(&Tok::Lt) && targs.last().is_none_or(|t| t.seg != seg) {
                        let alo = self.span();
                        let args = self.generic_args()?;
                        targs.push(PathArgs { seg, args, span: alo.to(self.prev_span()) });
                    } else {
                        path.push(self.ident()?);
                    }
                }
                let is_struct_lit = path.len() <= 2
                    && !self.no_struct
                    && self.at(&Tok::LBrace)
                    && (self.peek_at(1) == &Tok::RBrace
                        || (matches!(self.peek_at(1), Tok::Ident(_)) && self.peek_at(2) == &Tok::Colon));
                if is_struct_lit {
                    let name = path;
                    self.bump();
                    let mut fields = Vec::new();
                    while !self.at(&Tok::RBrace) {
                        let f = self.ident()?;
                        self.expect(Tok::Colon)?;
                        let v = self.expr()?;
                        fields.push((f, v));
                        if !self.eat(&Tok::Comma) {
                            break;
                        }
                    }
                    self.expect(Tok::RBrace)?;
                    return Ok(Expr { kind: ExprKind::StructLit(name, targs, fields), span: lo.to(self.prev_span()) });
                }
                let kind = if targs.is_empty() { ExprKind::Path(path) } else { ExprKind::GenericPath(path, targs) };
                Ok(Expr { kind, span: lo.to(self.prev_span()) })
            }
            Tok::LParen if self.peek_at(1) == &Tok::RParen => {
                self.bump();
                self.bump();
                Ok(Expr { kind: ExprKind::Unit, span: lo.to(self.prev_span()) })
            }
            Tok::LParen => {
                self.bump();
                let saved = self.no_struct;
                self.no_struct = false;
                let e = self.expr();
                self.no_struct = saved;
                let mut e = e?;
                self.expect(Tok::RParen)?;
                e.span = lo.to(self.prev_span());
                Ok(e)
            }
            Tok::LBracket => {
                self.bump();
                let saved = self.no_struct;
                self.no_struct = false;
                let r = self.array_lit(lo);
                self.no_struct = saved;
                r
            }
            Tok::If => self.if_expr(),
            Tok::Match => {
                self.bump();
                let scrut = self.expr_no_struct()?;
                self.expect(Tok::LBrace)?;
                let saved = self.no_struct;
                self.no_struct = false;
                let mut arms = Vec::new();
                while !self.at(&Tok::RBrace) && !self.at(&Tok::Eof) {
                    let alo = self.span();
                    let pat = self.pattern()?;
                    self.expect(Tok::FatArrow)?;
                    let body = if self.at(&Tok::LBrace) {
                        let b = self.block()?;
                        let sp = b.span;
                        self.eat(&Tok::Comma);
                        Expr { kind: ExprKind::Block(b), span: sp }
                    } else {
                        let b = self.assign_expr()?;
                        if !self.eat(&Tok::Comma) && !self.at(&Tok::RBrace) {
                            self.err_expected("`,` or `}` after match arm");
                            self.no_struct = saved;
                            return Err(());
                        }
                        b
                    };
                    arms.push(Arm { pat, span: alo.to(body.span), body });
                }
                self.no_struct = saved;
                self.expect(Tok::RBrace)?;
                Ok(Expr { kind: ExprKind::Match(Box::new(scrut), arms), span: lo.to(self.prev_span()) })
            }
            Tok::LBrace => {
                let b = self.block()?;
                Ok(Expr { span: b.span, kind: ExprKind::Block(b) })
            }
            Tok::Return => {
                self.bump();
                let v = if self.can_start_expr() { Some(Box::new(self.expr()?)) } else { None };
                Ok(Expr { kind: ExprKind::Return(v), span: lo.to(self.prev_span()) })
            }
            Tok::Break => {
                self.bump();
                Ok(Expr { kind: ExprKind::Break, span: lo })
            }
            Tok::Continue => {
                self.bump();
                Ok(Expr { kind: ExprKind::Continue, span: lo })
            }
            Tok::While | Tok::For | Tok::Loop => {
                self.diags.push(
                    Diagnostic::error("E0101", lo, "loops are statements and cannot be used as expressions")
                        .label("loop in expression position"),
                );
                Err(())
            }
            _ => {
                self.err_expected("expression");
                Err(())
            }
        }
    }

    fn array_lit(&mut self, lo: Span) -> PResult<Expr> {
        if self.eat(&Tok::RBracket) {
            return Ok(Expr { kind: ExprKind::ArrayLit(Vec::new()), span: lo.to(self.prev_span()) });
        }
        let first = self.expr()?;
        if self.eat(&Tok::Semi) {
            let count = self.expr()?;
            self.expect(Tok::RBracket)?;
            return Ok(Expr {
                kind: ExprKind::ArrayRepeat(Box::new(first), Box::new(count)),
                span: lo.to(self.prev_span()),
            });
        }
        let mut elems = vec![first];
        while self.eat(&Tok::Comma) {
            if self.at(&Tok::RBracket) {
                break;
            }
            elems.push(self.expr()?);
        }
        self.expect(Tok::RBracket)?;
        Ok(Expr { kind: ExprKind::ArrayLit(elems), span: lo.to(self.prev_span()) })
    }

    fn if_expr(&mut self) -> PResult<Expr> {
        let saved = self.depth;
        let r = self.enter().and_then(|_| self.if_expr_inner());
        self.depth = saved;
        r
    }

    fn if_expr_inner(&mut self) -> PResult<Expr> {
        let lo = self.expect(Tok::If)?;
        let cond = self.expr_no_struct()?;
        let then = self.block()?;
        let els = if self.eat(&Tok::Else) {
            if self.at(&Tok::If) {
                Some(Box::new(self.if_expr()?))
            } else {
                let b = self.block()?;
                Some(Box::new(Expr { span: b.span, kind: ExprKind::Block(b) }))
            }
        } else {
            None
        };
        Ok(Expr { kind: ExprKind::If(Box::new(cond), then, els), span: lo.to(self.prev_span()) })
    }

    fn pattern(&mut self) -> PResult<Pattern> {
        let saved = self.depth;
        self.enter()?;
        let r = self.pattern_inner();
        self.depth = saved;
        r
    }

    fn pattern_inner(&mut self) -> PResult<Pattern> {
        let lo = self.span();
        match self.peek().clone() {
            Tok::Ident(n) if n == "_" => {
                self.bump();
                Ok(Pattern { kind: PatKind::Wild, span: lo })
            }
            Tok::Ident(_) => {
                let first = self.ident()?;
                if self.at(&Tok::ColonColon) {
                    let mut path = vec![first];
                    while self.eat(&Tok::ColonColon) {
                        path.push(self.ident()?);
                    }
                    return Ok(Pattern { kind: PatKind::Path(path), span: lo.to(self.prev_span()) });
                }
                if self.eat(&Tok::LParen) {
                    let sub = self.pattern()?;
                    self.expect(Tok::RParen)?;
                    return Ok(Pattern { kind: PatKind::Ctor(first, Box::new(sub)), span: lo.to(self.prev_span()) });
                }
                Ok(Pattern { kind: PatKind::Ident(first), span: lo })
            }
            Tok::Int(v) => {
                self.bump();
                Ok(Pattern { kind: PatKind::Int(v as i128), span: lo })
            }
            Tok::Minus => {
                self.bump();
                if let Tok::Int(v) = *self.peek() {
                    self.bump();
                    return Ok(Pattern { kind: PatKind::Int(-(v as i128)), span: lo.to(self.prev_span()) });
                }
                self.err_expected("integer literal");
                Err(())
            }
            Tok::True | Tok::False => {
                let b = self.bump().tok == Tok::True;
                Ok(Pattern { kind: PatKind::Bool(b), span: lo })
            }
            _ => {
                self.err_expected("pattern");
                Err(())
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lexer::lex;

    fn parse_ok(src: &str) -> Program {
        let mut d = Diags::new();
        let toks = lex(src, &mut d);
        let p = parse(toks, &mut d);
        assert!(!d.has_errors(), "unexpected errors: {:#?}", d.items);
        p
    }

    #[test]
    fn canonical_items() {
        let p = parse_ok(
            r#"
            const G: f32[m/s^2] = 9.81[m/s^2];
            struct Pid { kp: f32[1/s^2], integral: f32[m*s], }
            fsm Mode initial(Idle) { state Idle -> Armed; state Armed -> Idle | Done; terminal state Done; }
            @realtime @stack_max(256)
            fn f(mut pid: Pid, a: f32[m]) -> f32[m/s^2] {
                let e: f32[m] = a - a;
                pid.integral = clamp(pid.integral + e * 1.0[s], -10.0[m*s], 10.0[m*s]);
                return G;
            }
            "#,
        );
        assert_eq!(p.items.len(), 4);
    }

    #[test]
    fn generics_and_shift() {
        parse_ok("fn f() { let a: Array<Option<f32[m]>, 4> = [None; 4]; let b = 1 << 3 >> 1; let c = a[2]; }");
    }

    #[test]
    fn match_and_transition() {
        parse_ok("fn f(mut m: Mode) { match m { Idle => m -> Armed, Mode::Armed => { m -> Idle; } _ => {} } }");
    }

    #[test]
    fn struct_literal_not_in_condition() {
        parse_ok("fn f(x: i32) { if x == y { } let p = P { a: 1 }; }");
    }

    #[test]
    fn imports_pub_and_qualified_names() {
        let p = parse_ok(
            "import a::b::c as d; import e;
             pub struct S { v: d::T }
             @realtime pub fn f(x: e::Vec<i32>) -> d::T { let s = d::S { v: 1 }; return d::M::new(); }",
        );
        assert!(matches!(&p.items[0], Item::Import(i) if i.path.len() == 3 && i.local_name().name == "d"));
        assert!(matches!(&p.items[1], Item::Import(i) if i.local_name().name == "e"));
        assert!(matches!(&p.items[2], Item::Struct(s) if s.public));
        assert!(matches!(&p.items[3], Item::Fn(f) if f.public && f.attrs.len() == 1));
    }

    #[test]
    fn impl_blocks_and_receivers() {
        let p = parse_ok(
            "impl P { pub fn new() -> P { return P { a: 1 }; } @realtime fn get(self) -> i32 { return self.a; }
                      fn set(mut self, v: i32) { self.a = v; } }",
        );
        let Item::Impl(imp) = &p.items[0] else { panic!("expected impl") };
        assert_eq!(imp.target.name, "P");
        assert_eq!(imp.fns.len(), 3);
        assert!(imp.fns[0].public && !imp.fns[0].has_self);
        assert!(imp.fns[1].has_self && !imp.fns[1].params[0].mutable && imp.fns[1].attrs.len() == 1);
        assert!(imp.fns[2].has_self && imp.fns[2].params[0].mutable && imp.fns[2].params.len() == 2);
    }

    #[test]
    fn statics_isr_and_critical() {
        let p = parse_ok(
            "pub static mut N: i32 = 0;
             @isr(priority = 3) fn h() { critical { N = N + 1; } }",
        );
        assert!(matches!(&p.items[0], Item::Static(st) if st.public && st.name.name == "N"));
        let Item::Fn(f) = &p.items[1] else { panic!("expected fn") };
        assert_eq!(f.attrs[0].name.name, "isr");
        assert!(matches!(f.body.as_ref().unwrap().stmts[0], Stmt::Critical { .. }));
        let mut d = Diags::new();
        let toks = lex("static X: i32 = 0;", &mut d);
        parse(toks, &mut d);
        assert!(d.items.iter().any(|x| x.code == "E0101"), "`static` without `mut` must be rejected");
    }

    #[test]
    fn syntax_error_reported() {
        let mut d = Diags::new();
        let toks = lex("fn f( { }", &mut d);
        parse(toks, &mut d);
        assert!(d.items.iter().any(|x| x.code == "E0101"));
    }
}
