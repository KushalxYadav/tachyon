//! Compiler pipeline orchestration.

use crate::diag::{Diags, SourceFile};
use crate::hir::{self, Target};
use crate::{check, lexer, parser};

#[derive(Clone, Debug)]
pub struct Options {
    pub target: Target,
}

impl Default for Options {
    fn default() -> Self {
        Options { target: Target::CORTEX_M }
    }
}

/// Result of running the front end and all static verifiers.
pub struct Analysis {
    pub file: SourceFile,
    pub diags: Diags,
    pub program: Option<hir::Program>,
}

impl Analysis {
    pub fn ok(&self) -> bool {
        !self.diags.has_errors() && self.program.is_some()
    }
}

/// Lex, parse, type-check and verify `text`.
pub fn analyze(name: &str, text: &str, opts: &Options) -> Analysis {
    let file = SourceFile::new(name, text);
    let mut diags = Diags::new();
    let toks = lexer::lex(&file.text, &mut diags);
    let ast = parser::parse(toks, &mut diags);
    if diags.has_errors() {
        diags.sort();
        return Analysis { file, diags, program: None };
    }
    let program = check::check(&ast, &mut diags);
    let _ = opts;
    diags.sort();
    let program = if diags.has_errors() { None } else { Some(program) };
    Analysis { file, diags, program }
}
