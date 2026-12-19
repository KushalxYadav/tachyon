//! Tachyon: a compiled, statically verified systems language for robotics,
//! autonomous drones and hard real-time embedded systems.
//!
//! Pipeline: lex → parse (AST) → check (typed HIR, units, memory safety)
//! → real-time verifier → FSM verifier → C11 code generation.

pub mod diag;
pub mod errors;
pub mod ast;
pub mod lexer;
pub mod parser;
