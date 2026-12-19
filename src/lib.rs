//! Tachyon: a compiled, statically verified systems language for robotics,
//! autonomous drones and hard real-time embedded systems.
//!
//! Pipeline: lex → parse (AST) → check (typed HIR, units, memory safety)
//! → real-time verifier → FSM verifier → C11 code generation.

#![allow(clippy::collapsible_match, clippy::large_enum_variant)]

pub mod diag;
pub mod errors;
pub mod ast;
pub mod lexer;
pub mod parser;
pub mod units;
pub mod check;
pub mod hir;
pub mod driver;
pub mod fsm;
pub mod realtime;
pub mod codegen;
