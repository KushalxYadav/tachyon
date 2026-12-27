//! Tachyon: a compiled, statically verified systems language for robotics,
//! autonomous drones and hard real-time embedded systems.
//!
//! Pipeline: lex → parse (AST) → check (typed HIR, units, memory safety)
//! → bounds proofs → real-time and recursion checks → FSM verifier → C11 code
//! generation.

#![allow(clippy::collapsible_match, clippy::large_enum_variant)]

pub mod ast;
pub mod board;
pub mod bounds;
pub mod check;
pub mod codegen;
pub mod concurrency;
pub mod diag;
pub mod driver;
pub mod errors;
pub mod exclusive;
pub mod fsm;
pub mod hir;
pub mod index;
pub mod lexer;
pub mod lsp;
pub mod order;
pub mod package;
pub mod parser;
pub mod realtime;
pub mod recursion;
pub mod symbols;
pub mod testing;
pub mod units;
pub mod wcet;
