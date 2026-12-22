//! Names of generic parameters.
//!
//! The body of a generic item is checked once with its parameters standing for
//! themselves. A parameter is then a number, which types, units and array
//! lengths can carry around; its name is only needed for messages.

use crate::units::Unit;
use std::cell::RefCell;

struct Symbol {
    name: &'static str,
    /// For a type parameter, the unit in which `T[..]` is written.
    own: Option<Unit>,
}

thread_local! {
    static SYMBOLS: RefCell<Vec<Symbol>> = const { RefCell::new(Vec::new()) };
}

/// Array lengths from here on stand for `const` parameters: a real length is
/// at most 2^31.
const LEN_BASE: u64 = 1 << 62;

/// Register the parameter `[U]` or `const N`.
pub fn declare(name: &str) -> u32 {
    push(name, None)
}

/// Register the type parameter `T`, of this unit or of any.
pub fn declare_type(name: &str, unit: Option<Unit>) -> u32 {
    let id = push(name, unit);
    if unit.is_none() {
        SYMBOLS.with(|s| s.borrow_mut()[id as usize - 1].own = Some(Unit::param(id)));
    }
    id
}

fn push(name: &str, own: Option<Unit>) -> u32 {
    SYMBOLS.with(|s| {
        let mut s = s.borrow_mut();
        // identifiers are few and short, and a type name must outlive the
        // copyable types that mention it
        let name: &'static str = match s.iter().find(|x| x.name == name) {
            Some(x) => x.name,
            None => Box::leak(name.to_string().into_boxed_str()),
        };
        s.push(Symbol { name, own });
        s.len() as u32
    })
}

fn get<R>(id: u32, f: impl Fn(&Symbol) -> R) -> R {
    SYMBOLS.with(|s| f(&s.borrow()[id as usize - 1]))
}

pub fn name(id: u32) -> &'static str {
    get(id, |s| s.name)
}

/// The unit of `T` itself, for a type parameter `T`.
pub fn own_unit(id: u32) -> Unit {
    get(id, |s| s.own).unwrap_or_default()
}

/// The unit of parameter `id`: `U` for `[U]`, `unit(T)` for `T`.
pub fn unit_name(id: u32) -> String {
    get(id, |s| if s.own.is_some() { format!("unit({})", s.name) } else { s.name.to_string() })
}

/// The array length that stands for the `const` parameter `id`.
pub fn length(id: u32) -> u64 {
    LEN_BASE + id as u64
}

/// The parameter a length stands for, if it is not a number.
pub fn length_param(n: u64) -> Option<u32> {
    (n >= LEN_BASE).then(|| (n - LEN_BASE) as u32)
}

/// A length as text: `16` or `N`.
pub fn show_length(n: u64) -> String {
    match length_param(n) {
        Some(id) => name(id).to_string(),
        None => n.to_string(),
    }
}
