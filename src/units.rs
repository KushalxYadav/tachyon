//! Compile-time SI dimensional analysis.
//!
//! A unit is an integer exponent vector over the base dimensions
//! `[M, L, T, I, Theta, Angle]` plus an exact scale factor
//! `num/den * pi^pi_exp`. In the body of a generic function, a unit parameter
//! `[U]` is one more base dimension, so what holds for `U` holds for any unit.

use crate::symbols;
use std::fmt;

/// How many different unit parameters one unit can mention.
const NSYMS: usize = 6;

pub const NDIMS: usize = 6;
pub const BASE_SYMBOLS: [&str; NDIMS] = ["kg", "m", "s", "A", "K", "rad"];

fn gcd(a: i128, b: i128) -> i128 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a.max(1)
}

/// Exact scale factor `num/den * pi^pi`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Scale {
    pub num: i128,
    pub den: i128,
    pub pi: i8,
}

impl Scale {
    pub const ONE: Scale = Scale { num: 1, den: 1, pi: 0 };

    pub fn new(num: i128, den: i128, pi: i8) -> Scale {
        let g = gcd(num, den);
        let (mut num, mut den) = (num / g, den / g);
        if den < 0 {
            num = -num;
            den = -den;
        }
        Scale { num, den, pi }
    }

    /// Exact product; `None` if it leaves the representable range.
    pub fn try_mul(self, o: Scale) -> Option<Scale> {
        // reduce crosswise first to keep magnitudes small
        let g1 = gcd(self.num, o.den);
        let g2 = gcd(o.num, self.den);
        let num = (self.num / g1).checked_mul(o.num / g2)?;
        let den = (self.den / g2).checked_mul(o.den / g1)?;
        let pi = self.pi.checked_add(o.pi).filter(|p| *p != i8::MIN)?;
        Some(Scale::new(num, den, pi))
    }

    pub fn inv(self) -> Scale {
        Scale::new(self.den, self.num, -self.pi)
    }

    pub fn try_div(self, o: Scale) -> Option<Scale> {
        self.try_mul(o.inv())
    }

    pub fn try_pow(self, e: i32) -> Option<Scale> {
        let base = if e < 0 { self.inv() } else { self };
        (0..e.unsigned_abs()).try_fold(Scale::ONE, |r, _| r.try_mul(base))
    }

    pub fn sqrt(self) -> Option<Scale> {
        if self.pi % 2 != 0 || self.num < 0 {
            return None;
        }
        let isqrt = |v: i128| -> Option<i128> {
            let r = v.isqrt();
            (r * r == v).then_some(r)
        };
        Some(Scale::new(isqrt(self.num)?, isqrt(self.den)?, self.pi / 2))
    }

    pub fn is_one(self) -> bool {
        self == Scale::ONE
    }

    pub fn to_f64(self) -> f64 {
        (self.num as f64 / self.den as f64) * std::f64::consts::PI.powi(self.pi as i32)
    }

    /// Exact integer value, if this scale is an integer (no pi factor).
    pub fn as_integer(self) -> Option<i128> {
        if self.pi == 0 && self.den == 1 {
            Some(self.num)
        } else {
            None
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Unit {
    pub dims: [i8; NDIMS],
    pub scale: Scale,
    /// Exponents of generic parameters, by ascending id; id 0 is no parameter.
    syms: [(u32, i8); NSYMS],
}

impl Default for Unit {
    fn default() -> Self {
        Unit::DIMENSIONLESS
    }
}

const fn d(m: i8, l: i8, t: i8, i: i8, th: i8, a: i8) -> [i8; NDIMS] {
    [m, l, t, i, th, a]
}

/// (symbol, dims, num, den, pi, preferred-for-display)
#[allow(clippy::type_complexity)]
const NAMED: &[(&str, [i8; NDIMS], i128, i128, i8, bool)] = &[
    ("kg", d(1, 0, 0, 0, 0, 0), 1, 1, 0, true),
    ("g", d(1, 0, 0, 0, 0, 0), 1, 1000, 0, true),
    ("m", d(0, 1, 0, 0, 0, 0), 1, 1, 0, true),
    ("km", d(0, 1, 0, 0, 0, 0), 1000, 1, 0, true),
    ("cm", d(0, 1, 0, 0, 0, 0), 1, 100, 0, true),
    ("mm", d(0, 1, 0, 0, 0, 0), 1, 1000, 0, true),
    ("um", d(0, 1, 0, 0, 0, 0), 1, 1_000_000, 0, true),
    ("s", d(0, 0, 1, 0, 0, 0), 1, 1, 0, true),
    ("ms", d(0, 0, 1, 0, 0, 0), 1, 1000, 0, true),
    ("us", d(0, 0, 1, 0, 0, 0), 1, 1_000_000, 0, true),
    ("min", d(0, 0, 1, 0, 0, 0), 60, 1, 0, true),
    ("h", d(0, 0, 1, 0, 0, 0), 3600, 1, 0, true),
    ("A", d(0, 0, 0, 1, 0, 0), 1, 1, 0, true),
    ("mA", d(0, 0, 0, 1, 0, 0), 1, 1000, 0, true),
    ("K", d(0, 0, 0, 0, 1, 0), 1, 1, 0, true),
    ("rad", d(0, 0, 0, 0, 0, 1), 1, 1, 0, true),
    ("deg", d(0, 0, 0, 0, 0, 1), 1, 180, 1, true),
    ("rpm", d(0, 0, -1, 0, 0, 1), 1, 30, 1, true),
    ("Hz", d(0, 0, -1, 0, 0, 0), 1, 1, 0, false),
    ("kHz", d(0, 0, -1, 0, 0, 0), 1000, 1, 0, true),
    ("N", d(1, 1, -2, 0, 0, 0), 1, 1, 0, true),
    ("J", d(1, 2, -2, 0, 0, 0), 1, 1, 0, true),
    ("W", d(1, 2, -3, 0, 0, 0), 1, 1, 0, true),
    ("V", d(1, 2, -3, -1, 0, 0), 1, 1, 0, true),
    ("mV", d(1, 2, -3, -1, 0, 0), 1, 1000, 0, true),
    ("Pa", d(1, -1, -2, 0, 0, 0), 1, 1, 0, true),
    ("hPa", d(1, -1, -2, 0, 0, 0), 100, 1, 0, true),
    ("kPa", d(1, -1, -2, 0, 0, 0), 1000, 1, 0, true),
];

impl Unit {
    pub const DIMENSIONLESS: Unit = Unit { dims: [0; NDIMS], scale: Scale::ONE, syms: [(0, 0); NSYMS] };

    /// The unit a generic parameter stands for.
    pub fn param(id: u32) -> Unit {
        let mut u = Unit::DIMENSIONLESS;
        u.syms[0] = (id, 1);
        u
    }

    /// The generic parameters in this unit, with their exponents.
    pub fn params(&self) -> impl Iterator<Item = (u32, i8)> + '_ {
        self.syms.iter().copied().take_while(|s| s.0 != 0)
    }

    pub fn has_params(&self) -> bool {
        self.syms[0].0 != 0
    }

    /// This unit with every generic parameter left out.
    pub fn without_params(&self) -> Unit {
        Unit { syms: [(0, 0); NSYMS], ..*self }
    }

    pub fn named(sym: &str) -> Option<Unit> {
        NAMED.iter().find(|(s, ..)| *s == sym).map(|&(_, dims, n, dn, pi, _)| Unit {
            dims,
            scale: Scale::new(n, dn, pi),
            ..Unit::DIMENSIONLESS
        })
    }

    pub fn known_symbols() -> impl Iterator<Item = &'static str> {
        NAMED.iter().map(|(s, ..)| *s)
    }

    pub fn is_dimensionless(&self) -> bool {
        self.dims == [0; NDIMS] && self.scale.is_one() && !self.has_params()
    }

    pub fn same_dims(&self, o: &Unit) -> bool {
        self.dims == o.dims && self.syms == o.syms
    }

    fn map_dims(f: impl Fn(usize) -> Option<i8>) -> Option<[i8; NDIMS]> {
        let mut dims = [0; NDIMS];
        for (i, d) in dims.iter_mut().enumerate() {
            // keep exponents negatable: -127..=127
            *d = f(i).filter(|e| *e != i8::MIN)?;
        }
        Some(dims)
    }

    /// Combines the exponents of generic parameters; `None` if one is out of
    /// range or there are too many parameters.
    fn map_syms(&self, o: &Unit, f: impl Fn(i8, i8) -> Option<i8>) -> Option<[(u32, i8); NSYMS]> {
        let mut out = [(0, 0); NSYMS];
        if !self.has_params() && !o.has_params() {
            return Some(out);
        }
        let of = |u: &Unit, id: u32| u.params().find(|s| s.0 == id).map_or(0, |s| s.1);
        let mut ids: Vec<u32> = self.params().chain(o.params()).map(|s| s.0).collect();
        ids.sort_unstable();
        ids.dedup();
        let mut n = 0;
        for id in ids {
            let e = f(of(self, id), of(o, id)).filter(|e| *e != i8::MIN)?;
            if e != 0 {
                *out.get_mut(n)? = (id, e);
                n += 1;
            }
        }
        Some(out)
    }

    /// Product of units; `None` if an exponent or the scale is out of range.
    pub fn try_mul(&self, o: &Unit) -> Option<Unit> {
        let dims = Unit::map_dims(|i| self.dims[i].checked_add(o.dims[i]))?;
        let syms = self.map_syms(o, |a, b| a.checked_add(b))?;
        Some(Unit { dims, scale: self.scale.try_mul(o.scale)?, syms })
    }

    pub fn try_div(&self, o: &Unit) -> Option<Unit> {
        let dims = Unit::map_dims(|i| self.dims[i].checked_sub(o.dims[i]))?;
        let syms = self.map_syms(o, |a, b| a.checked_sub(b))?;
        Some(Unit { dims, scale: self.scale.try_div(o.scale)?, syms })
    }

    pub fn try_pow(&self, e: i32) -> Option<Unit> {
        let dims = Unit::map_dims(|i| i8::try_from((self.dims[i] as i32).checked_mul(e)?).ok())?;
        let syms = self.map_syms(self, |a, _| i8::try_from((a as i32).checked_mul(e)?).ok())?;
        Some(Unit { dims, scale: self.scale.try_pow(e)?, syms })
    }

    pub fn sqrt(&self) -> Option<Unit> {
        let mut dims = [0; NDIMS];
        for (i, d) in dims.iter_mut().enumerate() {
            if self.dims[i] % 2 != 0 {
                return None;
            }
            *d = self.dims[i] / 2;
        }
        let syms = self.map_syms(self, |a, _| (a % 2 == 0).then_some(a / 2))?;
        Some(Unit { dims, scale: self.scale.sqrt()?, syms })
    }

    /// Exact factor `k` such that `value_in_self * k == value_in_target`.
    pub fn factor_to(&self, target: &Unit) -> Option<Scale> {
        if !self.same_dims(target) {
            return None;
        }
        self.scale.try_div(target.scale)
    }

    pub fn is_angle_rad(&self) -> bool {
        *self == Unit::named("rad").unwrap()
    }

    pub fn is_frequency(&self) -> bool {
        self.dims == d(0, 0, -1, 0, 0, 0) && !self.has_params()
    }

    /// Human-readable base-dimension formula, e.g. `M·L·T^-2`.
    pub fn dimension_formula(&self) -> String {
        const DN: [&str; NDIMS] = ["M", "L", "T", "I", "Θ", "Angle"];
        let syms = self.params().map(|(id, e)| (symbols::unit_name(id), e));
        let parts: Vec<String> = syms
            .chain((0..NDIMS).filter(|&i| self.dims[i] != 0).map(|i| (DN[i].to_string(), self.dims[i])))
            .map(|(n, e)| if e == 1 { n } else { format!("{}^{}", n, e) })
            .collect();
        if parts.is_empty() {
            "dimensionless".into()
        } else {
            parts.join("·")
        }
    }
}

fn fmt_terms(num: &[(String, i8)], den: &[(String, i8)]) -> String {
    let term = |(s, e): &(String, i8)| if *e == 1 { s.clone() } else { format!("{}^{}", s, e) };
    let n: Vec<String> = num.iter().map(term).collect();
    let dn: Vec<String> = den.iter().map(term).collect();
    let mut out = if n.is_empty() { "1".to_string() } else { n.join("*") };
    if !dn.is_empty() {
        out.push('/');
        if dn.len() == 1 {
            out.push_str(&dn[0]);
        } else {
            out.push('(');
            out.push_str(&dn.join("*"));
            out.push(')');
        }
    }
    out
}

fn base_terms(dims: &[i8; NDIMS], num: &mut Vec<(String, i8)>, den: &mut Vec<(String, i8)>) {
    for i in 0..NDIMS {
        let e = dims[i];
        if e > 0 {
            num.push((BASE_SYMBOLS[i].to_string(), e));
        } else if e < 0 {
            den.push((BASE_SYMBOLS[i].to_string(), -e));
        }
    }
}

impl fmt::Display for Unit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_dimensionless() {
            return write!(f, "1");
        }
        let mut num = Vec::new();
        let mut den = Vec::new();
        for (id, e) in self.params() {
            if e > 0 { &mut num } else { &mut den }.push((symbols::unit_name(id), e.abs()));
        }
        // 1. exact named unit (excluding base symbols, which the formula handles)
        for &(sym, dims, n, dn, pi, pref) in NAMED {
            if pref
                && dims == self.dims
                && Scale::new(n, dn, pi) == self.scale
                && dims.iter().filter(|e| **e != 0).count() > 1
            {
                num.push((sym.to_string(), 1));
                return write!(f, "{}", fmt_terms(&num, &den));
            }
        }
        if self.scale.is_one() {
            base_terms(&self.dims, &mut num, &mut den);
            return write!(f, "{}", fmt_terms(&num, &den));
        }
        // 2. one scaled named unit (power ±1..3) times a unit-scale remainder;
        //    pick the decomposition with the simplest remainder
        let complexity = |d: &[i8; NDIMS]| d.iter().map(|e| e.unsigned_abs() as u32).sum::<u32>();
        let mut best: Option<(u32, &str, i32, [i8; NDIMS])> = None;
        for &(sym, dims, n, dn, pi, pref) in NAMED {
            let u = Unit { dims, scale: Scale::new(n, dn, pi), ..Unit::DIMENSIONLESS };
            if !pref || u.scale.is_one() {
                continue;
            }
            for e in [1i32, -1, 2, -2, 3, -3] {
                let Some(rest) = u.try_pow(e).and_then(|p| self.try_div(&p)) else { continue };
                if rest.scale.is_one() {
                    let score = complexity(&rest.dims) + e.unsigned_abs();
                    if best.is_none_or(|b| score < b.0) {
                        best = Some((score, sym, e, rest.dims));
                    }
                }
            }
        }
        if let Some((_, sym, e, rdims)) = best {
            if e > 0 {
                num.push((sym.to_string(), e as i8));
            } else {
                den.push((sym.to_string(), (-e) as i8));
            }
            base_terms(&rdims, &mut num, &mut den);
            return write!(f, "{}", fmt_terms(&num, &den));
        }
        // 3. fallback: explicit factor
        base_terms(&self.dims, &mut num, &mut den);
        write!(f, "{}*{}", self.scale.to_f64(), fmt_terms(&num, &den))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    impl Unit {
        fn mul(&self, o: &Unit) -> Unit {
            self.try_mul(o).unwrap()
        }
        fn div(&self, o: &Unit) -> Unit {
            self.try_div(o).unwrap()
        }
        fn pow(&self, e: i32) -> Unit {
            self.try_pow(e).unwrap()
        }
    }

    #[test]
    fn out_of_range_units_are_detected() {
        let big = u("m").pow(127);
        assert_eq!(big.try_mul(&u("m")), None);
        assert_eq!(u("m").try_pow(128), None);
        assert_eq!(u("km").try_pow(13), None, "1000^13 exceeds the exact scale range");
        // printing a unit near the limit must not overflow either
        assert!(!u("km").pow(12).to_string().is_empty());
        assert!(!u("um").pow(-6).to_string().is_empty());
    }

    fn u(s: &str) -> Unit {
        Unit::named(s).unwrap()
    }

    #[test]
    fn newton_equals_base_form() {
        let n = u("kg").mul(&u("m")).div(&u("s").pow(2));
        assert_eq!(n, u("N"));
        assert_eq!(n.to_string(), "N");
    }

    #[test]
    fn velocity_and_display() {
        let v = u("m").div(&u("s"));
        assert_eq!(v.to_string(), "m/s");
        assert_eq!(u("m").div(&u("s").pow(2)).to_string(), "m/s^2");
        assert_eq!(u("cm").div(&u("s")).to_string(), "cm/s");
        assert_eq!(u("deg").div(&u("s")).to_string(), "deg/s");
        assert_eq!(u("m").mul(&u("s")).to_string(), "m*s");
        assert_eq!(u("km").to_string(), "km");
        assert_eq!(u("um").to_string(), "um");
        assert_eq!(u("g").to_string(), "g");
        assert_eq!(u("hPa").to_string(), "hPa");
        assert_eq!(Unit::DIMENSIONLESS.div(&u("s").pow(2)).to_string(), "1/s^2");
    }

    #[test]
    fn scales_are_exact() {
        let f = u("m").factor_to(&u("cm")).unwrap();
        assert_eq!(f.as_integer(), Some(100));
        let g = u("mm").mul(&u("km"));
        assert_eq!(g, u("m").pow(2));
        let deg_to_rad = u("deg").factor_to(&u("rad")).unwrap();
        assert!((deg_to_rad.to_f64() - std::f64::consts::PI / 180.0).abs() < 1e-15);
        assert_ne!(u("m"), u("cm"));
    }

    #[test]
    fn sqrt_rules() {
        assert_eq!(u("m").pow(2).sqrt(), Some(u("m")));
        assert_eq!(u("m").sqrt(), None);
        assert_eq!(u("cm").pow(2).sqrt(), Some(u("cm")));
        assert!(u("deg").pow(2).sqrt().is_some());
    }

    #[test]
    fn rpm_is_angular_velocity() {
        let rpm = u("rpm");
        let rads = u("rad").div(&u("s"));
        let f = rpm.factor_to(&rads).unwrap().to_f64();
        assert!((f - 2.0 * std::f64::consts::PI / 60.0).abs() < 1e-12);
    }
}
