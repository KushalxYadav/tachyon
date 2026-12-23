//! JSON, as much as the language server protocol needs.

use std::fmt;

#[derive(Clone, Debug, PartialEq)]
pub enum Json {
    Null,
    Bool(bool),
    Num(f64),
    Str(String),
    Arr(Vec<Json>),
    /// In the order they were written.
    Obj(Vec<(String, Json)>),
}

/// Deeper values are refused: reading them is recursive.
const MAX_DEPTH: usize = 200;

impl Json {
    pub fn parse(text: &str) -> Option<Json> {
        let mut p = Parser { s: text.as_bytes(), text, i: 0 };
        let v = p.value(0)?;
        p.space();
        (p.i == p.s.len()).then_some(v)
    }

    /// The member `key` of an object; `Null` if there is none.
    pub fn get(&self, key: &str) -> &Json {
        match self {
            Json::Obj(xs) => xs.iter().rev().find(|(k, _)| k == key).map_or(&Json::Null, |(_, v)| v),
            _ => &Json::Null,
        }
    }

    /// `at("a.b.c")` is `get("a").get("b").get("c")`.
    pub fn at(&self, path: &str) -> &Json {
        path.split('.').fold(self, |v, key| v.get(key))
    }

    pub fn str(&self) -> Option<&str> {
        match self {
            Json::Str(s) => Some(s),
            _ => None,
        }
    }

    pub fn num(&self) -> Option<f64> {
        match self {
            Json::Num(n) => Some(*n),
            _ => None,
        }
    }

    pub fn bool(&self) -> Option<bool> {
        match self {
            Json::Bool(b) => Some(*b),
            _ => None,
        }
    }

    pub fn items(&self) -> &[Json] {
        match self {
            Json::Arr(xs) => xs,
            _ => &[],
        }
    }

    pub fn is_null(&self) -> bool {
        *self == Json::Null
    }
}

impl From<&str> for Json {
    fn from(s: &str) -> Json {
        Json::Str(s.to_string())
    }
}
impl From<String> for Json {
    fn from(s: String) -> Json {
        Json::Str(s)
    }
}
impl From<bool> for Json {
    fn from(b: bool) -> Json {
        Json::Bool(b)
    }
}
impl From<usize> for Json {
    fn from(n: usize) -> Json {
        Json::Num(n as f64)
    }
}
impl From<i32> for Json {
    fn from(n: i32) -> Json {
        Json::Num(n as f64)
    }
}
impl From<Vec<Json>> for Json {
    fn from(xs: Vec<Json>) -> Json {
        Json::Arr(xs)
    }
}

/// `obj([("a", 1.into())])`
pub fn obj<const N: usize>(members: [(&str, Json); N]) -> Json {
    Json::Obj(members.into_iter().map(|(k, v)| (k.to_string(), v)).collect())
}

impl fmt::Display for Json {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Json::Null => f.write_str("null"),
            Json::Bool(b) => write!(f, "{}", b),
            Json::Num(n) if n.is_finite() => write!(f, "{}", n),
            Json::Num(_) => f.write_str("null"),
            Json::Str(s) => string(f, s),
            Json::Arr(xs) => {
                f.write_str("[")?;
                for (i, x) in xs.iter().enumerate() {
                    write!(f, "{}{}", if i > 0 { "," } else { "" }, x)?;
                }
                f.write_str("]")
            }
            Json::Obj(xs) => {
                f.write_str("{")?;
                for (i, (k, v)) in xs.iter().enumerate() {
                    f.write_str(if i > 0 { "," } else { "" })?;
                    string(f, k)?;
                    write!(f, ":{}", v)?;
                }
                f.write_str("}")
            }
        }
    }
}

fn string(f: &mut fmt::Formatter, s: &str) -> fmt::Result {
    f.write_str("\"")?;
    for c in s.chars() {
        match c {
            '"' => f.write_str("\\\"")?,
            '\\' => f.write_str("\\\\")?,
            '\n' => f.write_str("\\n")?,
            '\r' => f.write_str("\\r")?,
            '\t' => f.write_str("\\t")?,
            c if (c as u32) < 0x20 => write!(f, "\\u{:04x}", c as u32)?,
            c => write!(f, "{}", c)?,
        }
    }
    f.write_str("\"")
}

struct Parser<'a> {
    s: &'a [u8],
    text: &'a str,
    i: usize,
}

impl Parser<'_> {
    fn space(&mut self) {
        while matches!(self.s.get(self.i), Some(b' ' | b'\t' | b'\n' | b'\r')) {
            self.i += 1;
        }
    }

    fn eat(&mut self, c: u8) -> bool {
        let yes = self.s.get(self.i) == Some(&c);
        self.i += usize::from(yes);
        yes
    }

    fn word(&mut self, w: &str, v: Json) -> Option<Json> {
        self.s[self.i..].starts_with(w.as_bytes()).then(|| self.i += w.len()).map(|_| v)
    }

    fn value(&mut self, depth: usize) -> Option<Json> {
        if depth > MAX_DEPTH {
            return None;
        }
        self.space();
        match *self.s.get(self.i)? {
            b'n' => self.word("null", Json::Null),
            b't' => self.word("true", Json::Bool(true)),
            b'f' => self.word("false", Json::Bool(false)),
            b'"' => self.string().map(Json::Str),
            b'[' => {
                self.i += 1;
                let mut xs = Vec::new();
                self.space();
                if self.eat(b']') {
                    return Some(Json::Arr(xs));
                }
                loop {
                    xs.push(self.value(depth + 1)?);
                    self.space();
                    if self.eat(b']') {
                        return Some(Json::Arr(xs));
                    }
                    self.eat(b',').then_some(())?;
                }
            }
            b'{' => {
                self.i += 1;
                let mut xs = Vec::new();
                self.space();
                if self.eat(b'}') {
                    return Some(Json::Obj(xs));
                }
                loop {
                    self.space();
                    let k = self.string()?;
                    self.space();
                    self.eat(b':').then_some(())?;
                    xs.push((k, self.value(depth + 1)?));
                    self.space();
                    if self.eat(b'}') {
                        return Some(Json::Obj(xs));
                    }
                    self.eat(b',').then_some(())?;
                }
            }
            b'-' | b'0'..=b'9' => {
                let from = self.i;
                while matches!(self.s.get(self.i), Some(b'-' | b'+' | b'.' | b'e' | b'E' | b'0'..=b'9')) {
                    self.i += 1;
                }
                self.text[from..self.i].parse().ok().map(Json::Num)
            }
            _ => None,
        }
    }

    fn hex(&mut self) -> Option<u32> {
        let v = u32::from_str_radix(self.text.get(self.i..self.i + 4)?, 16).ok()?;
        self.i += 4;
        Some(v)
    }

    fn string(&mut self) -> Option<String> {
        self.eat(b'"').then_some(())?;
        let mut out = String::new();
        loop {
            let from = self.i;
            while !matches!(self.s.get(self.i)?, b'"' | b'\\') {
                self.i += 1;
            }
            out.push_str(&self.text[from..self.i]);
            if self.eat(b'"') {
                return Some(out);
            }
            self.i += 1;
            let c = *self.s.get(self.i)?;
            self.i += 1;
            out.push(match c {
                b'n' => '\n',
                b't' => '\t',
                b'r' => '\r',
                b'b' => '\u{8}',
                b'f' => '\u{c}',
                b'u' => {
                    let hi = self.hex()?;
                    if (0xd800..0xdc00).contains(&hi) && self.s[self.i..].starts_with(b"\\u") {
                        self.i += 2;
                        let lo = self.hex()?;
                        let low = lo.checked_sub(0xdc00).filter(|x| *x < 0x400);
                        let both = low.map(|x| 0x10000 + ((hi - 0xd800) << 10) + x);
                        both.and_then(char::from_u32).unwrap_or('\u{fffd}')
                    } else {
                        char::from_u32(hi).unwrap_or('\u{fffd}')
                    }
                }
                b'"' | b'\\' | b'/' => c as char,
                _ => return None,
            });
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn round_trip() {
        let text = r#"{"a":[1,-2.5,true,null,"x\n\"\\y"],"b":{},"c":[]}"#;
        let v = Json::parse(text).unwrap();
        assert_eq!(v.to_string(), text);
        assert_eq!(v.get("a").items()[1].num(), Some(-2.5));
        assert_eq!(v.at("b.none"), &Json::Null);
        let v = Json::parse(" { \"k\" : \"\\u00e4\\ud83d\\ude80 \\/ é\" } ").unwrap();
        assert_eq!(v.get("k").str(), Some("ä🚀 / é"));
        assert_eq!(Json::parse(&v.to_string()), Some(v));
        assert_eq!(Json::from("\u{1}").to_string(), "\"\\u0001\"");
    }

    #[test]
    fn malformed_text_is_refused() {
        for t in [
            "",
            "{",
            "[1,",
            "[1 2]",
            "{\"a\"}",
            "\"x",
            "\"\\u12\"",
            "\"\\ud800\\u\"",
            "nul",
            "1 2",
            "{1:2}",
            "-",
            "\"\\q\"",
        ] {
            assert_eq!(Json::parse(t), None, "{}", t);
        }
        assert_eq!(Json::parse(&"[".repeat(100_000)), None);
        assert_eq!(Json::parse("\"\\ud800x\"").unwrap().str(), Some("\u{fffd}x"));
        assert_eq!(Json::parse("\"\\ud800\\u0041\"").unwrap().str(), Some("\u{fffd}"));
    }
}
