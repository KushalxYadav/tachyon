//! Lexical analysis.

use crate::diag::{Diagnostic, Diags, Span};

#[derive(Clone, Debug, PartialEq)]
pub enum Tok {
    Ident(String),
    Int(u128),
    Float(f64),
    Str(String),
    // keywords
    Fn,
    Let,
    Mut,
    Const,
    Struct,
    Enum,
    Fsm,
    Extern,
    If,
    Else,
    While,
    For,
    In,
    Loop,
    Match,
    Return,
    Break,
    Continue,
    True,
    False,
    As,
    Pub,
    Import,
    Impl,
    Static,
    Critical,
    // delimiters
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    // operators
    Lt,
    Gt,
    Le,
    Ge,
    EqEq,
    Ne,
    Eq,
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Bang,
    AndAnd,
    OrOr,
    Amp,
    Pipe,
    Caret,
    PlusEq,
    MinusEq,
    StarEq,
    SlashEq,
    PercentEq,
    Comma,
    Semi,
    Colon,
    ColonColon,
    Dot,
    DotDot,
    Arrow,
    FatArrow,
    Question,
    At,
    Eof,
}

impl Tok {
    /// Human readable description for diagnostics.
    pub fn describe(&self) -> String {
        match self {
            Tok::Ident(s) => format!("identifier `{}`", s),
            Tok::Int(v) => format!("integer `{}`", v),
            Tok::Float(v) => format!("float `{}`", v),
            Tok::Str(_) => "string literal".to_string(),
            Tok::Eof => "end of file".to_string(),
            other => format!("`{}`", other.text()),
        }
    }

    pub fn text(&self) -> &'static str {
        match self {
            Tok::Fn => "fn",
            Tok::Let => "let",
            Tok::Mut => "mut",
            Tok::Const => "const",
            Tok::Struct => "struct",
            Tok::Enum => "enum",
            Tok::Fsm => "fsm",
            Tok::Extern => "extern",
            Tok::If => "if",
            Tok::Else => "else",
            Tok::While => "while",
            Tok::For => "for",
            Tok::In => "in",
            Tok::Loop => "loop",
            Tok::Match => "match",
            Tok::Return => "return",
            Tok::Break => "break",
            Tok::Continue => "continue",
            Tok::True => "true",
            Tok::False => "false",
            Tok::As => "as",
            Tok::Pub => "pub",
            Tok::Import => "import",
            Tok::Impl => "impl",
            Tok::Static => "static",
            Tok::Critical => "critical",
            Tok::LParen => "(",
            Tok::RParen => ")",
            Tok::LBrace => "{",
            Tok::RBrace => "}",
            Tok::LBracket => "[",
            Tok::RBracket => "]",
            Tok::Lt => "<",
            Tok::Gt => ">",
            Tok::Le => "<=",
            Tok::Ge => ">=",
            Tok::EqEq => "==",
            Tok::Ne => "!=",
            Tok::Eq => "=",
            Tok::Plus => "+",
            Tok::Minus => "-",
            Tok::Star => "*",
            Tok::Slash => "/",
            Tok::Percent => "%",
            Tok::Bang => "!",
            Tok::AndAnd => "&&",
            Tok::OrOr => "||",
            Tok::Amp => "&",
            Tok::Pipe => "|",
            Tok::Caret => "^",
            Tok::PlusEq => "+=",
            Tok::MinusEq => "-=",
            Tok::StarEq => "*=",
            Tok::SlashEq => "/=",
            Tok::PercentEq => "%=",
            Tok::Comma => ",",
            Tok::Semi => ";",
            Tok::Colon => ":",
            Tok::ColonColon => "::",
            Tok::Dot => ".",
            Tok::DotDot => "..",
            Tok::Arrow => "->",
            Tok::FatArrow => "=>",
            Tok::Question => "?",
            Tok::At => "@",
            Tok::Ident(_) | Tok::Int(_) | Tok::Float(_) | Tok::Str(_) | Tok::Eof => "",
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Token {
    pub tok: Tok,
    pub span: Span,
}

fn keyword(s: &str) -> Option<Tok> {
    Some(match s {
        "fn" => Tok::Fn,
        "let" => Tok::Let,
        "mut" => Tok::Mut,
        "const" => Tok::Const,
        "struct" => Tok::Struct,
        "enum" => Tok::Enum,
        "fsm" => Tok::Fsm,
        "extern" => Tok::Extern,
        "if" => Tok::If,
        "else" => Tok::Else,
        "while" => Tok::While,
        "for" => Tok::For,
        "in" => Tok::In,
        "loop" => Tok::Loop,
        "match" => Tok::Match,
        "return" => Tok::Return,
        "break" => Tok::Break,
        "continue" => Tok::Continue,
        "true" => Tok::True,
        "false" => Tok::False,
        "as" => Tok::As,
        "pub" => Tok::Pub,
        "import" => Tok::Import,
        "impl" => Tok::Impl,
        "static" => Tok::Static,
        "critical" => Tok::Critical,
        _ => return None,
    })
}

struct Lexer<'a> {
    src: &'a [u8],
    text: &'a str,
    pos: usize,
    out: Vec<Token>,
    base: usize,
}

impl<'a> Lexer<'a> {
    fn peek(&self, off: usize) -> u8 {
        *self.src.get(self.pos + off).unwrap_or(&0)
    }

    fn push(&mut self, tok: Tok, lo: usize) {
        self.out.push(Token { tok, span: Span::new(self.base + lo, self.base + self.pos) });
    }

    fn sp(&self, lo: usize, hi: usize) -> Span {
        Span::new(self.base + lo, self.base + hi)
    }

    fn skip_trivia(&mut self, diags: &mut Diags) {
        loop {
            let c = self.peek(0);
            if c == b' ' || c == b'\t' || c == b'\n' || c == b'\r' {
                self.pos += 1;
            } else if c == b'/' && self.peek(1) == b'/' {
                while self.pos < self.src.len() && self.src[self.pos] != b'\n' {
                    self.pos += 1;
                }
            } else if c == b'/' && self.peek(1) == b'*' {
                let start = self.pos;
                self.pos += 2;
                let mut depth = 1;
                while depth > 0 {
                    if self.pos >= self.src.len() {
                        diags.push(
                            Diagnostic::error("E0002", self.sp(start, start + 2), "unterminated block comment")
                                .label("comment starts here"),
                        );
                        return;
                    }
                    if self.peek(0) == b'/' && self.peek(1) == b'*' {
                        depth += 1;
                        self.pos += 2;
                    } else if self.peek(0) == b'*' && self.peek(1) == b'/' {
                        depth -= 1;
                        self.pos += 2;
                    } else {
                        self.pos += 1;
                    }
                }
            } else {
                return;
            }
        }
    }

    fn number(&mut self, diags: &mut Diags) {
        let lo = self.pos;
        let radix = if self.peek(0) == b'0' && (self.peek(1) == b'x' || self.peek(1) == b'X') {
            self.pos += 2;
            16
        } else if self.peek(0) == b'0' && (self.peek(1) == b'b' || self.peek(1) == b'B') {
            self.pos += 2;
            2
        } else {
            10
        };
        let digits_start = self.pos;
        while self.peek(0).is_ascii_alphanumeric() || self.peek(0) == b'_' {
            // stop before an exponent marker in decimal so `1e3` is handled below
            if radix == 10 && (self.peek(0) == b'e' || self.peek(0) == b'E') {
                break;
            }
            self.pos += 1;
        }
        let mut is_float = false;
        if radix == 10 && self.peek(0) == b'.' && self.peek(1).is_ascii_digit() {
            is_float = true;
            self.pos += 1;
            while self.peek(0).is_ascii_digit() || self.peek(0) == b'_' {
                self.pos += 1;
            }
        }
        if radix == 10
            && (self.peek(0) == b'e' || self.peek(0) == b'E')
            && (self.peek(1).is_ascii_digit()
                || ((self.peek(1) == b'+' || self.peek(1) == b'-') && self.peek(2).is_ascii_digit()))
        {
            is_float = true;
            self.pos += 2;
            while self.peek(0).is_ascii_digit() {
                self.pos += 1;
            }
        }
        // swallow any trailing identifier characters into the (bad) literal
        let mut bad_suffix = false;
        while self.peek(0).is_ascii_alphanumeric() || self.peek(0) == b'_' {
            bad_suffix = true;
            self.pos += 1;
        }
        let raw: String = self.text[digits_start..self.pos].chars().filter(|c| *c != '_').collect();
        let span = self.sp(lo, self.pos);
        if bad_suffix {
            diags.push(
                Diagnostic::error("E0003", span, "malformed numeric literal")
                    .help("Tachyon literals take units in brackets, e.g. `10.0[m]`, not suffixes"),
            );
            self.push(Tok::Int(0), lo);
            return;
        }
        if is_float {
            match raw.parse::<f64>() {
                Ok(v) if v.is_finite() => self.push(Tok::Float(v), lo),
                _ => {
                    diags.push(Diagnostic::error("E0003", span, "float literal out of range"));
                    self.push(Tok::Float(0.0), lo);
                }
            }
        } else {
            match u128::from_str_radix(&raw, radix) {
                Ok(v) if v <= u64::MAX as u128 => self.push(Tok::Int(v), lo),
                _ => {
                    diags.push(Diagnostic::error("E0003", span, "integer literal is invalid or exceeds 64 bits"));
                    self.push(Tok::Int(0), lo);
                }
            }
        }
    }

    fn string(&mut self, diags: &mut Diags) {
        let lo = self.pos;
        self.pos += 1;
        let mut s = String::new();
        loop {
            if self.pos >= self.src.len() {
                diags.push(Diagnostic::error("E0002", self.sp(lo, lo + 1), "unterminated string literal"));
                break;
            }
            let ch = self.text[self.pos..].chars().next().unwrap();
            match ch {
                '"' => {
                    self.pos += 1;
                    break;
                }
                '\\' => {
                    let esc = self.peek(1);
                    let c = match esc {
                        b'n' => '\n',
                        b't' => '\t',
                        b'r' => '\r',
                        b'\\' => '\\',
                        b'"' => '"',
                        _ => {
                            diags.push(Diagnostic::error(
                                "E0002",
                                self.sp(self.pos, self.pos + 2),
                                "unknown escape sequence in string literal",
                            ));
                            '?'
                        }
                    };
                    s.push(c);
                    self.pos += 2;
                }
                '\0' => {
                    let sp = self.sp(self.pos, self.pos + 1);
                    diags.push(Diagnostic::error("E0002", sp, "a string cannot contain a NUL character"));
                    self.pos += 1;
                }
                '\n' => {
                    diags.push(Diagnostic::error("E0002", self.sp(lo, self.pos), "unterminated string literal"));
                    break;
                }
                c => {
                    s.push(c);
                    self.pos += c.len_utf8();
                }
            }
        }
        self.push(Tok::Str(s), lo);
    }

    fn run(&mut self, diags: &mut Diags) {
        loop {
            self.skip_trivia(diags);
            if self.pos >= self.src.len() {
                break;
            }
            let lo = self.pos;
            let c = self.peek(0);
            if c.is_ascii_alphabetic() || c == b'_' {
                while self.peek(0).is_ascii_alphanumeric() || self.peek(0) == b'_' {
                    self.pos += 1;
                }
                let word = &self.text[lo..self.pos];
                let tok = keyword(word).unwrap_or_else(|| Tok::Ident(word.to_string()));
                self.push(tok, lo);
                continue;
            }
            if c.is_ascii_digit() {
                self.number(diags);
                continue;
            }
            if c == b'"' {
                self.string(diags);
                continue;
            }
            let two = [c, self.peek(1)];
            let tok2 = match &two {
                b"<=" => Some(Tok::Le),
                b">=" => Some(Tok::Ge),
                b"==" => Some(Tok::EqEq),
                b"!=" => Some(Tok::Ne),
                b"&&" => Some(Tok::AndAnd),
                b"||" => Some(Tok::OrOr),
                b"+=" => Some(Tok::PlusEq),
                b"-=" => Some(Tok::MinusEq),
                b"*=" => Some(Tok::StarEq),
                b"/=" => Some(Tok::SlashEq),
                b"%=" => Some(Tok::PercentEq),
                b"::" => Some(Tok::ColonColon),
                b".." => Some(Tok::DotDot),
                b"->" => Some(Tok::Arrow),
                b"=>" => Some(Tok::FatArrow),
                _ => None,
            };
            if let Some(t) = tok2 {
                self.pos += 2;
                self.push(t, lo);
                continue;
            }
            let tok1 = match c {
                b'(' => Tok::LParen,
                b')' => Tok::RParen,
                b'{' => Tok::LBrace,
                b'}' => Tok::RBrace,
                b'[' => Tok::LBracket,
                b']' => Tok::RBracket,
                b'<' => Tok::Lt,
                b'>' => Tok::Gt,
                b'=' => Tok::Eq,
                b'+' => Tok::Plus,
                b'-' => Tok::Minus,
                b'*' => Tok::Star,
                b'/' => Tok::Slash,
                b'%' => Tok::Percent,
                b'!' => Tok::Bang,
                b'&' => Tok::Amp,
                b'|' => Tok::Pipe,
                b'^' => Tok::Caret,
                b',' => Tok::Comma,
                b';' => Tok::Semi,
                b':' => Tok::Colon,
                b'.' => Tok::Dot,
                b'?' => Tok::Question,
                b'@' => Tok::At,
                _ => {
                    let ch = self.text[self.pos..].chars().next().unwrap();
                    self.pos += ch.len_utf8();
                    diags.push(Diagnostic::error(
                        "E0001",
                        self.sp(lo, self.pos),
                        format!("unexpected character `{}`", ch.escape_default()),
                    ));
                    continue;
                }
            };
            self.pos += 1;
            self.push(tok1, lo);
        }
        let end = self.src.len();
        self.out.push(Token { tok: Tok::Eof, span: self.sp(end, end) });
    }
}

/// Tokenize `src`. Always returns a token stream terminated by `Tok::Eof`.
pub fn lex(src: &str, diags: &mut Diags) -> Vec<Token> {
    lex_at(src, 0, diags)
}

/// Tokenize a file whose first byte sits at global offset `base`.
pub fn lex_at(src: &str, base: u32, diags: &mut Diags) -> Vec<Token> {
    let mut lx = Lexer { src: src.as_bytes(), text: src, pos: 0, out: Vec::new(), base: base as usize };
    lx.run(diags);
    lx.out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn toks(s: &str) -> Vec<Tok> {
        let mut d = Diags::new();
        let t = lex(s, &mut d);
        assert!(!d.has_errors(), "{:?}", d.items);
        t.into_iter().map(|t| t.tok).collect()
    }

    #[test]
    fn units_and_ranges() {
        assert_eq!(
            toks("9.81[m/s^2] 0..10 1e-3"),
            vec![
                Tok::Float(9.81),
                Tok::LBracket,
                Tok::Ident("m".into()),
                Tok::Slash,
                Tok::Ident("s".into()),
                Tok::Caret,
                Tok::Int(2),
                Tok::RBracket,
                Tok::Int(0),
                Tok::DotDot,
                Tok::Int(10),
                Tok::Float(1e-3),
                Tok::Eof
            ]
        );
    }

    #[test]
    fn operators_and_comments() {
        assert_eq!(
            toks("a -> b => c /* x /* nested */ */ :: // tail\n0x1F"),
            vec![
                Tok::Ident("a".into()),
                Tok::Arrow,
                Tok::Ident("b".into()),
                Tok::FatArrow,
                Tok::Ident("c".into()),
                Tok::ColonColon,
                Tok::Int(0x1F),
                Tok::Eof
            ]
        );
    }

    #[test]
    fn bad_suffix_is_error() {
        let mut d = Diags::new();
        lex("10m", &mut d);
        assert!(d.items.iter().any(|x| x.code == "E0003"));
    }

    #[test]
    fn strings() {
        assert_eq!(toks(r#""a\n\"b""#), vec![Tok::Str("a\n\"b".into()), Tok::Eof]);
    }
}
