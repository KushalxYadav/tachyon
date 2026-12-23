//! The part of TOML that `tachyon.toml` and `tachyon.lock` use: tables, arrays
//! of tables, inline tables, arrays, strings, booleans and whole numbers.

#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    Str(String),
    Int(i64),
    Bool(bool),
    Arr(Vec<Item>),
    Table(Table),
}

/// A value and the line where it is.
#[derive(Clone, Debug, PartialEq)]
pub struct Item {
    pub value: Value,
    pub line: usize,
}

pub type Table = Vec<(String, Item)>;
/// A line, and what is wrong there.
pub type Error = (usize, String);

/// Deeper values are refused: reading them is recursive.
const MAX_DEPTH: usize = 40;

pub fn get<'t>(t: &'t Table, key: &str) -> Option<&'t Item> {
    t.iter().find(|(k, _)| k == key).map(|(_, v)| v)
}

/// A string as it is written in TOML.
pub fn quote(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out += "\\\"",
            '\\' => out += "\\\\",
            '\n' => out += "\\n",
            '\t' => out += "\\t",
            c if c.is_control() => out += &format!("\\u{:04X}", c as u32),
            c => out.push(c),
        }
    }
    out + "\""
}

pub fn parse(text: &str) -> Result<Table, Error> {
    let mut p = Parser { s: text.chars().collect(), i: 0, line: 1 };
    let mut root = Table::new();
    // the table that the lines belong to; the last one of an array of tables
    let mut path: Vec<String> = Vec::new();
    let mut headers: Vec<Vec<String>> = Vec::new();
    loop {
        p.blank();
        let line = p.line;
        match p.peek() {
            None => return Ok(root),
            Some('[') => {
                p.i += 1;
                let many = p.eat('[');
                path = p.key()?;
                p.space();
                if !p.eat(']') || many && !p.eat(']') {
                    return Err((line, "expected `]` after the name of the table".into()));
                }
                if many {
                    let (last, outer) = path.split_last().unwrap();
                    let t = open(&mut root, outer, line)?;
                    if get(t, last).is_none() {
                        t.push((last.clone(), Item { value: Value::Arr(Vec::new()), line }));
                    }
                    let slot = &mut t.iter_mut().find(|(k, _)| k == last).unwrap().1.value;
                    match slot {
                        Value::Arr(xs) if xs.iter().all(|x| matches!(x.value, Value::Table(_))) => {
                            xs.push(Item { value: Value::Table(Table::new()), line })
                        }
                        _ => return Err((line, format!("`{}` is already something else", last))),
                    }
                    headers.retain(|h| !h.starts_with(&path));
                } else {
                    if headers.contains(&path) {
                        return Err((line, format!("the table `{}` is there twice", path.join("."))));
                    }
                    open(&mut root, &path, line)?;
                    headers.push(path.clone());
                }
            }
            Some(_) => {
                let (key, item) = p.pair(0)?;
                let t = open(&mut root, &path, line)?;
                insert(t, &key, item)?;
            }
        }
        p.end_of_line()?;
    }
}

/// The table at `path`, made if it is not there.
fn open<'t>(mut t: &'t mut Table, path: &[String], line: usize) -> Result<&'t mut Table, Error> {
    for k in path {
        let i = match t.iter().position(|(x, _)| x == k) {
            Some(i) => i,
            None => {
                t.push((k.clone(), Item { value: Value::Table(Table::new()), line }));
                t.len() - 1
            }
        };
        let slot = match &mut t[i].1.value {
            Value::Arr(xs) => xs.last_mut().map(|x| &mut x.value),
            v => Some(v),
        };
        match slot {
            Some(Value::Table(inner)) => t = inner,
            _ => return Err((line, format!("`{}` is not a table", k))),
        }
    }
    Ok(t)
}

fn insert(t: &mut Table, key: &[String], item: Item) -> Result<(), Error> {
    let (last, outer) = key.split_last().unwrap();
    let line = item.line;
    let t = open(t, outer, line)?;
    if get(t, last).is_some() {
        return Err((line, format!("`{}` is there twice", last)));
    }
    t.push((last.clone(), item));
    Ok(())
}

struct Parser {
    s: Vec<char>,
    i: usize,
    line: usize,
}

impl Parser {
    fn peek(&self) -> Option<char> {
        self.s.get(self.i).copied()
    }

    fn eat(&mut self, c: char) -> bool {
        let yes = self.peek() == Some(c);
        self.i += usize::from(yes);
        yes
    }

    fn space(&mut self) {
        while matches!(self.peek(), Some(' ' | '\t')) {
            self.i += 1;
        }
    }

    /// Skips spaces, comments and ends of lines.
    fn blank(&mut self) {
        while let Some(c) = self.peek() {
            match c {
                '\n' => self.line += 1,
                ' ' | '\t' | '\r' => {}
                '#' => {
                    while self.peek().is_some_and(|c| c != '\n') {
                        self.i += 1;
                    }
                    continue;
                }
                _ => return,
            }
            self.i += 1;
        }
    }

    fn end_of_line(&mut self) -> Result<(), Error> {
        self.space();
        match self.peek() {
            None | Some('\n' | '\r' | '#') => Ok(()),
            Some(c) => Err((self.line, format!("unexpected `{}` at the end of the line", c))),
        }
    }

    fn key(&mut self) -> Result<Vec<String>, Error> {
        let mut out = Vec::new();
        loop {
            self.space();
            out.push(match self.peek() {
                Some('"' | '\'') => self.string()?,
                _ => {
                    let from = self.i;
                    while self.peek().is_some_and(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-') {
                        self.i += 1;
                    }
                    if from == self.i {
                        return Err((self.line, "expected a name".into()));
                    }
                    self.s[from..self.i].iter().collect()
                }
            });
            self.space();
            if !self.eat('.') {
                return Ok(out);
            }
        }
    }

    fn pair(&mut self, depth: usize) -> Result<(Vec<String>, Item), Error> {
        let key = self.key()?;
        if !self.eat('=') {
            return Err((self.line, format!("expected `=` after `{}`", key.join("."))));
        }
        self.space();
        Ok((key, self.value(depth)?))
    }

    fn value(&mut self, depth: usize) -> Result<Item, Error> {
        let line = self.line;
        if depth > MAX_DEPTH {
            return Err((line, "this is nested too deeply".into()));
        }
        let value = match self.peek() {
            Some('"' | '\'') => Value::Str(self.string()?),
            Some('[') => {
                self.i += 1;
                let mut xs = Vec::new();
                loop {
                    self.blank();
                    if self.eat(']') {
                        break;
                    }
                    xs.push(self.value(depth + 1)?);
                    self.blank();
                    if !self.eat(',') && self.peek() != Some(']') {
                        return Err((self.line, "expected `,` or `]`".into()));
                    }
                }
                Value::Arr(xs)
            }
            Some('{') => {
                self.i += 1;
                let mut t = Table::new();
                self.space();
                while !self.eat('}') {
                    let (key, item) = self.pair(depth + 1)?;
                    insert(&mut t, &key, item)?;
                    self.space();
                    if !self.eat(',') && self.peek() != Some('}') {
                        return Err((self.line, "expected `,` or `}`".into()));
                    }
                    self.space();
                }
                Value::Table(t)
            }
            _ => {
                let from = self.i;
                while self.peek().is_some_and(|c| c.is_ascii_alphanumeric() || "_-+.:".contains(c)) {
                    self.i += 1;
                }
                let word: String = self.s[from..self.i].iter().collect();
                match word.as_str() {
                    "" => return Err((line, "expected a value".into())),
                    "true" => Value::Bool(true),
                    "false" => Value::Bool(false),
                    w => match w.parse() {
                        Ok(n) => Value::Int(n),
                        Err(_) => return Err((line, format!("`{}` is not a value; text needs quotes", w))),
                    },
                }
            }
        };
        Ok(Item { value, line })
    }

    fn string(&mut self) -> Result<String, Error> {
        let quote = self.peek().unwrap();
        self.i += 1;
        let mut out = String::new();
        loop {
            let c = self.peek().filter(|c| *c != '\n').ok_or((self.line, "this text does not end".to_string()))?;
            self.i += 1;
            if c == quote {
                return Ok(out);
            }
            if c != '\\' || quote == '\'' {
                out.push(c);
                continue;
            }
            let e = self.peek();
            self.i += 1;
            out.push(match e {
                Some('n') => '\n',
                Some('t') => '\t',
                Some('r') => '\r',
                Some(c @ ('"' | '\\')) => c,
                Some(u @ ('u' | 'U')) => {
                    let n = if u == 'u' { 4 } else { 8 };
                    let hex: String = self.s[self.i..].iter().take(n).collect();
                    self.i += n.min(self.s.len() - self.i);
                    let code = u32::from_str_radix(&hex, 16).ok().filter(|_| hex.len() == n);
                    code.and_then(char::from_u32).ok_or((self.line, format!("`\\{}{}` is no character", u, hex)))?
                }
                _ => return Err((self.line, "unknown escape after `\\`".into())),
            });
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn text(t: &Table, path: &str) -> String {
        let mut v = Value::Table(t.clone());
        for k in path.split('.') {
            v = match &v {
                Value::Table(t) => get(t, k).unwrap().value.clone(),
                Value::Arr(xs) => xs[k.parse::<usize>().unwrap()].value.clone(),
                v => panic!("{:?}", v),
            };
        }
        match v {
            Value::Str(s) => s,
            v => format!("{:?}", v),
        }
    }

    #[test]
    fn reads_what_projects_contain() {
        let t = parse(
            "# a comment\n[package]\nname = \"a\\u00e4\\\\\" # b\nc = [\"x.c\",\n  'y\\z.c', # last\n]\n\n[dependencies]\n\
             f = { git = \"https://x\", version = \"1.2\" }\ng.path = \"../g\"\n[dependencies.h]\npath = \"h\"\n\
             [[package2]]\nn = \"1\"\n[[package2]]\nn = \"2\"\nok = true\nk = -3\n",
        )
        .unwrap();
        for (path, want) in [
            ("package.name", "aä\\"),
            ("package.c.1", "y\\z.c"),
            ("dependencies.f.version", "1.2"),
            ("dependencies.g.path", "../g"),
            ("dependencies.h.path", "h"),
            ("package2.1.n", "2"),
            ("package2.1.ok", "Bool(true)"),
            ("package2.1.k", "Int(-3)"),
        ] {
            assert_eq!(text(&t, path), want, "{}", path);
        }
        let Value::Table(d) = &get(&t, "dependencies").unwrap().value else { panic!() };
        assert_eq!(get(d, "f").unwrap().line, 9);
        assert_eq!(parse(""), Ok(vec![]));
        assert_eq!(parse("a = \"1\"\r\nb = 2\r\n").unwrap().len(), 2);
    }

    #[test]
    fn says_where_it_is_wrong() {
        for (t, line, what) in [
            ("a = 1\nb", 2, "expected `=`"),
            ("a = 1\na = 2", 2, "twice"),
            ("[a]\n[b]\n[a]", 3, "twice"),
            ("a = x", 1, "needs quotes"),
            ("a = \"x\nb = 1", 1, "does not end"),
            ("a = 1 b = 2", 1, "end of the line"),
            ("a = [1 2]", 1, "expected `,`"),
            ("a = { b = 1", 1, "expected `,`"),
            ("[a", 1, "expected `]`"),
            ("a = 1\n[a]", 2, "not a table"),
            ("a = [1]\n[[a]]", 2, "already something else"),
            ("a = \"\\q\"", 1, "escape"),
            ("a = \"\\u12\"", 1, "no character"),
            ("= 1", 1, "expected a name"),
            ("a =", 1, "expected a value"),
        ] {
            let e = parse(t).unwrap_err();
            assert!(e.0 == line && e.1.contains(what), "{:?}: {:?}", t, e);
        }
        assert!(parse(&format!("a = {}", "[".repeat(100_000))).is_err());
    }

    #[test]
    fn quoted_text_comes_back() {
        for s in ["", "a b", "\"\\\n\t\u{1}ä🚀"] {
            assert_eq!(text(&parse(&format!("a = {}", quote(s))).unwrap(), "a"), s);
        }
    }
}
