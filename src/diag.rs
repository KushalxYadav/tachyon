//! Source spans, diagnostics and rustc-style rendering.

use std::fmt::Write as _;

/// A half-open byte range `[lo, hi)` into the source text.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default, PartialOrd, Ord)]
pub struct Span {
    pub lo: u32,
    pub hi: u32,
}

impl Span {
    pub const DUMMY: Span = Span { lo: 0, hi: 0 };

    pub fn new(lo: usize, hi: usize) -> Span {
        Span { lo: lo as u32, hi: hi as u32 }
    }

    /// Smallest span covering both `self` and `other`.
    pub fn to(self, other: Span) -> Span {
        Span { lo: self.lo.min(other.lo), hi: self.hi.max(other.hi) }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Severity {
    Error,
    Warning,
}

/// A single compiler diagnostic with a stable error code.
#[derive(Clone, Debug)]
pub struct Diagnostic {
    pub severity: Severity,
    pub code: &'static str,
    pub message: String,
    pub span: Span,
    pub label: Option<String>,
    pub secondary: Vec<(Span, String)>,
    pub notes: Vec<String>,
    pub help: Vec<String>,
    /// Found in an instance of a generic item, not in its definition.
    pub in_instance: bool,
}

impl Diagnostic {
    pub fn error(code: &'static str, span: Span, message: impl Into<String>) -> Diagnostic {
        Diagnostic {
            severity: Severity::Error,
            code,
            message: message.into(),
            span,
            label: None,
            secondary: Vec::new(),
            notes: Vec::new(),
            help: Vec::new(),
            in_instance: false,
        }
    }

    pub fn warning(code: &'static str, span: Span, message: impl Into<String>) -> Diagnostic {
        let mut d = Diagnostic::error(code, span, message);
        d.severity = Severity::Warning;
        d
    }

    pub fn label(mut self, l: impl Into<String>) -> Self {
        self.label = Some(l.into());
        self
    }

    pub fn secondary(mut self, span: Span, l: impl Into<String>) -> Self {
        self.secondary.push((span, l.into()));
        self
    }

    pub fn note(mut self, n: impl Into<String>) -> Self {
        self.notes.push(n.into());
        self
    }

    pub fn help(mut self, h: impl Into<String>) -> Self {
        self.help.push(h.into());
        self
    }
}

/// Accumulates diagnostics across compiler passes.
#[derive(Default, Debug)]
pub struct Diags {
    pub items: Vec<Diagnostic>,
}

impl Diags {
    pub fn new() -> Diags {
        Diags::default()
    }

    pub fn push(&mut self, d: Diagnostic) {
        self.items.push(d);
    }

    /// The diagnostics from `from` on are about `name`. If that is an instance
    /// of a generic item, first used at `at`, say so, and drop what an earlier
    /// instance has already reported.
    pub fn in_instance(&mut self, from: usize, name: &str, at: Option<Span>) {
        let Some(at) = at else { return };
        for mut d in self.items.split_off(from) {
            d.in_instance = true;
            if !self.items.iter().any(|e| e.code == d.code && e.span == d.span) {
                self.items.push(d.secondary(at, format!("`{}` is needed here", name)));
            }
        }
    }

    pub fn has_errors(&self) -> bool {
        self.items.iter().any(|d| d.severity == Severity::Error)
    }

    pub fn error_count(&self) -> usize {
        self.items.iter().filter(|d| d.severity == Severity::Error).count()
    }

    /// Sort diagnostics by source position (stable for equal positions).
    pub fn sort(&mut self) {
        self.items.sort_by_key(|d| (d.span.lo, d.span.hi));
    }
}

/// A source file with a precomputed line table.
#[derive(Debug, Clone)]
pub struct SourceFile {
    pub name: String,
    pub text: String,
    /// Offset of this file's first byte in the global span space.
    pub base: u32,
    line_starts: Vec<usize>,
}

impl SourceFile {
    pub fn new(name: impl Into<String>, text: impl Into<String>) -> SourceFile {
        let text = text.into();
        let mut line_starts = vec![0];
        for (i, b) in text.bytes().enumerate() {
            if b == b'\n' {
                line_starts.push(i + 1);
            }
        }
        SourceFile { name: name.into(), text, base: 0, line_starts }
    }

    /// Whether a global offset falls inside this file (end of file included).
    pub fn contains(&self, pos: u32) -> bool {
        pos >= self.base && (pos - self.base) as usize <= self.text.len()
    }

    /// 1-based (line, column) of a byte offset. Columns count characters.
    pub fn line_col(&self, pos: u32) -> (usize, usize) {
        let pos = (pos.saturating_sub(self.base) as usize).min(self.text.len());
        let line = match self.line_starts.binary_search(&pos) {
            Ok(l) => l,
            Err(l) => l - 1,
        };
        let start = self.line_starts[line];
        let col = self.text[start..pos].chars().count() + 1;
        (line + 1, col)
    }

    /// Line and column as editors count them: from 0, in UTF-16 units.
    pub fn utf16_position(&self, pos: u32) -> (usize, usize) {
        let mut pos = (pos.saturating_sub(self.base) as usize).min(self.text.len());
        while !self.text.is_char_boundary(pos) {
            pos -= 1;
        }
        let line = self.line_starts.partition_point(|s| *s <= pos) - 1;
        (line, self.text[self.line_starts[line]..pos].encode_utf16().count())
    }

    /// The offset of such a position; the end of the line, or of the text, if
    /// it is behind that.
    pub fn utf16_offset(&self, line: usize, col: usize) -> u32 {
        let Some(&start) = self.line_starts.get(line) else { return self.base + self.text.len() as u32 };
        let mut units = 0;
        let text = self.line_text(line + 1);
        let at = text.char_indices().find(|(_, c)| {
            let here = units >= col;
            units += c.len_utf16();
            here
        });
        self.base + (start + at.map_or(text.len(), |a| a.0)) as u32
    }

    /// Text of a 1-based line, without its trailing newline.
    pub fn line_text(&self, line: usize) -> &str {
        let start = self.line_starts[line - 1];
        let end = if line < self.line_starts.len() { self.line_starts[line] } else { self.text.len() };
        self.text[start..end].trim_end_matches(['\n', '\r'])
    }

    /// Column range (1-based start, width) of a span clipped to its first line.
    fn columns(&self, span: Span) -> (usize, usize, usize) {
        let (line, col) = self.line_col(span.lo);
        let (end_line, end_col) = self.line_col(span.hi);
        let text = self.line_text(line);
        let width = if end_line == line {
            end_col.saturating_sub(col).max(1)
        } else {
            (text.chars().count() + 1).saturating_sub(col).max(1)
        };
        (line, col, width)
    }

    /// One source line followed by one underline row per (span, marker, label).
    fn snippet(&self, out: &mut String, marks: &[(Span, char, Option<&str>)], gutter: usize) {
        let line = self.line_col(marks[0].0.lo).0;
        let text = self.line_text(line);
        let _ = writeln!(out, "{:>gutter$} |", "");
        let _ = writeln!(out, "{:>gutter$} | {}", line, text);
        for (span, marker, label) in marks {
            let (_, col, width) = self.columns(*span);
            let pad: String = text.chars().take(col - 1).map(|c| if c == '\t' { '\t' } else { ' ' }).collect();
            let m: String = std::iter::repeat_n(*marker, width).collect();
            match label {
                Some(l) if !l.is_empty() => {
                    let _ = writeln!(out, "{:>gutter$} | {}{} {}", "", pad, m, l);
                }
                _ => {
                    let _ = writeln!(out, "{:>gutter$} | {}{}", "", pad, m);
                }
            }
        }
    }

    /// Render a diagnostic in a rustc-like human readable format.
    pub fn render(&self, d: &Diagnostic) -> String {
        render_diag(d, &|_| self)
    }

    /// Render all diagnostics followed by a summary line.
    pub fn render_all(&self, diags: &Diags) -> String {
        render_all_with(diags, &self.name, &|_| self)
    }
}

/// Every source file of a program, laid out in one global offset space so a
/// `Span` identifies its file without carrying a file id.
#[derive(Debug, Clone, Default)]
pub struct SourceMap {
    /// Display name of the root file.
    pub name: String,
    pub files: Vec<SourceFile>,
}

impl SourceMap {
    pub fn new(name: impl Into<String>) -> SourceMap {
        SourceMap { name: name.into(), files: Vec::new() }
    }

    /// Add a file; returns its index. Files are separated by a one-byte gap.
    pub fn add(&mut self, name: impl Into<String>, text: impl Into<String>) -> usize {
        let mut f = SourceFile::new(name, text);
        f.base = self.files.last().map(|l| l.base + l.text.len() as u32 + 1).unwrap_or(0);
        self.files.push(f);
        self.files.len() - 1
    }

    pub fn file_of(&self, pos: u32) -> &SourceFile {
        self.files.iter().rev().find(|f| pos >= f.base).or(self.files.first()).expect("empty source map")
    }

    /// 1-based (line, column) of a global offset within its own file.
    pub fn line_col(&self, pos: u32) -> (usize, usize) {
        self.file_of(pos).line_col(pos)
    }

    pub fn render(&self, d: &Diagnostic) -> String {
        render_diag(d, &|pos| self.file_of(pos))
    }

    pub fn render_all(&self, diags: &Diags) -> String {
        render_all_with(diags, &self.name, &|pos| self.file_of(pos))
    }
}

type Lookup<'a> = dyn Fn(u32) -> &'a SourceFile + 'a;

fn render_diag<'a>(d: &Diagnostic, file_of: &Lookup<'a>) -> String {
    let mut out = String::new();
    let kind = match d.severity {
        Severity::Error => "error",
        Severity::Warning => "warning",
    };
    let _ = writeln!(out, "{}[{}]: {}", kind, d.code, d.message);
    let pf = file_of(d.span.lo);
    let (line, col) = pf.line_col(d.span.lo);
    let mut max_line = line;
    for (s, _) in &d.secondary {
        max_line = max_line.max(file_of(s.lo).line_col(s.lo).0);
    }
    let gutter = max_line.to_string().len();
    let _ = writeln!(out, "{:>gutter$}--> {}:{}:{}", "", pf.name, line, col);
    // labels on the primary line share its snippet; others get their own
    let mut marks: Vec<(Span, char, Option<&str>)> = vec![(d.span, '^', d.label.as_deref())];
    let mut others = Vec::new();
    for (s, l) in &d.secondary {
        let sf = file_of(s.lo);
        let same_line = std::ptr::eq(sf, pf) && sf.line_col(s.lo).0 == line;
        if same_line && *s != d.span {
            marks.push((*s, '-', Some(l.as_str())));
        } else if !same_line {
            others.push((*s, l.as_str()));
        }
    }
    pf.snippet(&mut out, &marks, gutter);
    for (s, l) in others {
        let sf = file_of(s.lo);
        let (sl, sc) = sf.line_col(s.lo);
        let _ = writeln!(out, "{:>gutter$}::: {}:{}:{}", "", sf.name, sl, sc);
        sf.snippet(&mut out, &[(s, '-', Some(l))], gutter);
    }
    if !d.notes.is_empty() || !d.help.is_empty() {
        let _ = writeln!(out, "{:>gutter$} |", "");
    }
    for n in &d.notes {
        let mut lines = n.lines();
        if let Some(first) = lines.next() {
            let _ = writeln!(out, "{:>gutter$} = note: {}", "", first);
        }
        for rest in lines {
            let _ = writeln!(out, "{:>gutter$}         {}", "", rest);
        }
    }
    for h in &d.help {
        let _ = writeln!(out, "{:>gutter$} = help: {}", "", h);
    }
    out
}

fn render_all_with<'a>(diags: &Diags, name: &str, file_of: &Lookup<'a>) -> String {
    let mut out = String::new();
    for d in &diags.items {
        out.push_str(&render_diag(d, file_of));
        out.push('\n');
    }
    let n = diags.error_count();
    if n > 0 {
        let _ = writeln!(
            out,
            "error: could not compile `{}` due to {} previous error{}",
            name,
            n,
            if n == 1 { "" } else { "s" }
        );
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn line_col_basic() {
        let f = SourceFile::new("t.ty", "ab\ncde\n\nf");
        assert_eq!(f.line_col(0), (1, 1));
        assert_eq!(f.line_col(3), (2, 1));
        assert_eq!(f.line_col(5), (2, 3));
        assert_eq!(f.line_col(8), (4, 1));
        assert_eq!(f.line_text(2), "cde");
    }

    #[test]
    fn utf16_positions() {
        let f = SourceFile::new("t.ty", "aä🚀b\r\nc\n");
        for (offset, at) in
            [(0, (0, 0)), (1, (0, 1)), (3, (0, 2)), (7, (0, 4)), (8, (0, 5)), (10, (1, 0)), (12, (2, 0))]
        {
            assert_eq!(f.utf16_position(offset), at);
            assert_eq!(f.utf16_offset(at.0, at.1), offset);
        }
        assert_eq!(f.utf16_position(5), (0, 2)); // inside a character
        assert_eq!(f.utf16_offset(0, 99), 8);
        assert_eq!(f.utf16_offset(9, 0), 12);
    }

    #[test]
    fn render_has_code_and_location() {
        let f = SourceFile::new("t.ty", "let x = a + b;\n");
        let d = Diagnostic::error("E2002", Span::new(8, 13), "unit mismatch").label("here");
        let r = f.render(&d);
        assert!(r.contains("error[E2002]: unit mismatch"));
        assert!(r.contains("t.ty:1:9"));
        assert!(r.contains("^^^^^ here"));
    }
}
