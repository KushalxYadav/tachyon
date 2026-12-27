//! `tyc lsp`: a server for the Language Server Protocol, on standard input and
//! output. An editor shows what the compiler knows: errors while typing, types
//! and units, where names are declared, and what real-time code costs.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::io::{self, BufRead, Write};
use std::path::{Path, PathBuf};
use std::sync::mpsc::{self, RecvTimeoutError};
use std::time::Duration;

use crate::codegen::{self, CodegenOptions};
use crate::diag::{SourceFile, Span};
use crate::driver::Options;
use crate::hir::Target;
use json::{obj, Json};
use project::Project;

mod docs;
mod features;
pub mod json;
mod project;

/// Wait until the user pauses before checking a change.
const PAUSE: Duration = Duration::from_millis(120);

// ==================================================================== files
/// `file:///a%20b.ty` as a path. Other schemes, for files that are not saved
/// yet, stay as they are.
pub fn to_path(uri: &str) -> PathBuf {
    let Some(rest) = uri.strip_prefix("file://") else { return PathBuf::from(uri) };
    let rest = &rest[rest.find('/').unwrap_or(rest.len())..];
    let mut bytes = Vec::new();
    let mut it = rest.as_bytes().iter();
    while let Some(&b) = it.next() {
        let hex = |s: &[u8]| u8::from_str_radix(std::str::from_utf8(s).ok()?, 16).ok();
        match it.as_slice().get(..2).filter(|_| b == b'%').and_then(hex) {
            Some(v) => {
                bytes.push(v);
                it.nth(1);
            }
            None => bytes.push(b),
        }
    }
    let path = String::from_utf8_lossy(&bytes).into_owned();
    // `/c:/x` on Windows
    let drive = path.as_bytes().get(2) == Some(&b':') && path.as_bytes()[1].is_ascii_alphabetic();
    PathBuf::from(if drive { &path[1..] } else { &path })
}

pub fn to_uri(path: &Path) -> String {
    let text = path.display().to_string().replace('\\', "/");
    if text.split_once(':').is_some_and(|(scheme, _)| scheme.len() > 1 && !scheme.contains('/')) {
        return text; // not a file
    }
    let mut out = String::from(if text.starts_with('/') { "file://" } else { "file:///" });
    for b in text.bytes() {
        match b {
            b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'/' | b'-' | b'_' | b'.' | b'~' => out.push(b as char),
            b => out += &format!("%{:02X}", b),
        }
    }
    out
}

// ==================================================================== messages
/// The next message, or `None` at the end of the input. Text that is not JSON
/// becomes `Null`.
fn read(input: &mut impl BufRead) -> io::Result<Option<Json>> {
    let mut length = None;
    loop {
        let mut line = String::new();
        if input.read_line(&mut line)? == 0 {
            return Ok(None);
        }
        let line = line.trim_end();
        if line.is_empty() {
            match length {
                Some(_) => break,
                None => continue,
            }
        }
        if let Some((name, value)) = line.split_once(':') {
            if name.eq_ignore_ascii_case("content-length") {
                length = value.trim().parse::<usize>().ok();
            }
        }
    }
    let mut body = vec![0; length.unwrap()];
    input.read_exact(&mut body)?;
    Ok(Some(std::str::from_utf8(&body).ok().and_then(Json::parse).unwrap_or(Json::Null)))
}

fn write(out: &mut impl Write, message: Json) -> io::Result<()> {
    let text = message.to_string();
    write!(out, "Content-Length: {}\r\n\r\n{}", text.len(), text)?;
    out.flush()
}

/// Serve until the client says `exit` or goes away. The result is the exit
/// code: 1 if it did not say `shutdown` first.
pub fn serve() -> i32 {
    let (tx, rx) = mpsc::channel();
    std::thread::spawn(move || {
        let mut input = io::stdin().lock();
        while let Ok(Some(m)) = read(&mut input) {
            if tx.send(m).is_err() {
                break;
            }
        }
    });
    let mut s = Server::default();
    let mut out = io::stdout().lock();
    loop {
        let next =
            if s.changed { rx.recv_timeout(PAUSE) } else { rx.recv().map_err(|_| RecvTimeoutError::Disconnected) };
        let answers = match next {
            Ok(m) => s.handle(&m),
            Err(RecvTimeoutError::Timeout) => s.publish(),
            Err(RecvTimeoutError::Disconnected) => return i32::from(!s.stopping),
        };
        for a in answers {
            if write(&mut out, a).is_err() {
                return 1;
            }
        }
        if let Some(code) = s.exit {
            return code;
        }
    }
}

#[derive(Default)]
pub struct Server {
    project: Project,
    /// The names that the client uses for its open files.
    uris: HashMap<PathBuf, String>,
    /// Problems last sent, by file.
    sent: BTreeMap<PathBuf, String>,
    /// What real-time functions cost when there was no error.
    costs: HashMap<String, String>,
    /// Something is not published yet.
    changed: bool,
    snippets: bool,
    stopping: bool,
    exit: Option<i32>,
}

fn notification(method: &str, params: Json) -> Json {
    obj([("jsonrpc", "2.0".into()), ("method", method.into()), ("params", params)])
}

const INVALID: i32 = -32602;
const REFUSED: i32 = -32803;

type Reply = Result<Json, (i32, String)>;

impl Server {
    /// Everything to send in answer to one message.
    pub fn handle(&mut self, m: &Json) -> Vec<Json> {
        let (method, id, params) = (m.get("method").str(), m.get("id"), m.get("params"));
        let Some(method) = method else { return Vec::new() }; // an answer to us
        if id.is_null() {
            return self.notified(method, params);
        }
        let reply = match self.request(method, params) {
            Ok(v) => ("result", v),
            Err((code, text)) => ("error", obj([("code", code.into()), ("message", text.into())])),
        };
        vec![obj([("jsonrpc", "2.0".into()), ("id", id.clone()), reply])]
    }

    fn uri(&self, path: &Path) -> String {
        self.uris.get(path).cloned().unwrap_or_else(|| to_uri(path))
    }

    /// Addresses of open files the way the client writes them.
    fn local(&self, v: Json) -> Json {
        match v {
            Json::Obj(xs) => {
                let own = |k: &str, v: Json| match v {
                    Json::Str(s) if k == "uri" => Json::Str(self.uri(&to_path(&s))),
                    v => self.local(v),
                };
                let key = |k: String| if k.starts_with("file://") { self.uri(&to_path(&k)) } else { k };
                Json::Obj(xs.into_iter().map(|(k, v)| (key(k.clone()), own(&k, v))).collect())
            }
            Json::Arr(xs) => Json::Arr(xs.into_iter().map(|x| self.local(x)).collect()),
            v => v,
        }
    }

    fn notified(&mut self, method: &str, params: &Json) -> Vec<Json> {
        let uri = params.at("textDocument.uri").str().unwrap_or("");
        let path = to_path(uri);
        match method {
            "textDocument/didOpen" => {
                self.uris.insert(path.clone(), uri.to_string());
                self.project.set(path, params.at("textDocument.text").str().unwrap_or("").to_string());
                self.changed = true;
            }
            "textDocument/didChange" => {
                // the whole text each time
                if let Some(t) = params.get("contentChanges").items().last().and_then(|c| c.get("text").str()) {
                    self.project.set(path, t.to_string());
                    self.changed = true;
                }
            }
            "textDocument/didClose" => {
                self.project.close(&path);
                self.uris.remove(&path);
                self.changed = true;
            }
            "textDocument/didSave" | "workspace/didChangeWatchedFiles" => self.changed = true,
            "workspace/didChangeConfiguration" => {
                let settings = params.get("settings");
                let own = settings.get("tachyon");
                self.configure(if own.is_null() { settings } else { own });
                self.changed = true;
            }
            "workspace/didChangeWorkspaceFolders" => {
                let folders = |key: &str| {
                    let list = params.get("event").get(key).items().iter();
                    list.filter_map(|f| f.get("uri").str()).map(to_path).collect::<Vec<_>>()
                };
                let gone = folders("removed");
                self.project.folders.retain(|f| !gone.contains(f));
                self.project.folders.extend(folders("added"));
                self.changed = true;
            }
            "exit" => self.exit = Some(i32::from(!self.stopping)),
            _ => {}
        }
        Vec::new()
    }

    fn configure(&mut self, settings: &Json) {
        let positive = |v: &Json| v.num().filter(|n| *n > 0.0);
        let target = settings.get("target").str().and_then(Target::from_name).unwrap_or(Target::CORTEX_M);
        let stack = positive(settings.get("stackSize")).map(|n| n as u64);
        self.project.reset(Options {
            drop_tests: false,
            target,
            cpu_mhz: positive(settings.get("cpuMhz")),
            // other targets have no interrupts that share a stack
            stack_size: stack.filter(|_| target.interrupt_entry.is_some()),
        });
    }

    fn request(&mut self, method: &str, params: &Json) -> Reply {
        let path = to_path(params.at("textDocument.uri").str().unwrap_or(""));
        let point = |p: &Json| {
            let n = |k: &str| p.get(k).num().unwrap_or(0.0) as usize;
            (n("line"), n("character"))
        };
        let at = point(params.get("position"));
        match method {
            "initialize" => return Ok(self.initialize(params)),
            "shutdown" => {
                self.stopping = true;
                return Ok(Json::Null);
            }
            _ if self.stopping => return Err((-32600, "the server is shutting down".into())),
            "workspace/symbol" => {
                let mut found = BTreeMap::new();
                let query = params.get("query").str().unwrap_or("");
                for main in self.mains() {
                    if let Some(c) = self.project.check(&main) {
                        features::find_items(c, query, &mut found);
                    }
                }
                return Ok(self.local(found.into_values().collect::<Vec<_>>().into()));
            }
            _ if !method.starts_with("textDocument/") && !method.starts_with("tachyon/") => {
                return Err((-32601, format!("unknown request `{}`", method)))
            }
            _ => {}
        }
        if !self.project.is_open(&path) {
            return Err((INVALID, format!("`{}` is not open", path.display())));
        }
        let answer = match method {
            "textDocument/documentSymbol" => features::outline(&self.project.text(&path).unwrap_or_default()),
            "textDocument/completion" => features::complete(&mut self.project, &path, at, self.snippets),
            "textDocument/signatureHelp" => features::signature(&mut self.project, &path, at),
            "textDocument/rename" => {
                let new = params.get("newName").str().unwrap_or("");
                features::rename(&mut self.project, &path, at, new).map_err(|e| (REFUSED, e))?
            }
            // the main file of a program that can be run
            "tachyon/main" => {
                let mains = self.project.roots(&path);
                let runs = |m: &PathBuf, p: &mut Project| p.check(m).is_some_and(|c| c.has_main());
                match mains.iter().find(|m| runs(m, &mut self.project)).or(mains.first()) {
                    Some(m) => obj([("uri", to_uri(m).into())]),
                    None => Json::Null,
                }
            }
            "textDocument/references" => {
                let declared = params.at("context.includeDeclaration").bool().unwrap_or(true);
                let mut all = BTreeMap::new();
                for main in self.project.roots(&path) {
                    let Some(c) = self.project.check(&main) else { continue };
                    let Some(file) = c.file(&path) else { continue };
                    let files = &c.analysis.file;
                    for sp in features::places(&c.index, files.files[file].utf16_offset(at.0, at.1), declared) {
                        let place = features::location(files, sp);
                        all.insert(place.to_string(), place);
                    }
                }
                all.into_values().collect::<Vec<_>>().into()
            }
            _ => self.about(method, params, &path, at)?,
        };
        Ok(self.local(answer))
    }

    /// Questions about one program that the file is a part of.
    fn about(&mut self, method: &str, params: &Json, path: &Path, at: (usize, usize)) -> Reply {
        let main = self.project.roots(path).remove(0);
        let failed = || (-32603, "the compiler failed on this program".to_string());
        let c = self.project.check(&main).ok_or_else(failed)?;
        let Some(file) = c.file(path) else { return Ok(Json::Null) };
        let f = &c.analysis.file.files[file];
        let pos = f.utf16_offset(at.0, at.1);
        Ok(match method {
            "textDocument/hover" => features::hover(c, file, pos),
            "textDocument/definition" => features::definition(c, pos),
            "textDocument/semanticTokens/full" => features::tokens(c, file),
            "textDocument/documentHighlight" => {
                let here = features::places(&c.index, pos, true).into_iter().filter(|sp| f.contains(sp.lo));
                here.map(|sp| obj([("range", features::range_in(f, sp))])).collect::<Vec<_>>().into()
            }
            "textDocument/prepareRename" => match features::renamable(&c.analysis.file, &c.index, pos) {
                Ok((sp, name)) => obj([("range", features::range_in(f, sp)), ("placeholder", name.into())]),
                Err(why) => return Err((REFUSED, why)),
            },
            "textDocument/inlayHint" => {
                let edge = |k: &str| {
                    let p = params.get("range").get(k);
                    let n = |k: &str| p.get(k).num().unwrap_or(0.0) as usize;
                    f.utf16_offset(n("line"), n("character"))
                };
                features::hints(c, file, Span { lo: edge("start"), hi: edge("end") })
            }
            "textDocument/codeLens" => features::lenses(c, file, main == path, &mut self.costs),
            "textDocument/codeAction" => {
                let edge = |k: &str| {
                    let p = params.get("range").get(k);
                    let n = |k: &str| p.get(k).num().unwrap_or(0.0) as usize;
                    f.utf16_offset(n("line"), n("character"))
                };
                let (lo, hi) = (edge("start"), edge("end"));
                let mut out = Vec::new();
                for d in &c.analysis.diags.items {
                    if !f.contains(d.span.lo) || d.span.hi < lo || hi < d.span.lo {
                        continue;
                    }
                    for (title, sp, text) in features::fixes(&c.analysis, &c.index, d) {
                        let g = c.analysis.file.file_of(sp.lo);
                        let edit = obj([("range", features::range_in(g, sp)), ("newText", text.into())]);
                        let changes = Json::Obj(vec![(to_uri(Path::new(&g.name)), vec![edit].into())]);
                        out.push(obj([
                            ("title", title.into()),
                            ("kind", "quickfix".into()),
                            ("isPreferred", true.into()),
                            ("diagnostics", vec![features::problem(&c.analysis.file, d)].into()),
                            ("edit", obj([("changes", changes)])),
                        ]));
                    }
                }
                out.into()
            }
            "tachyon/emitC" | "tachyon/report" => {
                let Some(p) = &c.analysis.program else {
                    let n = c.analysis.diags.error_count();
                    let text = format!("this program has {} error{}", n, if n == 1 { "" } else { "s" });
                    return Err((REFUSED, text));
                };
                if method == "tachyon/emitC" {
                    codegen::generate(p, &CodegenOptions::default()).into()
                } else {
                    let stack = c.analysis.rt.as_ref().map(|rt| crate::realtime::report(p, rt)).unwrap_or_default();
                    let time = c.analysis.wcet.as_ref().map(|w| crate::wcet::report(p, w)).unwrap_or_default();
                    format!("{}\n{}", stack, time).into()
                }
            }
            _ => return Err((-32601, format!("unknown request `{}`", method))),
        })
    }

    fn initialize(&mut self, params: &Json) -> Json {
        let folders = params.get("workspaceFolders").items().iter().filter_map(|f| f.get("uri").str());
        self.project.folders = folders.map(to_path).collect();
        if let (true, Some(root)) = (self.project.folders.is_empty(), params.get("rootUri").str()) {
            self.project.folders.push(to_path(root));
        }
        self.snippets =
            params.at("capabilities.textDocument.completion.completionItem.snippetSupport").bool().unwrap_or(false);
        self.configure(params.get("initializationOptions"));
        let triggers = |list: &[&str]| Json::Arr(list.iter().map(|s| (*s).into()).collect());
        let capabilities = obj([
            ("textDocumentSync", obj([("openClose", true.into()), ("change", 1.into()), ("save", true.into())])),
            ("hoverProvider", true.into()),
            ("definitionProvider", true.into()),
            ("referencesProvider", true.into()),
            ("documentHighlightProvider", true.into()),
            ("documentSymbolProvider", true.into()),
            ("workspaceSymbolProvider", true.into()),
            ("codeActionProvider", obj([("codeActionKinds", triggers(&["quickfix"]))])),
            ("codeLensProvider", obj([("resolveProvider", false.into())])),
            ("inlayHintProvider", true.into()),
            (
                "semanticTokensProvider",
                obj([
                    (
                        "legend",
                        obj([
                            ("tokenTypes", triggers(features::TOKEN_TYPES)),
                            ("tokenModifiers", triggers(features::TOKEN_MODIFIERS)),
                        ]),
                    ),
                    ("full", true.into()),
                ]),
            ),
            ("renameProvider", obj([("prepareProvider", true.into())])),
            (
                "completionProvider",
                obj([
                    ("triggerCharacters", triggers(&[".", ":", "[", "@", ">"])),
                    ("completionItem", obj([("labelDetailsSupport", true.into())])),
                ]),
            ),
            ("signatureHelpProvider", obj([("triggerCharacters", triggers(&["(", ","]))])),
            (
                "workspace",
                obj([("workspaceFolders", obj([("supported", true.into()), ("changeNotifications", true.into())]))]),
            ),
        ]);
        let info = obj([("name", "tyc".into()), ("version", env!("CARGO_PKG_VERSION").into())]);
        obj([("capabilities", capabilities), ("serverInfo", info)])
    }

    /// The programs that the open files are parts of.
    fn mains(&mut self) -> BTreeSet<PathBuf> {
        let open = self.project.open_files();
        open.iter().flat_map(|p| self.project.roots(p)).collect()
    }

    /// Send the problems of all programs with open files, where they changed.
    pub fn publish(&mut self) -> Vec<Json> {
        self.changed = false;
        let mains = self.mains();
        let mut now: BTreeMap<PathBuf, Vec<Json>> = BTreeMap::new();
        for p in self.project.open_files() {
            now.insert(p, Vec::new());
        }
        let mut out = Vec::new();
        for main in &mains {
            if let Some(p) = self.project.packages(main).problem {
                let at = |c: usize| obj([("line", p.line.saturating_sub(1).into()), ("character", c.into())]);
                let d = obj([
                    ("range", obj([("start", at(0)), ("end", at(999))])),
                    ("severity", 1.into()),
                    ("source", "tachyon".into()),
                    ("message", p.text.into()),
                ]);
                let list = now.entry(p.file).or_default();
                if !list.contains(&d) {
                    list.push(d);
                }
            }
            let Some(c) = self.project.check(main) else {
                let text = format!("the compiler failed on `{}`; please report this", main.display());
                out.push(notification("window/logMessage", obj([("type", 1.into()), ("message", text.into())])));
                continue;
            };
            for d in &c.analysis.diags.items {
                let file = &c.analysis.file.file_of(d.span.lo).name;
                let list = now.entry(PathBuf::from(file)).or_default();
                let p = features::problem(&c.analysis.file, d);
                // the same in several programs
                if !list.contains(&p) {
                    list.push(p);
                }
            }
        }
        self.project.keep(&mains);
        for gone in self.sent.keys() {
            now.entry(gone.clone()).or_default();
        }
        let mut sent = BTreeMap::new();
        for (path, list) in now {
            let empty = list.is_empty();
            let params = obj([("uri", to_uri(&path).into()), ("diagnostics", list.into())]);
            let params = self.local(params);
            let text = params.to_string();
            if self.sent.get(&path) != Some(&text) {
                out.push(notification("textDocument/publishDiagnostics", params));
            }
            if !empty || self.project.is_open(&path) {
                sent.insert(path, text);
            }
        }
        self.sent = sent;
        out
    }
}

/// Where a position is in a text, for tests.
pub fn position(text: &str, offset: usize) -> (usize, usize) {
    SourceFile::new("", text).utf16_position(offset as u32)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn addresses() {
        for (uri, path) in [
            ("file:///home/a/b.ty", "/home/a/b.ty"),
            ("file:///a%20b/%C3%A4.ty", "/a b/ä.ty"),
            ("file:///c%3A/x/y.ty", "c:/x/y.ty"),
            ("untitled:Untitled-1", "untitled:Untitled-1"),
        ] {
            assert_eq!(to_path(uri), PathBuf::from(path));
            assert_eq!(to_uri(Path::new(path)), uri);
        }
        assert_eq!(to_path("file://host/a%2"), PathBuf::from("/a%2"));
        assert_eq!(to_path("file:///c:/x.ty"), PathBuf::from("c:/x.ty"));
    }

    #[test]
    fn framing() {
        let mut input: &[u8] =
            b"Content-Length: 8\r\nContent-Type: x\r\n\r\n{\"a\":1}\ncontent-length: 3\r\n\r\nxxxContent-Length: 9\r\n\r\n{";
        assert_eq!(read(&mut input).unwrap().unwrap().get("a").num(), Some(1.0));
        assert_eq!(read(&mut input).unwrap(), Some(Json::Null));
        assert!(read(&mut input).is_err());
        assert_eq!(read(&mut &b""[..]).unwrap(), None);
    }
}
