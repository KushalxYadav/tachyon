//! The language server: what an editor is told about a program.

use std::collections::{BTreeMap, HashMap};
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use tachyon::codegen::{generate, CodegenOptions};
use tachyon::diag::{Diags, SourceFile};
use tachyon::driver::{analyze_and_index, Loader, Options};
use tachyon::lexer::{lex_at, Tok};
use tachyon::lsp::json::{obj, Json};
use tachyon::lsp::{position, to_path, to_uri, Server};

struct Lcg(u64);
impl Lcg {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((self.0 >> 33) % n as u64) as usize
    }
}

/// An editor with some files open.
struct Client {
    s: Server,
    files: BTreeMap<String, String>,
    problems: BTreeMap<String, Json>,
    next: usize,
}

fn point(text: &str, offset: usize) -> Json {
    let (l, c) = position(text, offset);
    obj([("line", l.into()), ("character", c.into())])
}

fn offset(text: &str, p: &Json) -> usize {
    let n = |k: &str| p.get(k).num().unwrap() as usize;
    SourceFile::new("", text).utf16_offset(n("line"), n("character")) as usize
}

impl Client {
    fn new() -> Client {
        Client::with(Json::Null)
    }

    fn with(settings: Json) -> Client {
        let mut c = Client { s: Server::default(), files: BTreeMap::new(), problems: BTreeMap::new(), next: 0 };
        let item = obj([("completionItem", obj([("snippetSupport", true.into())]))]);
        let own = obj([("textDocument", obj([("completion", item)]))]);
        let a = c.ask("initialize", obj([("capabilities", own), ("initializationOptions", settings)]));
        assert_eq!(a.unwrap().at("serverInfo.name").str(), Some("tyc"));
        c.tell("initialized", obj([]));
        c
    }

    fn send(&mut self, m: Json) -> Vec<Json> {
        // what is sent must also survive as text
        let m = Json::parse(&m.to_string()).unwrap();
        self.s.handle(&m)
    }

    fn tell(&mut self, method: &str, params: Json) {
        let m = obj([("jsonrpc", "2.0".into()), ("method", method.into()), ("params", params)]);
        assert!(self.send(m).is_empty());
    }

    fn ask(&mut self, method: &str, params: Json) -> Result<Json, String> {
        self.next += 1;
        let id = Json::from(self.next);
        let m = obj([("jsonrpc", "2.0".into()), ("id", id.clone()), ("method", method.into()), ("params", params)]);
        let mut a = self.send(m);
        assert_eq!(a.len(), 1);
        let a = a.remove(0);
        assert_eq!(a.get("id"), &id);
        assert_eq!(Json::parse(&a.to_string()).as_ref(), Some(&a));
        match a.at("error.message").str() {
            Some(e) => Err(e.to_string()),
            None => Ok(a.get("result").clone()),
        }
    }

    fn open(&mut self, uri: &str, text: &str) {
        let doc =
            obj([("uri", uri.into()), ("languageId", "tachyon".into()), ("version", 1.into()), ("text", text.into())]);
        self.tell("textDocument/didOpen", obj([("textDocument", doc)]));
        self.files.insert(uri.into(), text.into());
    }

    fn change(&mut self, uri: &str, text: &str) {
        let doc = obj([("uri", uri.into()), ("version", 2.into())]);
        let changes = vec![obj([("text", text.into())])];
        self.tell("textDocument/didChange", obj([("textDocument", doc), ("contentChanges", changes.into())]));
        self.files.insert(uri.into(), text.into());
    }

    fn at(&mut self, method: &str, uri: &str, i: usize, more: Vec<(&str, Json)>) -> Result<Json, String> {
        let p = point(&self.files[uri], i);
        let mut params = vec![("textDocument", obj([("uri", uri.into())])), ("position", p)];
        params.extend(more);
        self.ask(method, Json::Obj(params.into_iter().map(|(k, v)| (k.to_string(), v)).collect()))
    }

    /// The problems of all files, as `line:code`.
    fn check(&mut self, uri: &str) -> Vec<String> {
        for m in self.s.publish() {
            let p = m.get("params");
            assert_eq!(m.get("method").str(), Some("textDocument/publishDiagnostics"), "{}", m);
            self.problems.insert(p.get("uri").str().unwrap().into(), p.get("diagnostics").clone());
        }
        let list = self.problems.get(uri).map(|p| p.items().to_vec()).unwrap_or_default();
        list.iter()
            .map(|d| format!("{}:{}", d.at("range.start.line").num().unwrap() + 1.0, d.get("code").str().unwrap()))
            .collect()
    }

    fn range(&self, uri: &str, r: &Json) -> (usize, usize) {
        let t = &self.files[uri];
        (offset(t, r.get("start")), offset(t, r.get("end")))
    }

    /// The text that a range covers.
    fn text(&self, uri: &str, r: &Json) -> &str {
        let (a, b) = self.range(uri, r);
        &self.files[uri][a..b]
    }
}

/// The sources that are correct programs.
fn programs() -> Vec<PathBuf> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut out = vec![root.join("examples/drone/main.ty")];
    for dir in ["tests/run", "examples"] {
        out.extend(std::fs::read_dir(root.join(dir)).unwrap().map(|e| e.unwrap().path()));
    }
    out.retain(|p| p.extension().is_some_and(|e| e == "ty"));
    out.sort();
    out
}

fn read(path: &Path) -> String {
    std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{}: {}", path.display(), e))
}

fn folder(path: &Path) -> Loader {
    Loader::Dir(path.parent().unwrap().to_path_buf())
}

/// Removes `«0»`, `«1»`, .. from a text and returns where they were.
fn marked(text: &str) -> (String, HashMap<usize, usize>) {
    let mut out = String::new();
    let mut at = HashMap::new();
    for (i, part) in text.split('«').enumerate() {
        if i == 0 {
            out.push_str(part);
            continue;
        }
        let (n, rest) = part.split_once('»').unwrap();
        at.insert(n.parse().unwrap(), out.len());
        out.push_str(rest);
    }
    (out, at)
}

const FILE: &str = "file:///w/main.ty";

fn labels(v: &Json) -> Vec<&str> {
    v.items().iter().map(|i| i.get("label").str().unwrap()).collect()
}

// ==================================================================== every name
/// Every identifier in every correct program is either known or built in.
#[test]
fn every_name_is_known() {
    let builtin = "i8 i16 i32 i64 u8 u16 u32 u64 f32 f64 bool Array RingBuf Option Result Num Signed Int Float abs min max \
                   clamp sqrt sin cos tan atan2 print println trace Some None Ok Err to value len get set push capacity \
                   is_empty is_full latest average clear is_some is_none is_ok is_err unwrap_or new realtime stack_max \
                   wcet_max task isr rate priority trait where state terminal initial";
    let builtin: Vec<&str> = builtin.split_whitespace().collect();
    let mut known = 0;
    for path in programs() {
        let (a, ix) = analyze_and_index(&path.display().to_string(), &read(&path), &folder(&path), &Options::default());
        assert!(a.ok());
        for f in &a.file.files {
            for t in lex_at(&f.text, f.base, &mut Diags::new()) {
                let Tok::Ident(name) = &t.tok else { continue };
                let found = ix.name_at(t.span.lo).filter(|n| n.0 == t.span);
                let unit = ix.unit_at(t.span.lo).filter(|u| u.0 == t.span);
                let import = ix.imports.iter().any(|(sp, _)| sp.lo <= t.span.lo && t.span.hi <= sp.hi);
                let ok = name == "_" || found.is_some() || unit.is_some() || import || builtin.contains(&name.as_str());
                assert!(ok, "{}:{:?}: `{}` is not known", f.name, f.line_col(t.span.lo), name);
                if let Some((_, def)) = found {
                    let d = ix.defs.get(&def).unwrap_or_else(|| panic!("{}: no declaration of `{}`", f.name, name));
                    // `Self` stands for its type
                    assert!(d.name == *name || name == "Self", "{}: `{}` is not `{}`", f.name, name, d.name);
                    known += 1;
                }
            }
        }
    }
    assert!(known > 4000, "{}", known);
}

/// A correct program stays correct if a name is changed everywhere, and gives
/// the same C code but for the names in it.
#[test]
fn renamed_programs_are_the_same() {
    let mut r = Lcg(7);
    let mut done = 0;
    for path in programs() {
        let (a, ix) = analyze_and_index(&path.display().to_string(), &read(&path), &folder(&path), &Options::default());
        let mut c = Client::new();
        for f in &a.file.files {
            c.open(&to_uri(Path::new(&f.name)), &f.text);
        }
        let old_c = generate(a.program.as_ref().unwrap(), &CodegenOptions::default());
        let defs: Vec<_> = ix.defs.iter().collect();
        for _ in 0..defs.len().min(8) {
            let (at, d) = defs[r.below(defs.len())];
            let f = a.file.file_of(at.lo);
            let uri = to_uri(Path::new(&f.name));
            // from the declaration or any other place
            let places = ix.places(&ix.family(*at));
            let here = places[r.below(places.len())];
            let g = a.file.file_of(here.lo);
            let new = if d.name.starts_with(char::is_uppercase) { "Zq9" } else { "zq9" };
            let from = to_uri(Path::new(&g.name));
            let edit = c.at("textDocument/rename", &from, (here.lo - g.base) as usize, vec![("newName", new.into())]);
            let edit = match edit {
                Ok(e) => e,
                Err(why) => {
                    let fixed = ["this is the name of", "this word is fixed", "the program starts at"];
                    assert!(fixed.iter().any(|x| why.starts_with(x)), "{}: `{}`: {}", uri, d.name, why);
                    continue;
                }
            };
            let Json::Obj(changes) = edit.get("changes") else { panic!("{}", edit) };
            let mut texts = c.files.clone();
            for (file, edits) in changes {
                let mut places: Vec<(usize, usize)> =
                    edits.items().iter().map(|e| c.range(file, e.get("range"))).collect();
                places.sort();
                for (lo, hi) in places.into_iter().rev() {
                    let t = texts.get_mut(file).unwrap();
                    assert_eq!(t[lo..hi], d.name);
                    t.replace_range(lo..hi, new);
                }
            }
            let dir = path.parent().unwrap();
            let map = texts.iter().map(|(u, t)| (to_path(u), t.clone())).collect();
            let main = &texts[&to_uri(&path)];
            let load = Loader::Open(dir.to_path_buf(), map);
            let (b, _) = analyze_and_index(&path.display().to_string(), main, &load, &Options::default());
            assert!(b.ok(), "{}: `{}`\n{}", path.display(), d.name, b.file.render_all(&b.diags));
            let new_c = generate(b.program.as_ref().unwrap(), &CodegenOptions::default());
            // a name in C also depends on which others there are
            let plain = |s: &str| s.replace(|c: char| c.is_ascii_alphanumeric() || c == '_', "");
            for (x, y) in new_c.lines().zip(old_c.lines()) {
                assert_eq!(plain(x), plain(y), "{}: `{}`", path.display(), d.name);
            }
            done += 1;
        }
    }
    assert!(done > 200, "{}", done);
}

/// Without a name, or without the rest of the line, the name is suggested.
#[test]
fn a_missing_name_is_suggested() {
    let mut r = Lcg(1);
    let (mut all, mut gone, mut cut) = (0, 0, 0);
    for path in programs() {
        let text = read(&path);
        let (a, ix) = analyze_and_index(&path.display().to_string(), &text, &folder(&path), &Options::default());
        let uses: Vec<_> = ix.uses.keys().filter(|sp| a.file.files[0].contains(sp.lo)).collect();
        let uri = to_uri(&path);
        let mut c = Client::new();
        for _ in 0..uses.len().min(10) {
            let sp = uses[r.below(uses.len())];
            let (lo, hi) = (sp.lo as usize, sp.hi as usize);
            let name = &text[lo..hi];
            let end = text[hi..].find('\n').map_or(text.len(), |k| hi + k);
            all += 1;
            for (to, count) in [(hi, &mut gone), (end, &mut cut)] {
                c.open(&uri, &format!("{}{}", &text[..lo], &text[to..]));
                let v = c.at("textDocument/completion", &uri, lo, vec![]).unwrap();
                *count += usize::from(labels(&v).iter().any(|l| l.split("::").any(|x| x == name)));
            }
        }
    }
    println!("{} places: {} suggested without the name, {} without the rest of the line", all, gone, cut);
    assert!(all > 300 && gone * 100 >= all * 97 && cut * 100 >= all * 88, "{} {} {}", all, gone, cut);
}

// ==================================================================== one program
const SENSORS: &str = "\
// A sketch of a controller.

/// Measures something in `U`.
trait Sensor<[U]> {
    /// A raw value.
    @realtime
    fn read(mut self) -> f32[U];
}

struct Lidar {
    height: f32[m], // above ground
    count: i32,
}

impl Sensor<[m]> for «10»Lidar {
    @realtime
    fn «11»read(mut self) -> f32[m] { self.«12»count += 1; return self.height; }
}

enum Mode { Slow, Fast }

fsm Door initial(Shut) {
    state Shut -> Open;
    state Open -> Shut;
}

const LIMIT: f32[N] = 25.0[N];

/// Thrust towards the target.
@realtime
@stack_max(1024)
fn hold<S: Sensor<[m]>>(mut s: S, target: f32[m]) -> f32[N] {
    let «20»off = target - s.«21»read();
    return min(off «22»* 2.0[N/«23»m], «24»LIMIT);
}

@test fn climbs() { let mut l = Lidar { height: 1.0[m], count: 0 }; assert(hold(mut l, 2.0[m]) == 2.0[N]); }

fn main() {
    let mut lidar = Lidar { height: 9.0[m], count: 0 };
    let mode = Mode::«31»Fast;
    let mut door = Door::new();
    door -> «32»Open;
    let thrust = «30»hold(mut lidar, 10.0[m]);
    println(\"{} {}\", thrust.«33»to[«34»N](), lidar.count);
}
";

fn sensors() -> (Client, HashMap<usize, usize>) {
    let (text, at) = marked(SENSORS);
    let mut c = Client::with(obj([("cpuMhz", 100.into())]));
    c.open(FILE, &text);
    assert!(c.check(FILE).is_empty(), "{:?}", c.problems);
    (c, at)
}

#[test]
fn hover_shows_types_units_and_costs() {
    let (mut c, at) = sensors();
    let mut hover = |i: usize| {
        let v = c.at("textDocument/hover", FILE, at[&i], vec![]).unwrap();
        v.at("contents.value").str().unwrap_or("").to_string()
    };
    assert_eq!(hover(20), "```tachyon\nlet off: f32[m]\n```");
    assert_eq!(hover(22), "```tachyon\nf32[N]\n```");
    assert!(hover(23).starts_with("**metre**"));
    assert!(hover(34).contains("`1 N` = `kg*m*s^-2`"));
    assert!(hover(24).contains("const LIMIT: f32[N] = 25.0[N];"));
    let read = hover(21);
    assert!(read.contains("@realtime\nfn read(mut self) -> f32[U]") && read.contains("A raw value."), "{}", read);
    let count = hover(12);
    assert!(count.contains("count: i32\n") && count.contains("Field of `Lidar`"), "{}", count);
    let hold = hover(30);
    assert!(hold.contains("fn hold<S: Sensor<[m]>>(mut s: S, target: f32[m]) -> f32[N]\n"), "{}", hold);
    assert!(hold.contains("Thrust towards the target.\n\n---\nAt worst"), "{}", hold);
    assert!(hold.contains(" B of stack, ") && hold.contains(" cycles, ") && hold.contains(" µs"), "{}", hold);
    assert!(hover(31).contains("Mode::Fast"));
    assert!(hover(32).contains("state Open -> Shut;"));
    assert!(hover(33).contains("x.to[unit]()"));
    let height = c.files[FILE].find("height: f32").unwrap();
    let v = c.at("textDocument/hover", FILE, height, vec![]).unwrap();
    assert!(v.at("contents.value").str().unwrap().contains("above ground"), "{}", v);
}

#[test]
fn names_lead_to_their_declarations() {
    let (mut c, at) = sensors();
    let mut go = |i: usize| {
        let v = c.at("textDocument/definition", FILE, at[&i], vec![]).unwrap();
        let line = |v: &Json| v.at("range.start.line").num().unwrap() as usize;
        match &v {
            Json::Arr(xs) => xs.iter().map(line).collect(),
            Json::Null => vec![],
            v => vec![line(v)],
        }
    };
    let line = |s: &str| SENSORS.split(s).next().unwrap().matches('\n').count();
    assert_eq!(go(10), [line("struct Lidar")]);
    assert_eq!(go(21), [line("fn read(mut self) -> f32[U]")]);
    // from what implements it to the trait
    assert_eq!(go(11), [line("fn read(mut self) -> f32[U]")]);
    assert_eq!(go(12), [line("    count")]);
    assert_eq!(go(30), [line("fn hold")]);
    assert_eq!(go(31), [line("enum Mode")]);
    assert_eq!(go(32), [line("state Open ->")]);
    assert_eq!(go(33), [0; 0]);
    let refs = |c: &mut Client, declared: bool| {
        let context = obj([("includeDeclaration", declared.into())]);
        let v = c.at("textDocument/references", FILE, at[&21], vec![("context", context)]).unwrap();
        assert!(v.items().iter().all(|p| c.text(FILE, p.get("range")) == "read"));
        v.items().len()
    };
    assert_eq!((refs(&mut c, true), refs(&mut c, false)), (3, 1));
    let v = c.at("textDocument/documentHighlight", FILE, at[&12], vec![]).unwrap();
    assert_eq!(v.items().len(), 5);
    let v = c.ask("workspace/symbol", obj([("query", "read".into())])).unwrap();
    assert_eq!(v.items().len(), 2);
}

#[test]
fn hints_lenses_and_colours() {
    let (mut c, _) = sensors();
    let doc = || obj([("uri", FILE.into())]);
    let all = obj([("start", point("", 0)), ("end", obj([("line", 999.into()), ("character", 0.into())]))]);
    let v = c.ask("textDocument/inlayHint", obj([("textDocument", doc()), ("range", all)])).unwrap();
    assert_eq!(labels(&v), [": f32[m]", ": Mode", ": Door", ": f32[N]"]);
    let v = c.ask("textDocument/codeLens", obj([("textDocument", doc())])).unwrap();
    let titles: Vec<&str> = v.items().iter().map(|l| l.at("command.title").str().unwrap()).collect();
    assert_eq!(titles.len(), 4, "{:?}", titles);
    assert!(titles[0].contains("B of stack") && titles[1].contains("µs"), "{:?}", titles);
    assert_eq!(titles[2..], ["▶ Run Test", "▶ Run"]);
    assert_eq!(v.items()[2].at("command.arguments").items()[1].str(), Some("climbs"));
    // an error leaves them where they are
    let broken = c.files[FILE].replace("25.0[N]", "25.0[m]");
    c.change(FILE, &broken);
    let v = c.ask("textDocument/codeLens", obj([("textDocument", doc())])).unwrap();
    let now: Vec<&str> = v.items().iter().map(|l| l.at("command.title").str().unwrap()).collect();
    assert_eq!(
        now,
        [
            &format!("{} · before the error", titles[0]),
            &format!("{} · before the error", titles[1]),
            "▶ Run Test",
            "▶ Run"
        ]
    );
    c.change(FILE, &broken.replace("25.0[m]", "25.0[N]"));
    // every coloured piece of text is one whole word
    let v = c.ask("textDocument/semanticTokens/full", obj([("textDocument", doc())])).unwrap();
    let data: Vec<usize> = v.get("data").items().iter().map(|n| n.num().unwrap() as usize).collect();
    let (mut line, mut col) = (0, 0);
    let mut words = Vec::new();
    for t in data.chunks(5) {
        (line, col) = (line + t[0], if t[0] == 0 { col + t[1] } else { t[1] });
        let text = c.files[FILE].lines().nth(line).unwrap();
        words.push((&text[col..col + t[2]], t[3]));
    }
    for w in [("Sensor", 5), ("Lidar", 3), ("count", 7), ("Fast", 8), ("hold", 1), ("target", 9), ("S", 10), ("N", 11)]
    {
        assert!(words.contains(&w), "{:?} in {:?}", w, words);
    }
    assert!(words.iter().all(|(w, _)| w.chars().all(|c| c.is_alphanumeric() || c == '_') && *w != "self"));
    let v = c.ask("textDocument/documentSymbol", obj([("textDocument", doc())])).unwrap();
    let names: Vec<&str> = v.items().iter().map(|s| s.get("name").str().unwrap()).collect();
    assert_eq!(names, ["Sensor", "Lidar", "impl Sensor for Lidar", "Mode", "Door", "LIMIT", "hold", "climbs", "main"]);
    assert_eq!(v.items()[4].get("children").items()[0].get("detail").str(), Some("-> Open"));
}

#[test]
fn reports_and_c_code() {
    let (mut c, _) = sensors();
    let doc = || obj([("textDocument", obj([("uri", FILE.into())]))]);
    let v = c.ask("tachyon/emitC", doc()).unwrap();
    assert!(v.str().unwrap().contains("int main(void)"));
    let v = c.ask("tachyon/report", doc()).unwrap();
    let text = v.str().unwrap();
    assert!(text.contains("stack report") && text.contains("wcet report") && text.contains("hold<Lidar>"), "{}", text);
    c.change(FILE, "fn main() { x; }");
    assert_eq!(c.ask("tachyon/emitC", doc()), Err("this program has 1 error".into()));
}

// ==================================================================== while typing
/// What is suggested at `«0»`.
fn suggest(text: &str) -> Vec<String> {
    let (text, at) = marked(text);
    let mut c = Client::new();
    c.open(FILE, &text);
    let v = c.at("textDocument/completion", FILE, at[&0], vec![]).unwrap();
    labels(&v).into_iter().map(str::to_string).collect()
}

#[test]
fn suggestions_fit_the_place() {
    let has = |text: &str, wanted: &str, unwanted: &str| {
        let found = suggest(text);
        for w in wanted.split_whitespace() {
            assert!(found.iter().any(|f| f == w), "no `{}` for {}\n{:?}", w, text, found);
        }
        for w in unwanted.split_whitespace() {
            assert!(!found.iter().any(|f| f == w), "`{}` for {}\n{:?}", w, text, found);
        }
    };
    let p = "struct P { x: f32[m], n: i32 }\nimpl P { fn new() -> P { return P { x: 1.0[m], n: 1 }; } fn len2(self) -> i32 { return 1; } }\n\
             enum E { A, B }\nfsm F initial(S) { state S -> T; state T -> S; }\n\
             trait Tr { fn go(self); }\nimpl Tr for P { fn go(self) {} }\nconst K: i32 = 3;\n";
    let main = |body: &str| format!("{}fn f(p: P, mut m: F, e: E, xs: Array<f32, 4>) -> i32 {{\n    {}\n}}\n", p, body);
    has(&main("p.«0»"), "x n len2 go", "new to K f");
    has(&main("p.x.«0»"), "to value", "x len");
    has(&main("let y = p.«0»;"), "x n len2 go", "new");
    has(&main("xs.g«0»"), "get set len", "push");
    has(&main("P::«0»"), "new len2 go", "x K");
    has(&main("let y = E::«0»"), "A B", "S new");
    has(&main("m -> «0»;"), "S T", "A");
    has(&main("F::«0»"), "new S T", "");
    has(&main("match e { «0» }"), "E::A E::B", "F::S");
    has(&main("match m { F::S => 1, «0» }"), "F::S F::T", "E::A");
    has(&main("let y: «0»"), "f32 Array P E F", "Tr K p");
    has(&main("let y: f32[«0»]"), "m s kg rpm", "f32 p");
    has(&main("let y = 1.0[«0»"), "m s kg rpm", "f32 p");
    has(&main("let y = P { x: 1.0[m], «0» };"), "n", "x p");
    has(&main("«0»"), "let if match p m K f sqrt P", "@realtime");
    has(&main("let y = 1 + «0»"), "p K sqrt match", "let while");
    has(&main("let «0»"), "", "p K");
    has(&main("let y = 1«0»"), "", "p K");
    has(&main("// p.«0»"), "", "x p");
    has(&main("println(\"p.«0»\", 1);"), "", "x p");
    has(&format!("{}@«0»", p), "realtime stack_max task isr", "fn");
    has(&format!("{}\n«0»", p), "fn struct fsm trait impl", "let P");
    has(&format!("{}fn g<T: «0»>(t: T) {{}}", p), "Tr Num Float", "P K");
    has(&format!("{}fn g<T: Tr>(t: T) {{ t.«0» }}", p), "go", "x len2");
    has(&format!("{}fn g<T: Float, [U], const N>(t: Array<T, «0»>) {{ }}", p), "N K", "T U");
    has(&format!("{}fn g<T: Float[1], [U], const N>(t: T[«0»]) {{ }}", p), "U m", "T K2");
    has(&format!("{}impl «0»", p), "P E F Tr", "K");
    has(&format!("{}impl Tr for «0»", p), "P E F", "Tr K");
    has(&format!("{}impl P {{ «0» }}", p), "fn", "let");
    has("fsm D initial(«0») { state A -> B; state B -> A; }", "A B", "state");
    has("fsm D initial(A) { state A -> «0»; state B -> A; }", "A B", "state");
    has("fsm D initial(A) { state A -> B; «0» }", "state", "A");
    has(&format!("{}fn g(mut d: F) where d in «0» {{ }}", p), "S T", "d");
}

#[test]
fn a_call_shows_its_signature() {
    let ask = |body: &str| {
        let (text, at) = marked(&format!(
            "struct P {{ x: i32 }}\nimpl P {{\n    /// Adds.\n    fn add(mut self, a: i32, b: f32[m]) -> i32 {{ return 1; }}\n}}\n\
             fn zero<T, [U]>(x: Array<T, 3>, y: f32[U]) {{}}\nfn f(mut p: P) {{ {} }}\n",
            body
        ));
        let mut c = Client::new();
        c.open(FILE, &text);
        let v = c.at("textDocument/signatureHelp", FILE, at[&0], vec![]).unwrap();
        if v.is_null() {
            return String::new();
        }
        let s = &v.get("signatures").items()[0];
        let n = v.get("activeParameter").num().unwrap() as usize;
        let label = s.get("label").str().unwrap();
        let range = s.get("parameters").items().get(n).map(|p| {
            let edge = |i: usize| p.get("label").items()[i].num().unwrap() as usize;
            &label[edge(0)..edge(1)]
        });
        format!("{} | {}", label, range.unwrap_or("-"))
    };
    let add = "fn add(mut self, a: i32, b: f32[m]) -> i32";
    assert_eq!(ask("p.add(«0»"), format!("{} | a: i32", add));
    assert_eq!(ask("p.add(«0»);"), format!("{} | a: i32", add));
    assert_eq!(ask("p.add(1, «0»)"), format!("{} | b: f32[m]", add));
    assert_eq!(ask("p.add([1, 2][0], «0»)"), format!("{} | b: f32[m]", add));
    assert_eq!(ask("p.add(p.add(1, 2.0[m]), «0»"), format!("{} | b: f32[m]", add));
    assert_eq!(ask("P::add(mut p, «0»"), format!("{} | a: i32", add));
    assert_eq!(ask("let y = clamp(1.0, «0»);"), "clamp(x, lo, hi) | lo");
    assert_eq!(ask("zero([1, 2, 3], «0»);"), "fn zero<T, [U]>(x: Array<T, 3>, y: f32[U]) | y: f32[U]");
    assert_eq!(ask("p.add(1, 2.0[m]); «0»"), "");
    assert_eq!(ask("«0»"), "");
}

#[test]
fn fixes_solve_the_problem() {
    let fix = |text: &str, code: &str| {
        let mut c = Client::new();
        c.open(FILE, text);
        let before = c.check(FILE);
        assert!(before.iter().any(|p| p.ends_with(code)), "{:?}\n{}", before, text);
        let end = point(text, text.len());
        let range = obj([("start", point("", 0)), ("end", end)]);
        let v =
            c.ask("textDocument/codeAction", obj([("textDocument", obj([("uri", FILE.into())])), ("range", range)]));
        let v = v.unwrap();
        let edit = &v.items().first().unwrap_or_else(|| panic!("no fix for {}\n{}", code, text)).get("edit").clone();
        let e = &edit.get("changes").get(FILE).items()[0];
        let (lo, hi) = c.range(FILE, e.get("range"));
        let new = format!("{}{}{}", &text[..lo], e.get("newText").str().unwrap(), &text[hi..]);
        c.change(FILE, &new);
        assert_eq!(c.check(FILE), [""; 0], "\n{}", new);
        new
    };
    fix("fn main() { let height = 1; println(\"{}\", heigt); }", "E1001");
    fix("enum Mode { Fast, Slow }\nfn main() { let m = Mode::Fas; }", "E1001");
    fix("fn compute() {}\nfn main() { compue(); }", "E1001");
    fix("struct P { x: i32 }\nimpl P { fn new() -> P { return P { x: 1 }; } }\nfn main() { P::ne(); }", "E1001");
    fix("fn main() { let x: f64[deg] = 1.0[deh]; }", "E1005");
    fix("struct Pid { kp: f32 }\nfn main() { let p: Pud = Pid { kp: 1.0 }; }", "E1003");
    fix("struct Pid { gain: f32 }\nfn main() { let p = Pid { gain: 1.0 }; println(\"{}\", p.gan); }", "E1004");
    fix("fn set(mut x: i32) { x = 1; }\nfn main() { let mut a = 1; set(a); }", "E3003");
    let new =
        fix("struct S { x: i32 }\nimpl S {\n    fn slow(self) {}\n}\n@realtime fn f(s: S) { s.slow(); }\n", "E4002");
    assert!(new.contains("{\n    @realtime\n    fn slow"), "{}", new);
}

#[test]
fn a_new_name_may_not_change_the_meaning() {
    let ask = |text: &str, new: &str| {
        let (text, at) = marked(text);
        let mut c = Client::new();
        c.open(FILE, &text);
        let prepared = c.at("textDocument/prepareRename", FILE, at[&0], vec![]);
        let v = c.at("textDocument/rename", FILE, at[&0], vec![("newName", new.into())]);
        assert!(prepared.is_ok() || v.is_err());
        v.map(|v| v.get("changes").get(FILE).items().len())
    };
    assert_eq!(ask("fn f(a: i32) -> i32 { let «0»b = a; return b + b; }", "c"), Ok(3));
    // `b` would be hidden
    let hidden = "fn f(a: i32) -> i32 { let b = 1; { let «0»c = 2; println(\"{}\", b + c); } return b; }";
    assert_eq!(ask(hidden, "b"), Err("`b` already stands for something else here".into()));
    assert_eq!(ask(hidden, "d"), Ok(2));
    let other =
        "struct A { x: i32 }\nstruct B { y: i32 }\nfn f(a: A) -> i32 { let «0»b = B { y: 1 }; return a.x + b.y; }";
    assert_eq!(ask(other, "a"), Err("`a` already stands for something else here".into()));
    assert!(ask("struct P { x: i32, «0»y: i32 }", "x").unwrap_err().contains("declared more than once"));
    assert!(ask("fn «0»f() {} fn g() {}", "g").is_err());
    for bad in ["", "1a", "a b", "fn", "a__b", "self", "a+b"] {
        assert!(ask("fn «0»f() {}", bad).is_err(), "{}", bad);
    }
    assert_eq!(ask("fn «0»main() {}", "other"), Err("the program starts at `main`".into()));
    assert_eq!(ask("extern \"C\" fn «0»hal();", "other"), Err("this is the name of a C function".into()));
    assert_eq!(ask("fn f() { «0» }", "other"), Err("there is no name to change here".into()));
    // a trait and all that implement it
    let t = "trait T { fn «0»go(self); }\nstruct A { x: i32 }\nstruct B { x: i32 }\nimpl T for A { fn go(self) {} }\n\
             impl T for B { fn go(self) {} }\nfn f<X: T>(x: X, a: A) { x.go(); a.go(); T::go(a); }";
    assert_eq!(ask(t, "run"), Ok(6));
}

// ==================================================================== files
fn project() -> (Client, [String; 3]) {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/drone");
    let uris = ["main.ty", "control/pid.ty", "flight/vehicle.ty"].map(|f| to_uri(&dir.join(f)));
    let mut c = Client::new();
    c.tell(
        "workspace/didChangeWorkspaceFolders",
        obj([(
            "event",
            obj([("added", vec![obj([("uri", to_uri(&dir).into())])].into()), ("removed", vec![].into())]),
        )]),
    );
    (c, uris)
}

/// A module is checked in the program that imports it, with the text in the
/// editor, and problems are shown where they are.
#[test]
fn modules_are_checked_in_their_program() {
    let (mut c, [main, pid, vehicle]) = project();
    let text = |u: &String| read(&to_path(u));
    c.open(&pid, &text(&pid));
    assert_eq!(c.check(&pid), [""; 0]);
    // `main.ty` is not open, but it uses this
    let broken = text(&pid).replacen("pub fn new", "pub fn make", 1);
    assert_ne!(broken, text(&pid));
    c.change(&pid, &broken);
    assert_eq!(c.check(&pid), [""; 0]);
    let elsewhere = [c.check(&main), c.check(&vehicle)].concat();
    assert!(elsewhere.iter().any(|p| p.ends_with("E1001")), "{:?}", c.problems);
    c.change(&pid, &text(&pid));
    assert_eq!([c.check(&main), c.check(&vehicle), c.check(&pid)].concat(), [""; 0]);
    let v = c.ask("tachyon/main", obj([("textDocument", obj([("uri", pid.as_str().into())]))])).unwrap();
    assert_eq!(v.get("uri").str(), Some(main.as_str()));
    // from one file to another
    c.open(&main, &text(&main));
    let at = c.files[&main].find("vehicle::Vehicle").unwrap() + 9;
    let v = c.at("textDocument/definition", &main, at, vec![]).unwrap();
    assert_eq!(v.get("uri").str(), Some(vehicle.as_str()));
    let at = c.files[&main].find("import control::pid").or(c.files[&main].find("import flight::vehicle")).unwrap() + 8;
    let v = c.at("textDocument/definition", &main, at, vec![]).unwrap();
    assert!(v.get("uri").str().unwrap().contains("/drone/"), "{}", v);
    let imports = c.files[&main].replacen("import ", "import flight::; import ", 1);
    let i = imports.find("flight::;").unwrap() + 8;
    c.change(&main, &imports);
    let v = c.at("textDocument/completion", &main, i, vec![]).unwrap();
    assert_eq!(labels(&v), ["vehicle"]);
    // when all is closed, nothing is left
    for u in [&main, &pid] {
        c.tell("textDocument/didClose", obj([("textDocument", obj([("uri", u.as_str().into())]))]));
    }
    c.check(&main);
    assert!(c.problems.values().all(|p| p.items().is_empty()), "{:?}", c.problems);
}

#[test]
fn problems_have_all_the_details() {
    let mut c = Client::new();
    // the client writes the address in its own way
    let uri = "file:///w/a%2Bb/main.ty";
    c.open(uri, "fn f(mut x: i32) { x = 1; }\nfn main() {\n    let mut é = 1; f(é);\n}\n");
    c.check(uri);
    let p = c.problems[uri].items()[0].clone();
    assert_eq!(p.get("code").str(), Some("E0001"), "{}", p);
    c.change(uri, "fn f(mut x: i32) { x = 1; }\nfn main() {\n    let mut a = 1; println(\"é🚀\"); f(a);\n}\n");
    assert_eq!(c.check(uri), ["3:E3003"]);
    let p = c.problems[uri].items()[0].clone();
    assert_eq!(p.at("range.start.character").num(), Some(37.0), "{}", p);
    assert!(p.get("message").str().unwrap().contains("\nhelp: mutation must be visible"), "{}", p);
    assert!(p.at("codeDescription.href").str().unwrap().contains("ERRORS.md#e3003--"), "{}", p);
    let also = &p.get("relatedInformation").items()[0];
    assert_eq!(also.at("location.uri").str(), Some(uri));
    assert_eq!(also.at("location.range.start.line").num(), Some(0.0));
    // options
    let text = "@realtime @stack_max(100) fn f() { }\nfn main() { f(); }\n";
    c.change(uri, text);
    assert_eq!(c.check(uri), [""; 0]);
    let host = obj([("settings", obj([("tachyon", obj([("target", "host".into())]))]))]);
    c.tell("workspace/didChangeConfiguration", host);
    assert_eq!(c.check(uri), ["1:E4005"]);
}

/// Whatever is typed, there is an answer, and it does not depend on what was
/// there before.
#[test]
fn any_text_gets_an_answer() {
    let iters: usize = std::env::var("LSP_CASES").ok().and_then(|v| v.parse().ok()).unwrap_or(2);
    let mut r = Lcg(0x1357);
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let ui = std::fs::read_dir(root.join("tests/ui")).unwrap().map(|e| e.unwrap().path());
    let mut files: Vec<PathBuf> = ui.filter(|p| p.extension().is_some_and(|e| e == "ty")).chain(programs()).collect();
    files.sort();
    for path in files {
        let text = read(&path);
        let uri = to_uri(&path);
        let mut old = Client::new();
        old.open(&uri, &text);
        for _ in 0..iters {
            let edge = |r: &mut Lcg| {
                let mut i = r.below(text.len() + 1);
                while !text.is_char_boundary(i) {
                    i -= 1;
                }
                i
            };
            let (a, b, n) = (edge(&mut r), edge(&mut r), r.below(12));
            let (lo, hi) = (
                a,
                if n < 9 { (a + n..=text.len()).find(|i| text.is_char_boundary(*i)).unwrap_or(a) } else { b.max(a) },
            );
            let extra = ["", ".", "::", "(", "[", "{", " -> ", "@", "x", "\"", ", ", "é🚀"][r.below(12)];
            let new = format!("{}{}{}", &text[..lo], extra, &text[hi..]);
            let at = lo + extra.len();
            old.change(&uri, &new);
            let mut fresh = Client::new();
            fresh.open(&uri, &new);
            fresh.next = old.next;
            assert_eq!(old.check(&uri), fresh.check(&uri));
            for method in ["completion", "signatureHelp", "hover", "definition", "documentHighlight", "prepareRename"] {
                let method = format!("textDocument/{}", method);
                let place = if method.ends_with("completion") { at } else { [at, lo, 0, new.len()][r.below(4)] };
                assert_eq!(old.at(&method, &uri, place, vec![]), fresh.at(&method, &uri, place, vec![]), "{}", new);
            }
            let whole = obj([("start", point(&new, 0)), ("end", point(&new, new.len()))]);
            for method in ["inlayHint", "codeLens", "codeAction", "documentSymbol", "semanticTokens/full"] {
                let params = obj([("textDocument", obj([("uri", uri.as_str().into())])), ("range", whole.clone())]);
                old.ask(&format!("textDocument/{}", method), params).unwrap();
            }
        }
    }
}

// ==================================================================== the program itself
#[test]
fn the_server_speaks_the_protocol() {
    let mut child = Command::new(env!("CARGO_BIN_EXE_tyc"))
        .args(["lsp", "--stdio"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut input = child.stdin.take().unwrap();
    let mut output = BufReader::new(child.stdout.take().unwrap());
    let mut send = |text: &str| {
        write!(input, "Content-Length: {}\r\n\r\n{}", text.len(), text).unwrap();
        input.flush().unwrap();
    };
    let mut receive = || {
        let mut line = String::new();
        output.read_line(&mut line).unwrap();
        let n: usize = line.trim().strip_prefix("Content-Length: ").unwrap().parse().unwrap();
        output.read_line(&mut line).unwrap();
        let mut body = vec![0; n];
        output.read_exact(&mut body).unwrap();
        Json::parse(std::str::from_utf8(&body).unwrap()).unwrap()
    };
    send(r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}"#);
    assert_eq!(receive().at("result.capabilities.hoverProvider").bool(), Some(true));
    send(r#"{"jsonrpc":"2.0","method":"initialized","params":{}}"#);
    send("this is not JSON");
    send(
        r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"untitled:Untitled-1","text":"fn main() { y; }"}}}"#,
    );
    // without a question, after a pause
    let p = receive();
    assert_eq!(p.get("method").str(), Some("textDocument/publishDiagnostics"));
    assert_eq!(p.at("params.uri").str(), Some("untitled:Untitled-1"));
    assert_eq!(p.at("params.diagnostics").items()[0].get("code").str(), Some("E1001"));
    send(r#"{"jsonrpc":"2.0","id":"a","method":"none/such"}"#);
    let e = receive();
    assert_eq!((e.get("id").str(), e.at("error.code").num()), (Some("a"), Some(-32601.0)));
    send(
        r#"{"jsonrpc":"2.0","id":2,"method":"textDocument/hover","params":{"textDocument":{"uri":"file:///none.ty"}}}"#,
    );
    assert_eq!(receive().at("error.code").num(), Some(-32602.0));
    send(r#"{"jsonrpc":"2.0","id":3,"method":"shutdown"}"#);
    assert_eq!(receive().get("result"), &Json::Null);
    send(r#"{"jsonrpc":"2.0","method":"exit"}"#);
    assert_eq!(child.wait().unwrap().code(), Some(0));
    // a client that goes away without a word
    let child = Command::new(env!("CARGO_BIN_EXE_tyc")).arg("lsp").stdin(Stdio::null()).stdout(Stdio::null()).spawn();
    assert_eq!(child.unwrap().wait().unwrap().code(), Some(1));
}
