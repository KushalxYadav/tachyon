// The colours must agree with the language: every program in the repository is
// read with the grammar and with a small reader of comments and strings.
"use strict";

const assert = require("node:assert");
const fs = require("node:fs");
const path = require("node:path");
const { before, test } = require("node:test");
const oniguruma = require("vscode-oniguruma");
const { INITIAL, Registry } = require("vscode-textmate");

const root = path.join(__dirname, "../../..");
let grammar;

before(async () => {
  const wasm = fs.readFileSync(require.resolve("vscode-oniguruma/release/onig.wasm"));
  await oniguruma.loadWASM(wasm.buffer.slice(wasm.byteOffset, wasm.byteOffset + wasm.byteLength));
  const registry = new Registry({
    onigLib: Promise.resolve({
      createOnigScanner: (patterns) => new oniguruma.OnigScanner(patterns),
      createOnigString: (s) => new oniguruma.OnigString(s),
    }),
    loadGrammar: async (scope) => {
      if (scope !== "source.tachyon") return null;
      return JSON.parse(fs.readFileSync(path.join(__dirname, "../syntaxes/tachyon.tmLanguage.json"), "utf8"));
    },
  });
  grammar = await registry.loadGrammar("source.tachyon");
});

/** The scopes of all pieces of a text, and those that are left at the end. */
function read(text) {
  let stack = INITIAL;
  const lines = text.split("\n").map((line) => {
    const r = grammar.tokenizeLine(line, stack);
    stack = r.ruleStack;
    return r.tokens.map((t) => ({ text: line.slice(t.startIndex, t.endIndex), at: t.startIndex, scopes: t.scopes }));
  });
  return { lines, end: grammar.tokenizeLine("", stack).tokens.at(-1).scopes };
}

/** For each character `c`omment, `s`tring or code. */
function plain(text) {
  const out = new Array(text.length).fill(" ");
  let i = 0;
  const mark = (kind, n) => {
    out.fill(kind, i, i + n);
    i += n;
  };
  while (i < text.length) {
    if (text.startsWith("//", i)) {
      const end = text.indexOf("\n", i);
      mark("c", (end < 0 ? text.length : end) - i);
    } else if (text.startsWith("/*", i)) {
      let depth = 0;
      do {
        if (text.startsWith("/*", i)) (depth++, mark("c", 2));
        else if (text.startsWith("*/", i)) (depth--, mark("c", 2));
        else mark("c", 1);
      } while (depth > 0 && i < text.length);
    } else if (text[i] === '"') {
      let n = 1;
      while (text[i + n] !== '"') n += text[i + n] === "\\" ? 2 : 1;
      mark("s", n + 1);
    } else i++;
  }
  return out;
}

function programs() {
  const out = [];
  for (const dir of ["examples", "tests/run"]) {
    for (const e of fs.readdirSync(path.join(root, dir), { recursive: true })) {
      if (e.endsWith(".ty")) out.push(path.join(root, dir, e));
    }
  }
  return out;
}

const KEYWORDS =
  "fn let mut const struct enum fsm extern if else while for in loop match return break continue true false as pub import impl static critical".split(" ");

test("comments, strings and keywords in all programs", () => {
  const files = programs();
  assert(files.length > 40);
  for (const file of files) {
    const text = fs.readFileSync(file, "utf8");
    const kinds = plain(text);
    const { lines, end } = read(text);
    let start = 0;
    lines.forEach((tokens, n) => {
      for (const t of tokens) {
        const where = `${file}:${n + 1}: \`${t.text}\` is ${t.scopes.join(" ")}`;
        const has = (s) => t.scopes.some((x) => x.startsWith(s));
        const kind = has("comment.") ? "c" : has("string.") ? "s" : " ";
        for (let i = 0; i < t.text.length; i++) assert.equal(kinds[start + t.at + i], kind, where);
        if (kind !== " ") continue;
        for (const w of t.text.matchAll(/\b[A-Za-z_]\w*\b/g)) {
          const keyword = KEYWORDS.includes(w[0]);
          const coloured = has("keyword.") || has("storage.") || has("constant.language.");
          if (keyword) assert(coloured && t.text.trim() === w[0], where);
        }
        assert(!has("invalid."), where);
        assert(!/[A-Za-z0-9]/.test(t.text) || t.scopes.length > 1, where);
      }
      start += text.split("\n")[n].length + 1;
    });
    assert.deepEqual(end, ["source.tachyon"], `${file} does not end where it began`);
  }
});

test("what the pieces are", () => {
  /** Each piece that is not space, with the last part of its scopes. */
  const show = (line) =>
    read(line)
      .lines.flat()
      .filter((t) => t.text.trim())
      .map((t) => `${t.text.trim()}:${t.scopes.at(-1).replace(/\.tachyon.*$/, "")}`);
  const has = (line, ...wanted) => {
    const found = show(line);
    for (const w of wanted) assert(found.includes(w), `no ${w} in ${found.join("  ")}`);
  };
  has(
    "@realtime fn hold(mut s: Lidar, x: f32[m/s^2]) -> f32[N] {",
    "realtime:storage.type.annotation",
    "hold:entity.name.function",
    "Lidar:entity.name.type",
    "f32:support.type.primitive",
    "m:support.type.unit",
    "^:keyword.operator.unit",
    "N:support.type.unit",
    "->:keyword.operator.arrow",
  );
  has("let m = 2.5e-3[kg] * m[N];", "m:variable.other", "2.5e-3:constant.numeric", "kg:support.type.unit", "N:entity.name.type");
  has("x.to[deg]().value()", "to:support.function", "deg:support.type.unit", "value:entity.name.function.call");
  has("struct Pid<T: Float[1], [E], const N> {", "Pid:entity.name.type", "E:variable.parameter.unit", "N:entity.name.type");
  has("Pid::<f32, [m], [N]>::new(1.0)", "m:support.type.unit", "new:entity.name.function.call");
  has("let a = [x, y]; f([N], 1);", "x:variable.other", "N:entity.name.type");
  has("for i in 0..10 { xs[i] = 0xFF; }", "..:keyword.operator.range", "0:constant.numeric.integer", "0xFF:constant.numeric.hex");
  has("if d == Door::Open { d -> Shut; }", "Open:variable.other.enummember", "Shut:variable.other.enummember");
  has("fn f() -> Pid;", "Pid:entity.name.type");
  has("let p = pid::Pid { kp: 1.0 };", "pid:entity.name.namespace", "Pid:entity.name.type");
  has("fsm Door initial(Shut) { state Shut -> Open; terminal state Open; }", "initial:keyword.other.initial", "state:keyword.other.state");
  has("fsm Door initial(Shut) { state Shut -> Open; }", "Door:entity.name.type.enum", "Open:variable.other.enummember");
  has("fn f(mut d: Door) where d in Shut -> Open {", "where:keyword.other.where");
  has("let trait = 1; let state = where;", "trait:variable.other", "state:variable.other");
  has("trait Sensor { fn read(self); }", "trait:storage.type", "Sensor:entity.name.type");
  has('println("{} \\n", LIMIT);', "println:support.function", "{}:constant.other.placeholder", "LIMIT:variable.other.constant");
  has("import control::pid;", "import:keyword.control.import", "control::pid:entity.name.namespace");
});
