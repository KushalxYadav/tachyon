"use strict";

const assert = require("node:assert");
const fs = require("node:fs");
const os = require("node:os");
const path = require("node:path");
const { test } = require("node:test");
const { findCompiler, runArguments, testArguments } = require("../src/tools");

function folder(t, files) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "tachyon-vscode-"));
  t.after(() => fs.rmSync(dir, { recursive: true }));
  for (const f of files) {
    fs.mkdirSync(path.dirname(path.join(dir, f)), { recursive: true });
    fs.writeFileSync(path.join(dir, f), "");
  }
  return dir;
}

test("the compiler is found", (t) => {
  const dir = folder(t, ["bin/tyc", "home/.cargo/bin/tyc", "home/own/tyc", "work/out/tyc", "work/tyc", "win/tyc.exe"]);
  const at = (p) => path.join(dir, p);
  const env = { PATH: [at("none"), at("bin")].join(path.delimiter) };
  const home = at("home");
  assert.equal(findCompiler("tyc", { env, home }), at("bin/tyc"));
  assert.equal(findCompiler("", { env: {}, home }), at("home/.cargo/bin/tyc"));
  assert.equal(findCompiler("tyc", { env: { CARGO_HOME: at("none") }, home }), undefined);
  assert.equal(findCompiler("~/own/tyc", { env, home }), at("home/own/tyc"));
  assert.equal(findCompiler("${workspaceFolder}/out/tyc", { env, home, folder: at("work") }), at("work/out/tyc"));
  assert.equal(findCompiler("${workspaceFolder}/out/tyc", { env, home }), undefined);
  assert.equal(findCompiler("./out/tyc", { env, home, folder: at("work") }), at("work/out/tyc"));
  assert.equal(findCompiler(at("nothing"), { env, home }), undefined);
  assert.equal(findCompiler("tyc", { env: { PATH: at("win") }, home: at("none"), windows: true }), at("win/tyc.exe"));
  // a directory is no compiler, and the open folder is not searched
  assert.equal(findCompiler("home", { env: { PATH: dir }, home }), undefined);
  assert.equal(findCompiler("tyc", { env: { PATH: `.${path.delimiter}` }, home: at("none"), folder: at("work") }), undefined);
});

test("tests of a package, a file or alone", (t) => {
  const dir = folder(t, ["p/tachyon.toml", "p/a/b.ty", "c.ty"]);
  const at = (p) => path.join(dir, p);
  assert.deepEqual(testArguments(at("p/a/b.ty")), ["test"]);
  assert.deepEqual(testArguments(at("c.ty")), ["test", at("c.ty")]);
  assert.deepEqual(testArguments(at("p/a/b.ty"), "half"), ["test", at("p/a/b.ty"), "--only", "half"]);
});

test("a C file of the same name is linked", (t) => {
  const dir = folder(t, ["imu.ty", "imu.c", "main.ty", "other.c"]);
  const at = (p) => path.join(dir, p);
  assert.deepEqual(runArguments(at("main.ty"), []), ["run", at("main.ty")]);
  assert.deepEqual(runArguments(at("imu.ty"), ["--trace"]), ["run", at("imu.ty"), "--link", at("imu.c"), "--trace"]);
  assert.deepEqual(runArguments(at("imu.ty"), ["--link", "other.c"]), ["run", at("imu.ty"), "--link", "other.c"]);
});
