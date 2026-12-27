// What does not need an editor, so that it can be tested without one.
"use strict";

const fs = require("node:fs");
const os = require("node:os");
const path = require("node:path");

function isFile(p) {
  try {
    return fs.statSync(p).isFile();
  } catch {
    return false;
  }
}

/**
 * The compiler that the setting names, or `undefined`. A plain command is
 * looked up in `PATH` and where `cargo install` puts it, but never in the open
 * folder: that would run whatever a downloaded project contains.
 *
 * @param {string} setting
 * @param {{ folder?: string, env?: NodeJS.ProcessEnv, home?: string, windows?: boolean }} [at]
 */
function findCompiler(setting, at = {}) {
  const home = at.home ?? os.homedir();
  const env = at.env ?? process.env;
  const windows = at.windows ?? process.platform === "win32";
  let name = (setting || "tyc").trim();
  if (name.startsWith("~/") || name.startsWith("~\\")) name = path.join(home, name.slice(2));
  if (name.includes("${workspaceFolder}")) {
    if (!at.folder) return undefined;
    name = name.replaceAll("${workspaceFolder}", at.folder);
  }
  const names = windows && !name.toLowerCase().endsWith(".exe") ? [name + ".exe", name] : [name];
  if (/[\\/]/.test(name)) {
    const base = at.folder ?? home;
    return names.map((n) => path.resolve(base, n)).find(isFile);
  }
  const dirs = (env.PATH ?? env.Path ?? "").split(path.delimiter).filter((d) => path.isAbsolute(d));
  dirs.push(path.join(env.CARGO_HOME || path.join(home, ".cargo"), "bin"));
  for (const d of dirs) {
    const found = names.map((n) => path.join(d, n)).find(isFile);
    if (found) return found;
  }
  return undefined;
}

/**
 * The arguments of `tyc` to run a program. C functions that it declares are in
 * a file with the same name, as in `imu.ty` and `imu.c`, unless others are given.
 *
 * @param {string} file
 * @param {string[]} more
 */
function runArguments(file, more) {
  const c = file.replace(/\.ty$/, ".c");
  const own = c !== file && isFile(c) && !more.includes("--link");
  return ["run", file, ...(own ? ["--link", c] : []), ...more];
}

/**
 * The arguments of `tyc` for one test in `file`, or for all of its package; for
 * all in the file if it is in none.
 *
 * @param {string} file
 * @param {string} [name]
 */
function testArguments(file, name) {
  if (name !== undefined) return ["test", file, "--only", name];
  for (let d = path.dirname(file); ; d = path.dirname(d)) {
    if (isFile(path.join(d, "tachyon.toml"))) return ["test"];
    if (d === path.dirname(d)) return ["test", file];
  }
}

module.exports = { findCompiler, runArguments, testArguments };
