// The compiler does the work: `tyc lsp` answers all questions about a program.
// This starts it, and adds commands to run a program and to look at its costs
// and its C code.
"use strict";

const { execFile } = require("node:child_process");
const path = require("node:path");
const vscode = require("vscode");
const { LanguageClient, State } = require("vscode-languageclient/node");
const { findCompiler, runArguments, testArguments } = require("./tools");

const HELP = "https://github.com/KushalxYadav/tachyon/tree/main/editors/vscode#the-compiler";

/** @type {LanguageClient | undefined} */
let client;
/** @type {vscode.StatusBarItem} */
let status;
/** @type {vscode.LogOutputChannel} */
let log;
/** @type {vscode.FileSystemWatcher} */
let watcher;
/** Starts and stops wait for each other. */
let queue = Promise.resolve();

const settings = () => vscode.workspace.getConfiguration("tachyon");

/** What the server wants to know. */
function options() {
  const s = settings();
  return { target: s.get("target"), cpuMhz: s.get("cpuMhz"), stackSize: s.get("stackSize") };
}

function compiler() {
  const folder = vscode.workspace.workspaceFolders?.find((f) => f.uri.scheme === "file")?.uri.fsPath;
  return findCompiler(settings().get("path", "tyc"), { folder });
}

function show(icon, text, tooltip) {
  status.text = `$(${icon}) ${text}`;
  status.tooltip = tooltip;
}

/** Whether this compiler is new enough. */
function canServe(tyc) {
  return new Promise((done) => {
    execFile(tyc, ["--help"], { timeout: 10000 }, (error, out) => done(!error && out.includes("tyc lsp")));
  });
}

async function start() {
  if (!vscode.workspace.isTrusted) {
    show("shield", "Tachyon", "The compiler does not run in a folder that is not trusted.");
    return;
  }
  const tyc = compiler();
  if (!tyc) {
    const name = settings().get("path", "tyc");
    show("warning", "Tachyon", `The compiler \`${name}\` was not found.`);
    complain(`The Tachyon compiler \`${name}\` was not found. Without it there are colours, but no errors or types.`);
    return;
  }
  if (!(await canServe(tyc))) {
    show("warning", "Tachyon", `\`${tyc}\` has no language server.`);
    complain(`\`${tyc}\` is too old for this extension, or is not the Tachyon compiler.`);
    return;
  }
  log.info(`starting ${tyc}`);
  const server = { command: tyc, args: ["lsp"] };
  client = new LanguageClient("tachyon", "Tachyon", server, {
    documentSelector: [
      { language: "tachyon", scheme: "file" },
      { language: "tachyon", scheme: "untitled" },
    ],
    outputChannel: log,
    initializationOptions: options(),
    synchronize: { fileEvents: watcher },
  });
  client.onDidChangeState((e) => {
    if (e.newState === State.Running) show("check", "Tachyon", `Running: ${tyc}`);
    if (e.newState === State.Starting) show("loading~spin", "Tachyon", "Starting the compiler");
    if (e.newState === State.Stopped) show("circle-slash", "Tachyon", "The compiler is not running.");
  });
  await client.start();
}

async function stop() {
  const old = client;
  client = undefined;
  if (old?.isRunning()) await old.stop();
}

function restart() {
  queue = queue
    .then(stop)
    .then(start)
    .catch((e) => {
      log.error(String(e));
      show("error", "Tachyon", String(e));
      vscode.window.showErrorMessage(`The Tachyon language server did not start: ${e.message ?? e}`);
    });
  return queue;
}

async function complain(text) {
  const [how, set] = ["How to Install", "Set the Path"];
  const answer = await vscode.window.showWarningMessage(text, how, set);
  if (answer === how) vscode.env.openExternal(vscode.Uri.parse(HELP));
  if (answer === set) vscode.commands.executeCommand("workbench.action.openSettings", "tachyon.path");
}

/** The program that a command is for: an argument, or the open file. */
function chosen(uri) {
  if (typeof uri === "string") return vscode.Uri.parse(uri);
  if (uri instanceof vscode.Uri) return uri;
  const doc = vscode.window.activeTextEditor?.document;
  return doc?.languageId === "tachyon" ? doc.uri : undefined;
}

// ------------------------------------------------------------------ running
function task(definition, name, tyc, args, file, beside = false) {
  const at = vscode.workspace.getWorkspaceFolder(vscode.Uri.file(file));
  const run = new vscode.ProcessExecution(tyc, args, { cwd: (!beside && at?.uri.fsPath) || path.dirname(file) });
  const t = new vscode.Task(definition, at ?? vscode.TaskScope.Workspace, name, "tachyon", run, "$tyc");
  t.presentationOptions = { clear: true, showReuseMessage: false };
  return t;
}

/** A module is run as a part of its program. */
async function mainFile(uri) {
  if (!client?.isRunning()) return uri.fsPath;
  try {
    const main = await client.sendRequest("tachyon/main", { textDocument: { uri: uri.toString() } });
    return main ? vscode.Uri.parse(main.uri).fsPath : uri.fsPath;
  } catch {
    return uri.fsPath; // not open
  }
}

async function run(uri, command = "run") {
  const at = chosen(uri);
  if (!at) return;
  if (at.scheme !== "file") {
    vscode.window.showInformationMessage("Save the program first, so that the compiler can read it.");
    return;
  }
  const tyc = vscode.workspace.isTrusted ? compiler() : undefined;
  if (!tyc) return restart();
  // modules may have changed as well
  await vscode.workspace.saveAll(false);
  const file = await mainFile(at);
  const flash = command === "flash";
  const args = flash ? ["flash", file] : runArguments(file, settings().get("runArguments", []));
  const title = flash ? "flash" : path.basename(file);
  await vscode.tasks.executeTask(task({ type: "tachyon", command, file }, title, tyc, args, file));
}

/** Runs one test, those in a file, or without a file those of the package. */
async function test(uri, name) {
  const at = chosen(uri);
  const folder = vscode.workspace.workspaceFolders?.find((f) => f.uri.scheme === "file")?.uri.fsPath;
  const tyc = vscode.workspace.isTrusted ? compiler() : undefined;
  if (!tyc) return restart();
  if (at && at.scheme !== "file") {
    vscode.window.showInformationMessage("Save the program first, so that the compiler can read it.");
    return;
  }
  const whole = name === undefined;
  const near = at?.fsPath ?? (folder && path.join(folder, "main.ty"));
  if (!near) return;
  await vscode.workspace.saveAll(false);
  const args = testArguments(near, name);
  const definition = { type: "tachyon", command: "test", file: near, args: args.slice(1) };
  const title = whole ? "tests" : `test ${name}`;
  await vscode.tasks.executeTask(task(definition, title, tyc, args, near, args.length === 1));
}

/** Tasks that a project defines in `tasks.json`. */
const tasks = {
  provideTasks: () => [],
  resolveTask(t) {
    const { command, file, args = [] } = t.definition;
    const tyc = compiler();
    if (!tyc || !["check", "build", "run", "test", "flash"].includes(command) || typeof file !== "string") return undefined;
    const folder = typeof t.scope === "object" ? t.scope : vscode.workspace.workspaceFolders?.[0];
    const at = path.resolve(folder?.uri.fsPath ?? "", file.replaceAll("${workspaceFolder}", folder?.uri.fsPath ?? ""));
    const all = command === "run" ? runArguments(at, args) : [command, at, ...args];
    return task(t.definition, t.name, tyc, all, at);
  },
};

// ------------------------------------------------------------------ results
/** Texts that the compiler makes from a program; they follow its changes. */
class Results {
  constructor() {
    this.changed = new vscode.EventEmitter();
    this.onDidChange = this.changed.event;
  }

  /** `kind` is `c` or `report`: this part of an address has no capitals. */
  static address(kind, uri) {
    const name = path.posix.basename(uri.path).replace(/\.ty$/, "");
    const file = kind === "c" ? `${name}.c` : `${name} — stack and time.txt`;
    return vscode.Uri.from({ scheme: "tachyon", authority: kind, path: `/${file}`, query: uri.toString() });
  }

  async provideTextDocumentContent(at) {
    const c = at.authority === "c";
    const say = (text) => (c ? `/* ${text} */\n` : `${text}\n`);
    if (!client?.isRunning()) return say("The compiler is not running.");
    try {
      return await client.sendRequest(c ? "tachyon/emitC" : "tachyon/report", { textDocument: { uri: at.query } });
    } catch (e) {
      return say(e.message);
    }
  }

  follow(doc) {
    for (const d of vscode.workspace.textDocuments) {
      // a module can be a part of any program
      if (d.uri.scheme === "tachyon" && doc.languageId === "tachyon") this.changed.fire(d.uri);
    }
  }
}

async function open(kind, uri) {
  const at = chosen(uri);
  if (!at) return;
  const doc = await vscode.workspace.openTextDocument(Results.address(kind, at));
  await vscode.window.showTextDocument(doc, { viewColumn: vscode.ViewColumn.Beside, preserveFocus: true, preview: true });
}

// ------------------------------------------------------------------
/** @param {vscode.ExtensionContext} context */
async function activate(context) {
  log = vscode.window.createOutputChannel("Tachyon", { log: true });
  watcher = vscode.workspace.createFileSystemWatcher("**/{*.ty,tachyon.toml,tachyon.lock}");
  status = vscode.window.createStatusBarItem("tachyon", vscode.StatusBarAlignment.Right, 50);
  status.name = "Tachyon";
  status.command = "tachyon.restart";
  const update = () => {
    if (vscode.window.activeTextEditor?.document.languageId === "tachyon") status.show();
    else status.hide();
  };
  const results = new Results();
  let timer;
  context.subscriptions.push(
    log,
    watcher,
    status,
    vscode.window.onDidChangeActiveTextEditor(update),
    vscode.commands.registerCommand("tachyon.run", (uri) => run(uri)),
    vscode.commands.registerCommand("tachyon.test", test),
    vscode.commands.registerCommand("tachyon.flash", (uri) => run(uri, "flash")),
    vscode.commands.registerCommand("tachyon.report", (uri) => open("report", uri)),
    vscode.commands.registerCommand("tachyon.showC", (uri) => open("c", uri)),
    vscode.commands.registerCommand("tachyon.restart", restart),
    vscode.tasks.registerTaskProvider("tachyon", tasks),
    vscode.workspace.registerTextDocumentContentProvider("tachyon", results),
    vscode.workspace.onDidChangeTextDocument((e) => {
      clearTimeout(timer);
      timer = setTimeout(() => results.follow(e.document), 400);
    }),
    vscode.workspace.onDidChangeConfiguration((e) => {
      if (e.affectsConfiguration("tachyon.path")) restart();
      else if (e.affectsConfiguration("tachyon") && client?.isRunning()) {
        client.sendNotification("workspace/didChangeConfiguration", { settings: { tachyon: options() } });
      }
    }),
    vscode.workspace.onDidGrantWorkspaceTrust(restart),
    { dispose: () => clearTimeout(timer) },
  );
  show("loading~spin", "Tachyon", "Starting the compiler");
  update();
  await restart();
}

function deactivate() {
  return queue.then(stop);
}

module.exports = { activate, deactivate };
