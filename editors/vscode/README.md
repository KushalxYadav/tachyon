# Tachyon for VS Code

Support for [Tachyon](https://github.com/KushalxYadav/tachyon) (`.ty`), a statically
verified language for robotics, drones and hard real-time systems. The editor
shows what the compiler knows, while you type.

![A unit error in the editor](images/editor.png)

* **Errors** as you type, with the reasons and a link to the explanation: units,
  exclusive access, array bounds, state machines, real-time rules, data races.
* **What real-time code costs**, above each function: its worst-case stack and
  time, with everything that it calls.
* **Types and units** of variables that do not say them, and of any expression
  under the mouse.
* **Suggestions** that fit the place: fields and methods, the states a machine
  has, units inside `[..]`. The signature of a function while you call it.
* **Go to definition, find references, rename.** A new name is refused if it
  would change what the program means.
* **Quick fixes** for misspelled names, a missing `mut` and a missing `@realtime`.
* **Run** the program, look at its **stack and time report** or at the **C code**
  that it becomes, next to the source.

Programs with several files work as a whole: an error in a module that breaks
the main file is shown in the main file.

## The compiler

The extension needs `tyc`, the Tachyon compiler. With [Rust](https://rustup.rs)
installed:

```bash
cargo install --git https://github.com/KushalxYadav/tachyon
```

It is found in your `PATH` and where `cargo` puts it. If it is somewhere else, set
`tachyon.path`. To run programs, a C compiler (`cc`) is needed too.

## Installing the extension

It is not in the Marketplace yet. Build it from the repository:

```bash
cd editors/vscode && npm ci && npm run package
```

```bash
code --install-extension tachyon-0.1.3.vsix
```

A built `.vsix` is also attached to each run of the
[CI workflow](https://github.com/KushalxYadav/tachyon/actions), as `tachyon-vscode`.

## Commands

| Command | |
|---|---|
| **Tachyon: Run Program** | also the ▶ button. In a module, runs the program that it is a part of. A C file with the same name as the program is linked |
| **Tachyon: Run Tests** | those of the package, or of the file if it is in none. A single test can be run from the line above it |
| **Tachyon: Flash to Board** | for programs made with `tyc new --board` |
| **Tachyon: Show Stack and Time Report** | what `tyc check --stack-report --wcet-report` prints |
| **Tachyon: Show Generated C** | follows the changes in the source |
| **Tachyon: Restart Language Server** | |

## Settings

| Setting | |
|---|---|
| `tachyon.path` | the compiler, `tyc` by default |
| `tachyon.target` | `cortex-m` or `host`: whose stack and time are estimated |
| `tachyon.cpuMhz` | the clock. With it, times are in µs and all deadlines are proven |
| `tachyon.stackSize` | bytes of stack for the whole program, to be proven sufficient |
| `tachyon.runArguments` | more arguments for `tyc run`, such as `--trace` |

A task in `.vscode/tasks.json` can use the same compiler:

```json
{ "type": "tachyon", "command": "check", "file": "main.ty", "args": ["--cpu-mhz", "168"] }
```

## Other editors

`tyc lsp` speaks the Language Server Protocol on standard input and output, so
other editors can use it too. For example, in Neovim 0.11 or later:

```lua
vim.filetype.add({ extension = { ty = "tachyon" } })
vim.lsp.config("tachyon", { cmd = { "tyc", "lsp" }, filetypes = { "tachyon" }, root_markers = { ".git" } })
vim.lsp.enable("tachyon")
```

The options `target`, `cpuMhz` and `stackSize` go into `initializationOptions`.

## Working on the extension

```bash
npm ci && npm test
```

`npm run build` makes `dist/extension.js`. Open this directory in VS Code and press
<kbd>F5</kbd> to try it.
