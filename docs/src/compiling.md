# Compiling and Running

Monad compiles to native binaries through LLVM. The compiler is **written in
Monad**, lives in `lang/`, and compiles itself.

To run a program you compile it and execute the binary — `monad run` does both
in one step. There is also `monad eval`, a built-in interpreter, but only eight
pure natives are wired into it, so it is a tool for arithmetic-and-strings
programs rather than a way to run real ones.

## Getting a Compiler

The compiler is written in the language it compiles, so the first one has to
come from somewhere else. That is what the Rust [bootstrap
host](./bootstrap-host.md) is for:

```bash
cargo build --manifest-path rust/Cargo.toml --release
cargo run --manifest-path rust/Cargo.toml --release -- run cli/src/main.mo build cli/src/main.mo -o "$PWD/monad"
```

That produces `monad`, a native binary that needs nothing else. Everything below
uses it.

The compiler is also expected to build with the **last published nightly**:
CI's `scripts/ci-self-compile.sh` compiles `cli/src/main.mo` with it before
running the built binary's own check. New language or native support therefore
lands in two steps — support first, use in the compiler's own sources after a
nightly containing it exists. `AGENTS.md`'s "Bootstrap compatibility" section
has the rule.

The absolute `-o` is not decoration. A relative output name is resolved against
the compiler's default output directory, `/tmp/monad_out_<pid>` — see
[Where the binary lands](#where-the-binary-lands).

You will also need `llc`, `clang`, and the Boehm GC development files on the
system — `devenv shell` provides all three.

### Or install a nightly

Every push to `main` publishes a prerelease, and `monadup` installs one:

```bash
curl -fsSL https://monad-lang.org/install | bash
export PATH="$HOME/.monad/bin:$PATH"
monadup default       # install the latest nightly and make it active
monadup doctor        # check the compiler and the LLVM/GC build prerequisites
monad version
```

`monadup list` / `use <tag>` / `update` / `uninstall <tag>` manage the installed
set under `~/.monad`. `monadup env` prints the resolved environment,
`monadup doctor --json` is a machine-readable report, and
`monadup new <name> [--template bin|oak|moon|oak-moon]` scaffolds a project. The bootstrap stub needs `curl` and either `jq` or
`python3`; the installed binary parses JSON itself and needs only `curl` and
`tar`. When a release publishes a `<asset>.sha256` beside an artifact, both
the stub and the binary verify it with `sha256sum` or `shasum`.

> **The ELF is portable; the build toolchain is not bundled.** Linux binaries
> are fully static and the macOS one links only libSystem, so `monad`,
> `monadup`, `version` and `check` run on a plain machine. `monad build` /
> `run` / `test` still invoke `llc`, `clang`, `pkg-config` and Boehm GC from
> `PATH` — `monadup doctor` checks all of them and tells you what to install.

An install directory holds more than the compiler:

```
~/.monad/downloads/<tag>/
  monad-nightly-<platform>     the compiler
  commit.txt                   the commit it was built from
  init/  std/  llvm/  runtime/ the mote sources
  mote.toml                    those four, as a workspace
```

Those motes are what let you use the compiler on a program of your own —
`use std::map` and the C runtime both resolve out of that directory. Without
them, only a checkout of the compiler repository can compile anything. Nightlies
published before the sources asset existed install the binary alone and say so;
re-running `monadup install` adds the sources once a release ships them.

`MONAD_ROOT` points the compiler at a different set of sources, for a root that
is not a monadup install (an unpacked copy, or a checkout):

```bash
MONAD_ROOT=/path/to/tree-with-init-std-runtime monad check
```

Three artifacts, per platform: `monad-nightly-<platform>` (the compiler),
`monadup-<platform>` (the toolchain manager), and `monad-src-<platform>.tar.gz`
(the sources above). `x86_64-linux` and
`aarch64-darwin` are built and verified on the platform they are for;
`aarch64-linux` and `riscv64-linux` are cross-built from `x86_64-linux` and
verified under QEMU, and riscv64 is **experimental**. `monadup` reads the
machine with `uname -sm` and installs that pair, falling back to `x86_64-linux`
on a platform no release has published — which is every tag older than the
platform.

## Your First Program

```monad
open IO {println}

def main (args : List String) : IO Unit := println "Hello, World!"
```

```bash
monad run hello.mo
```

```
Hello, World!
```

Or compile it and keep the binary — with an absolute output path, for the reason
just above:

```bash
monad build hello.mo -o "$PWD/hello"
./hello
```

## The Commands

The full surface — every command, flag and exit code — is the
[Command-line Reference](./cli.md); `monad <command> --help` prints each
command's own options. The verbs a build touches:

- `monad build [<path>]` — compile a `.mo` file, or a mote's `[[bin]]`
  target, to a native binary. `monad build cli` builds `cli/src/main.mo`
  as `monad`. A mote that declares no `[[bin]]` table has one target
  anyway — `src/main.mo`, named after the mote — and a library mote
  that declares none and has no `src/main.mo` is refused rather than
  guessed at. `--bin <name>` picks one when several `[[bin]]` targets
  exist on disk. With no `<path>`, builds the mote containing the
  working directory. This verb was called `monad compile` until
  2026-09-29; there is no alias.
- `monad install [<path>]` — build a **release** binary (no debug info)
  by the same cached path, then install it atomically to
  `$MONAD_HOME/bin/<name>`.
- `monad run <path> [--] [args...]` — compile and execute; everything
  after `<path>` is the compiled program's own argv, and its exit code
  becomes `monad`'s.
- `monad check [<path>...]` / `monad test [<path>...]` — parse and
  typecheck (no execution), or compile and run each file's own
  `#[test]` defs. Both take the same path forms as each other, verify
  `mote.lock` before compiling (`--locked` fails when a dependency's
  declared tag/branch/rev no longer matches the lock), and accept
  `--offline`, ignoring it: they never use the network.

## WebAssembly

Two profiles ride the same LLVM backend:

| Profile | Triple | Runtime | Host |
|---|---|---|---|
| wasi | `wasm32-unknown-wasip1` | wasi-libc, wasm32-unknown-wasip1 | wasmtime, Node |
| web | `wasm32-unknown-unknown` | freestanding, JS imports (`monad` module) | `WebAssembly.instantiate` |

```bash
monad build --target wasm32-unknown-wasip1 fixtures/wasm/fib.mo -o fib.wasm
wasmtime fib.wasm

monad build --target wasm32-unknown-unknown fixtures/wasm/hello.mo -o hello.wasm
node wasm/web/smoke/smoke.mjs hello.wasm
```

The **web** profile is freestanding: it links `-nostdlib`, has no sysroot and
needs no wasi-sdk, so `WASI_SDK_PATH` is not required. The C compiler is
`MONAD_WEB_CC` if set, else `$WASI_SDK_PATH/bin/clang` when that is set, else
the host `clang` (plus `wasm-ld`). A nixpkgs **wrapped** clang injects
hardening flags the wasm target rejects; point `MONAD_WEB_CC` at
`clang-unwrapped` there (the dev shell's gate does).

The **wasi** profile needs `WASI_SDK_PATH` to name a wasi-sdk installation
(the directory containing `bin/clang` and `share/wasi-sysroot`); `devenv.nix`
pins one. The output name gets `.wasm` when it does not already end in it.

There is no Boehm GC on wasm32. On wasi the runtime uses `malloc` and never
frees, so one-shot programs are the supported shape. On web the runtime
has its own conservative mark-sweep collector (`runtime/src/gc_wasm.c`).
It collects when an `#[export "c"]` call returns to JS, so an event-driven
app stays bounded; a `main` that never returns cannot be collected. On web,
heap exhaustion calls the host's `oom` import (a diagnostic) and traps, and
`web_wasm::Memory` exposes the committed/used sizes.

A reachable native the target cannot serve is a compile error naming the
native and the target, not a link failure or a trap. The wasm profiles omit
OS threads/processes/sockets/files (`fork_io`, `exec_cmd`, `tcp_*`, `file_exists`,
`get_env`, `stream_open` -- so `IO.read_file`/`write_file` too, ...); the web profile additionally omits C-library
float formatting (`f64_to_string`, `f64_of_string`). Console I/O (`IO.println`,
`IO.write_stdout`, `IO.read_line`) and `std_fd`/`stream_read`/`stream_write`
are available on both.

## Windows x86_64 (experimental)

`--target x86_64-pc-windows-gnu` cross-compiles to a self-contained PE32+
`.exe` from a Linux or macOS host. The output name gets `.exe` when it does not
already end in it.

```bash
monad build prog.mo --target x86_64-pc-windows-gnu -o prog
```

This is an **output** target: the compiler runs here and emits for Windows.
Compiling *on* Windows is not supported. The target is **core only** -- the
allocator, console I/O on fds 0/1/2, the clock and `IO.sleep`, the `std` sys
floor (file existence/size/listing, environment) and `process_id`. Threads,
processes, sockets and file streams are named compile errors, never link
failures. The cross C compiler is `MONAD_WINDOWS_CC` (default
`x86_64-w64-mingw32-gcc`, which must also be able to find a mingw build of
Boehm GC); `nix build .#monad-windows` wires that up for you.

See [Windows (experimental)](./windows.md) for the full subset, the refusal
table, and how the target is verified.

Running `monad` with no arguments prints the usage screen and exits 2.

Flags are position-independent — `monad build -v hello.mo` and
`monad build hello.mo -v` are the same command. A long option takes its value
either as a separate argument (`--output NAME`) or joined with `=`
(`--output=NAME`); a valueless flag rejects the `=` form.

`monad test` with no paths covers the mote containing the working directory, so
it enumerates that mote's sources; `--workspace` covers every member. Pass
explicit paths for anything else. With no paths and no mote above the working
directory it says so and exits 1, exactly as `check` does — there is nothing to
test, and reporting a pass for it would read as one. Resolution keys off the mote doing the `use`,
so an invocation from inside a mote finds its own `init`/`std` dependencies —
there is no need to run it from the workspace root.

> **`monad test` reads each driver's failure count from a result file the
> driver itself writes**, not from its exit code, so a file's test count is no
> longer capped at 255. Every file in the corpus runs self-hosted; CI's sweep
> carries no exclusion list.

> **`monad eval` and `monad repl` are not general interpreters.** Their shared
> native table covers the pure integer and string primitives (arithmetic,
> comparison, conversion, and the `String` operations); IO, files, processes,
> environment access and concurrency are not wired, so a program that reaches
> them stops with `unknown native`. `eval` evaluates the file's `main` and
> prints `Eval result <value>`; use `monad run` for a real program.

### The REPL

`monad repl` is an interactive loop over the same evaluator (`eval::run`,
shared with `monad eval` and the web REPL at `/try`). It has no line editing
or history, and it does not trap interrupts: a runaway expression has to be
stopped with Ctrl-C at the shell. Prompts go to stderr; results and
diagnostics go to stdout (the CLI's convention), so a scripted session can
pipe stdin and diff stdout.

```text
$ monad repl
Monad (self-hosted) -- type :help for commands
>> 2 + 3
5 : I64
>> def twice (n : I64) : I64 := n + n
ok
>> twice 21
42 : I64
>> use init::foldable {}
ok
>> :type twice
twice : (I64 -> I64)
>> :quit
```

Expressions are evaluated against the declarations entered so far and are
never kept; `def`/`type`/`struct`/`class`/`instance`/`use`/`open` inputs join
the session only after they check cleanly, and a rejected definition leaves
every earlier one intact. `use` is an ordinary declaration, resolved through
the standard filesystem loader (so `use init::list`, a `std` module, or a
mote in the workspace all work as they do under `monad check`). `:help`
lists the commands, `:reset` forgets every definition, and `:type <expr>`
prints an expression's type without evaluating it. A `def` whose body starts
on the next line continues on the `.. ` prompt.

### Where the binary lands

`build` resolves the output name against the **target directory**: the nearest
`[build] target-dir` in a `.monad/config.toml` above the source, else plain
`target/`. `MONAD_TARGET_DIR` overrides that, and `--target-dir` overrides
both. The setting lives in the **tool's** config rather than in a mote's
`mote.toml`: where output goes is not a property of the thing being built, and
a script-mode file in no mote at all still needs an answer. This repository
holds two toolchains, so it names their output apart: cargo's is `rust/target/`
and monad's is `target-monad/` — they must not eat each other, because a
`cargo clean` must not delete a monad binary.

Debug info is on by default, so a plain build is a `debug` build:

```bash
monad build hello.mo -o hello            # -> target-monad/debug/hello
monad build hello.mo -o hello --release  # -> target-monad/release/hello
monad build hello.mo -o "$PWD/hello"     # -> ./hello
```

An **absolute** output name replaces the directory outright; a relative one —
including one with slashes in it — is placed inside it, because `-o` is a NAME,
not a path. A relative name that looks like a path is nested rather than
rejected:

```bash
monad build hello.mo -o sub/hello        # -> target-monad/debug/sub/hello
```

This surprises everyone once. When you want the binary somewhere specific, say
so with an absolute path.

`monad run` is the exception: it compiles to `/tmp/monad_out_<pid>`, the pid
being there so parallel invocations cannot collide.

### The build cache

Artifacts are **input-addressed**. `build` hashes the source file's own bytes,
its mote's whole declared closure, the compiler binary itself, the profile and
the target triple, and if the store already holds a binary under that hash it
copies it out instead of compiling — so rebuilding an unchanged tree is a file
copy, not a build, and `cached: <dest> (<hash>)` is what a hit prints.

The file's bytes are in the key because the closure alone does not name the
file. A `.mo` with no `mote.toml` above it roots at the directory it sits in, so
`one.mo` and `two.mo` side by side share a root and a closure digest — keyed on
that alone they shared an entry, and building `two.mo` after `one.mo` printed
`cached:` and handed back `one`'s binary. The directory is still hashed as well,
since a file's siblings are reachable from it and its `#![mote {…}]` dependency
list is a property of the file, not of the tree above it.

The key is the whole name: nothing you type with `-o` is part of it. Keeping that
true took a fix upstream of the cache. The intermediate `.ll` used to be named
after `-o`, and `llc` records its input file's name in the object it emits, so
two builds of one unchanged source under two output names differed by a byte.
The IR is now named by the cache key and kept in the store
(`<target-dir>/store/<hash>.ll`), which makes the artifact a function of the key
alone; the `.ll` your `-o` implies is still written beside the binary as a
convenience copy, for anyone reading the IR by hand. A cache hit writes it too —
from the copy in the store, and only when the bytes there differ — so a build
leaves the same two files behind whether or not it had to compile.

`check` caches the same way, one entry per file, under
`<target-dir>/check/<hash>`: a corpus check that takes minutes cold takes about
a second warm, and a hit replays the recorded output byte for byte.

Two properties are worth knowing before you trust it. The key covers the
compiler as well, so editing the compiler invalidates everything it built —
and where an input cannot be determined the cache turns itself **off** rather
than answering from a weaker key, because a stale binary is worse than a slow
build. On Darwin that is every build: one of the key's inputs is the running
compiler's own bytes, read from `/proc/<pid>/exe`, and a platform with no procfs
has no such input at all. `monad store` and `monad gc` are inert there for the
same reason. And the key is coarse by direction, not by accident: it covers the
file's entire declared closure, so a one-line edit can re-check more files than
it changed. Anything that needs the real work to happen — a gate that inspects
the emitted IR, say — says so with one of two switches, which mean the same
thing: nothing is read, and nothing is written.

```bash
monad build hello.mo --no-cache
MONAD_NO_CACHE=1 monad check init std
```

`--verbose` on `check` turns the cache off too: its trace is a record of what
the checker did, and a replayed entry has no trace to show.

### Assets

An **asset** is content that is neither a compiled binary nor a source file:
generated JavaScript, a pinned font, a stylesheet produced from a template.
Neither `[[bin]]` nor `[[script]]` can express it, and hand-copying it into a
project is how it goes stale. An `[[asset]]` declares it so the store can
address it.

```toml
[[asset]]
name = "web"                              # the verb name and the db/ slug
generator = "scripts/gen-web-js.mo"       # how it is produced ...
outputs = ["dist/web.js", "dist/web_runtime.js", "dist/float_format.js"]
inputs = ["scripts/build.mo"]             # extra files its key covers

[[asset]]
name = "font"
url = "https://example.test/inter.woff2"  # ... or where it is fetched from
sha256 = "2cf24dba5fb0a30e26e83b2ac5b9e29e1b161e5c1fa7425e73043362938b9824"
output = "dist/inter.woff2"
```

```bash
monad asset --list              # what the manifest declares
monad asset web --dry-run       # the key a build WOULD use; writes nothing
monad asset web                 # generate, store, and materialise into dist/
monad asset web --verify        # is the stored entry intact?
monad asset web --force         # regenerate even on a store hit
```

The two kinds are addressed differently, and the difference is the design.

A **generated** asset is input-addressed: its key hashes the generator, the
mote's whole compile closure, the compiler itself, the command line, and every
declared `inputs` file. It cannot be content-addressed, because the only way to
learn its bytes is to run the generator — an address you can compute only by
doing the work is not an address. Editing the generator, a dependency or the
compiler moves the key, so an upgrade cannot leave an old artifact in place.

A **fetched** asset is content-addressed: the manifest's `sha256` pin *is* the
key, so the address is known from the manifest alone, before anything is
downloaded. A fetch with no pin is **refused when the manifest is read** — bytes
under an address that does not determine them are the one thing the store must
never hold — and downloaded bytes that do not match the pin are refused and
removed rather than stored, so "present in the store" keeps meaning "verified".

Entries live under `<target-dir>/asset/<key>/` as a directory, because one
generator commonly emits a family that must stay in lockstep. The key's
preimage is recorded at `<target-dir>/db/<key>.json` — the generator command, every
source and its digest, and the declared outputs — so `monad store verify` can
explain an entry rather than only count it. `monad gc` and `monad clean` treat
`asset/` as a store kind, so `clean` never removes it and `gc` sees it.

### Kernels

A `#[kernel]` def is compiled through MLIR (`mlir-opt`, `mlir-translate`,
`llc`) into an object the final link takes beside the program's own. Those
objects are **content-addressed too**, and live in the store as their own kind:

```
<target-dir>/kernel/<key>.mlir       the emitted MLIR text
<target-dir>/kernel/<key>.llvm.mlir  mlir-opt's output
<target-dir>/kernel/<key>.ll
<target-dir>/kernel/<key>.o          the object the link takes
```

The key hashes the rendered MLIR, the pass pipeline, the target triple and
**both toolchains' version lines**, so a toolchain upgrade cannot serve one
`mlir-opt`'s object as another's. One compile leaves four files under one key,
and `monad store ls` reports them as a single entry.

`--no-cache` (or `monad build --no-cache`) writes them beside the output as
scratch instead, and `--no-kernel-cache` keeps them there as readable
stem-named artifacts for debugging a pipeline.

`kernel/` is a store kind, so `monad clean` leaves it alone and `monad store
ls`/`verify` see it. `monad gc` does **not** sweep it, and says so: a kernel
key derives from the emitted MLIR and the tool versions, neither of which `gc`
can compute without running the emitter and probing the tools — and removing
on a set that cannot be derived is how a gc deletes what the next build needs.
`monad clean --all` is the reclaim path.

### Debug info and `--release`

DWARF debug info is emitted **by default**, with a distinct source location per
term. `--release` turns it off; an explicit `--debug`/`-g` turns it back on and
wins over `--release` in either order.

The cost of debug info is real: every module is re-parsed with source positions
before codegen. Pass `--release` for a build you are not going to debug — the
nightly and the CI bootstrap both do.

### Optimization level and `MONAD_OPT_LEVEL`

Every build passes `-O<level>` to both `llc` (the program's IR) and `clang`
(the C runtime). The default is `-O2`, so a `--release` build is optimized
without any extra flag; before this, `llc` merely happened to default to
`-O2` while the runtime was always compiled at `-O0`.

`MONAD_OPT_LEVEL` overrides the level with one of `0`, `1`, `2`, `3`, `s` or
`z`; any other value fails the build with a clear error rather than being
passed through to the toolchain. The variable is folded into the build cache
key, so switching levels never serves an artifact built at another level.

### `--verbose`

`--verbose`/`-v` is accepted by every command that does work. It prints each
module as it loads (before loading it, so a hang names the culprit), one line per
pipeline stage, and the elapsed time for each:

```text
  loading module: lang.parser
-> stage: load + elaborate modules
   load + elaborate modules 1843ms
-> stage: typecheck target
```

Success and failure lines print with or without it. Colour comes from
`std.ansi`, which honours `NO_COLOR` (always off), then `FORCE_COLOR` (on), then
`TERM=dumb` (off). There is no tty check, so piped output is coloured unless you
set `NO_COLOR=1`.

### `monad version`

Prints the git commit the binary was built from. The hash is baked in **at link
time by the compiler that built it**, read from the working directory it was
invoked in — build outside a git checkout and you get `unknown`.

## `main` and Exit Codes

`main` may return `IO Unit`, or `I64` — in which case it becomes the process
exit code:

```monad,ignore
def main : I64 := 42
```

```bash
monad build main.mo -o "$PWD/main" && ./main; echo $?   # 42
```

It may also take the command line, which the C runtime builds from `argc`/`argv`:

```monad,ignore
def main (args : List String) : I64 := 0
```

## What the Pipeline Does

1. Parse and type-check the source — the same front end as `check`
2. Lower to the codegen IR and emit LLVM IR
3. Run `llc` to produce an object file
4. Link with `clang`, against the C runtime and `-lgc`

## Bootstrapping

Once you have a `monad` binary, it can build its own successor:

```bash
monad build cli/src/main.mo -o "$PWD/monad-next" --release
./monad-next check cli/src/main.mo
```

CI runs exactly this on every push, and the second step is the one with teeth:
`compile` succeeding only says `llc` and `clang` were happy with the emitted IR.
Making the result type-check the compiler's own source — the largest input in the
tree — exercises the whole front end.

The bootstrap has reached a fixpoint: the compiler compiles itself, that binary
compiles itself again, and the output is identical.

## Memory

Compiled binaries use the **Boehm conservative garbage collector**, and this is
explicitly a stopgap. [Memory Model](./memory-model.md) describes the intended
Owned/Region/Static model, what `Copy` and `Shared` mean for lifetimes, and
which parts are implemented today.

Every heap object carries a header with a refcount, and `monad_retain` /
`monad_release` exist — but codegen never emits calls to them, so before the GC
was added nothing was ever freed. Measured on `check cli/src/main.mo`, that meant
5.99 GiB allocated of which 98.24% was garbage, and compiling `cli/src/main.mo`
was OOM-killed at 29.7 GB.

So `monad_alloc` calls `GC_malloc`, string buffers go through `GC_malloc_atomic`
(so the collector does not scan text bytes and mistake them for pointers), and
`monad_release` deliberately does *not* free — that would corrupt the Boehm heap.
The refcount field is currently vestigial.

The intended replacement is for the compiler to track ownership through the
[affine usage rule](./linear-types.md) the language is designed around, at
which point the allocator gets real frees and the GC dependency goes away. The
first step of that is available now: a `MONAD_OWNERSHIP=1` build
routes monomorphic, non-`Copy` constructors through `calloc` and frees them with
generated `drop_<T>` glue at definition exits (unused binders only). Everything
else stays region-owned and leaks; the mode refuses any mote still in
`[affine] mode = "warn"`. See `plans/bootstrapping/ownership-regions-memory.md`.

## Fail-Fast Gates

Before emitting anything, the backend runs four validation passes over the
reachable declarations. Each exists because the silent miscompile it catches
actually shipped once:

| Gate | Catches |
|------|---------|
| unwired natives | a bodyless `#[native X]` where `X` is wired nowhere — would compile to a "return Unit" stub and SIGSEGV at run time |
| undesugared struct literals | a struct literal elaboration never desugared — it used to compile to a void placeholder; today codegen aborts in a deliberately named function instead |
| symbol collisions | two definitions sharing an LLVM symbol — one is silently dropped and its callers re-pointed at the other |
| undefined symbols | a call to a symbol nothing defines — otherwise surfaces as `llc: undefined value` at the end of a 15–25 minute self-compile, naming one symbol and no call site |

All four run only on reachable declarations, so a problem in dead code cannot
block a build that never touches it.

The **undefined symbols** gate is a backstop, and one case used to reach it
that should never have: a class-method call naming a method its class does not
declare (`Map.get` — `class Map` declares `empty`/`insert`/`lookup`/`delete`).
The resolver rewrites a class-method reference to a mangled name built from the
class's *declared* method list, so such a call produced a name nothing emits and
landed here as `call to undefined symbol(s): std.map::Map_BTreeMap_get` — a
symbol and no call site. The gate's own reasoning assumes a *successful*
resolution implies the definition exists; `class_method_ref`
(`lang/src/scope.mo`) now requires the qualifier's class to declare the method,
so that assumption holds and the call is rejected during typecheck instead,
naming the reference exactly as written (`unknown variable 'Map.get'`).

## Native Coverage

There are 171 natives declared across `init/` and `std/`. The backend wires `I64` arithmetic and
comparison, string operations, the file and directory natives, `get_env`,
`current_time`, `process_id`, `exec_cmd`, the five `tcp_*` socket natives
(`tcp_connect_timeout` is the connect primitive; blocking `tcp_connect` is
composed from it in `std/io.mo`), `std.stream`'s byte streams (including
`stream_poll` and `stream_set_timeout`), and `std.bytebuf`'s `ByteBuf`.

Not wired: the entire concurrency surface — see
[Concurrency](./concurrency.md). A program that reaches one of those fails to
compile with a clear message rather than producing a broken binary.

The `tcp_*` natives are wired here and nowhere else. The Rust bootstrap host has
no TCP implementation, so a socket test cannot run under `cargo run -- test`;
`motes/moon` and `motes/moose` are exercised by the self-hosted runner.

There is no longer a native that passes the compile-time gate and then fails
at run time. `eq_rec` (the `Eq.rec` J eliminator) was the last one: declared,
wired in neither backend, and reported as `unknown native` only when called,
so the declaration was deleted. J returns as an ordinary `#[proof]` def once
the checker can infer an `Eq` match's motive. A native in the *unwired*
concurrency surface still fails, but at compile time and by design (the gate
above).

A few natives are not written in C at all: `runtime/src/natives.mo` emits
LLVM IR directly for thirteen simple operations.

## Known Rough Edges

- Compiling a large program is slow — a full self-compile takes minutes.
- Deep recursion in compiled code can exhaust the stack; raise it with
  `ulimit -s` when compiling large inputs. A *self-tail-recursive* loop is
  the exception: the backend rewrites it into a back-edge, and that includes
  an `IO` loop written with `do`/`let x <- ...` (the do-bind is compiled
  direct-style, so the recursive call really is in tail position).
- `monad eval` and `monad repl` reach only the pure native table (above), so
  neither is a substitute for `monad run`; `monad repl` also re-checks the
  whole session on each input, which is fine for a scratchpad but not
  instantaneous for a large one.
- `monad test` compiles one driver binary per test file and runs it; a file
  whose tests reach a native the backend does not wire (the concurrency ones
  especially) is skipped with that reason rather than run.
- A relative `-o` lands in `/tmp/monad_out_<pid>` (above).
- A struct literal the checker cannot give a type to — most often one written
  directly under `return` — is rejected with *"cannot infer struct type"*.
  Annotate it (`{ … : Point }`) or bind it to an annotated local first.

See the [Maturity Matrix](./maturity.md).
