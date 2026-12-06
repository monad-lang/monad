# Command-line reference

`monad <command> --help` prints each command's own surface, and
`monad --help` (or `monad help`) prints the command list below. This page
says the same thing in a readable order; when the two disagree, the binary
is right.

The parser is the `clap` mote's `#[derive Cli]`, so:

- `--help`/`-h` and `--version`/`-V` work at every level.
- A long option may take its value as a separate argument
  (`--output name`) or joined with `=` (`--output=name`). A **flag** that
  does not take a value rejects the `=` form (`--verbose=false` is a
  usage error).
- Flags are position-independent: `monad build -v hello.mo` and
  `monad build hello.mo -v` are the same command.
- An unknown command or flag is a usage error on stderr with **exit code
  2**; an argv that names no command also exits 2, with the usage screen.
- `monad s` is the short spelling of `monad script`.

## Commands

| Command | What it does |
|---|---|
| [`build`](#build) | Compile a `.mo` source file, or a mote, to a native binary |
| [`install`](#install) | Build a release binary and install it under `$MONAD_HOME/bin` |
| [`run`](#run) | Compile and execute a source file |
| [`script`](#script) | Build and run a named `[[script]]` (alias: `s`) |
| [`eval`](#eval) | Evaluate a source file with the built-in interpreter (pure programs) |
| [`repl`](#repl) | Interactive read-eval-print loop on stdin/stdout |
| [`pretty`](#pretty) | Parse and pretty-print a source file |
| [`fmt`](#fmt) | Format source files in place, or verify them with `--check` |
| [`check`](#check) | Parse and typecheck source files, with no execution |
| [`test`](#test) | Compile and run each file's own `#[test]` defs |
| [`clean`](#clean) | Remove build output, keeping the store |
| [`gc`](#gc) | Remove store entries the named files cannot reach |
| [`store`](#store) | List the store, or check its entries |
| [`fetch`](#fetch) | Resolve git dependencies into the cache and write `mote.lock` |
| [`update`](#update) | Re-resolve every git pin, then write `mote.lock` |
| [`doc`](#doc) | Generate an API reference for the named motes from their sources |
| [`kernels`](#kernels) | List each `#[kernel]`: its MLIR signature, C ABI, and whether it compiles as one |
| [`print-targets`](#print-targets) | List the triples `--target` accepts and what this llc can build for |
| [`lsp`](#lsp) | Speak the Language Server Protocol on stdin/stdout |
| [`version`](#version) | Print the git commit this binary was built from |

Several commands share the same *path* conventions, explained once
[below](#paths-and-the-enclosing-mote).

## build

```text
monad build [<path>] [name] [options]
```

Compile a `.mo` source file, or a mote, to a native binary. This verb was
called `monad compile` until 2026-09-29; there is no alias.

| Option | Meaning |
|---|---|
| `-o, --output <NAME>` | output name (the first positional `name`, when given, is the legacy spelling of this) |
| `--bin <NAME>` | pick one `[[bin]]` target when several exist |
| `--target <TRIPLE>` | build for another target (`monad print-targets` lists the spellings) |
| `--gpu-chip <CHIP>` | compile GPU-ready kernels for an NVIDIA chip (e.g. `sm_75`); same as `MONAD_GPU_CHIP`, and the flag wins |
| `--target-dir <DIR>` | where the store and output directories live |
| `-v, --verbose` | print each module as it loads and one line per stage |
| `-g, --debug` | emit DWARF debug info |
| `--release` | build without debug info |
| `--no-cache` | compile for real, reading and writing no store entry |
| `--no-kernel-cache` | recompile each `#[kernel]` instead of reusing a cached object (`--no-cache` implies it) |
| `--locked` | fail when a dependency's pin no longer matches `mote.lock` |
| `--offline` | accepted and ignored: build never uses the network |

Debug info is **on by default**; `--release` opts out, and an explicit
`--debug` opts back in. A **relative** output name lands inside the
target directory — use an absolute `-o` when you want the binary
somewhere specific (see
[Where the binary lands](./compiling.md#where-the-binary-lands)).

`MONAD_KERNEL=off` makes every `#[kernel]` compile as its ordinary Monad
body — the reference body — instead of through the MLIR toolchain. It also
bypasses the build cache, so the same source can be built both ways and the
two binaries compared; that is the MLIR differential harness's oracle.

`MONAD_GPU_CHIP=sm_75` (or `--gpu-chip sm_75`) makes each GPU-ready
`#[kernel]` compile to PTX for that device instead of to a CPU object. The
chip must not be newer than the GPU it will run on; scripts derive it from
`nvidia-smi --query-gpu=compute_cap`. A kernel that is not GPU-ready (a
scalar result, more than eight C parameters, an unsupported scalar or buffer
element type) still compiles on the CPU and says so. The value is part of
the build cache key, so a GPU build can never be served a CPU artifact; use
the environment variable (not the flag) if `monad gc` shares the store.

Execution goes through the CUDA **driver** API, loaded at run time with
`dlopen("libcuda.so.1")` — no CUDA toolkit and no `ptxas` are involved.
Every distinct host buffer is copied to the device before the launch and
back after it, so a GPU build is correct but not a zero-copy API; the binary
exits with a clear message if the driver cannot be loaded. `MONAD_CUDA_LIB`
names one driver library and disables the built-in search path.

## install

```text
monad install [<path>] [options]
```

Build a **release** binary (no debug info) by the same cached path as
`build`, then install it to `$MONAD_HOME/bin/<name>`. `MONAD_HOME`
defaults to `$HOME/.monad`, so the binary lands beside the compiler in
the layout `monadup` uses. The destination is written as `<dest>.tmp`
and moved into place, so an existing file **or symlink** at the
destination is replaced atomically — `cp` alone would write through a
monadup-managed `bin/monad` symlink.

A mote directory installs its `[[bin]]` target under its own name; a
single `.mo` file has no name of its own and therefore needs
`-o <name>`.

| Option | Meaning |
|---|---|
| `-o, --output <NAME>` | installed name (required for a source file) |
| `--bin <NAME>` | pick one `[[bin]]` target |
| `--target <TRIPLE>` | build for another target |
| `-v, --verbose` | print each module as it loads |
| `--no-cache` | compile for real, reading and writing no store entry |

## run

```text
monad run <path> [--] [args...]
```

Compile and then execute. Everything after `<path>` is the compiled
program's own argv; flag-like arguments (`-x`, `--weird`) must follow
`--`, plain words are forwarded without it. The program's exit code
becomes `monad`'s.

| Option | Meaning |
|---|---|
| `-v, --verbose` | print each module as it loads |
| `-g, --debug` | emit DWARF debug info |
| `--release` | build without debug info |

## script

```text
monad script [<name>] [--] [args...]
```

Build and run a named `[[script]]` declared in the nearest `mote.toml`
(or a workspace root's); `scripts/` is the usual home. `monad s` is the
short spelling.

| Option | Meaning |
|---|---|
| `--list` | list scripts (`mote/script -> path`) instead of running one |
| `-w, --workspace` | also search the workspace's member motes |
| `--watch` | rebuild and rerun whenever a file in the script's tree changes (see [Watching Files](./compiling.md)) |
| `--mote <NAME>` | resolve the closure through that member instead of the script's own manifest |
| `--target-dir <DIR>` | where the store and output directories live |
| `-v, --verbose` | print each module as it loads |
| `-g, --debug` | emit DWARF debug info |
| `--release` | build without debug info |
| `--no-cache` | compile for real, reading and writing no store entry |

## asset

```text
monad asset [<name>] [--list] [--dry-run] [--force] [--verify]
```

Generate or fetch a declared `[[asset]]` — content the toolchain produces or
downloads rather than compiles. Its store key is a hash of its INPUTS (for a
`generated` asset) or of its pinned content (for a `fetched` one), so a second
build of unchanged inputs is a hit that runs nothing. See
[Assets](./compiling.md#assets) for the manifest table and the two addressing
rules.

| Option | Meaning |
|---|---|
| `--list` | list the declared assets and their outputs instead of building one |
| `--dry-run` | print the key and outputs a build would use, writing nothing |
| `--force` | run the generator (or re-download) even when the store has the entry |
| `--verify` | check each present entry's structure instead of building |
| `--target-dir <DIR>` | where the store and output directories live |
| `--mote <NAME>` | read that mote's manifest instead of the nearest one |

## eval

```text
monad eval <path>
```

Evaluate a `.mo` source file with the built-in interpreter. **Pure
programs only** — no file I/O, no processes.

| Option | Meaning |
|---|---|
| `-v, --verbose` | print each module as it loads |

## repl

```text
monad repl
```

Interactive read-eval-print loop over the same interpreter (pure
programs only). Expressions print `value : type`; declarations
(`def`/`type`/`struct`/`class`/`instance`/`use`/`open`) persist in the
session. `:help`, `:quit`, `:reset`, `:type <expr>`; a `def` body may
continue on the next line. Prompts go to stderr, results and
diagnostics to stdout; EOF or `:quit` leaves.

## pretty

```text
monad pretty <path>
```

Parse and pretty-print a `.mo` source file.

## fmt

```text
monad fmt [<path>...] [options]
```

Canonicalize whitespace and indentation. Tokens are never reordered or
rewritten, comments are preserved verbatim, and the author's line
breaks are kept.

| Option | Meaning |
|---|---|
| `--check` | exit 1 if any file would change |
| `--diff` | print a unified diff instead of writing |
| `--stdin` | read a whole module from stdin and write it to stdout (with `--check`/`--diff`, diagnostics go to stderr) |
| `-w, --workspace` | format every mote in the enclosing workspace |
| `-v, --verbose` | print each changed file |

## check

```text
monad check [<path>...] [options]
```

Parse and typecheck `.mo` source files; no execution.

**Only the paths you name are type-checked — not their dependencies.** A named
file is checked against each dependency's *declared signatures*; the
dependency's own def bodies are not re-checked. So a broken def in a module you
import passes `monad check <your-file>` and fails `monad build`, whose error
names a def you never touched. When you have changed a shared module, check its
**directory** (`monad check motes/mymote`) or the whole workspace with
`--workspace`; a single-file check is for iterating on that file.

| Option | Meaning |
|---|---|
| `-w, --workspace` | check every mote in the enclosing workspace |
| `-v, --verbose` | print a per-declaration progress trace |
| `--no-cache` | skip the check cache (or `MONAD_NO_CACHE`) |
| `--locked` | fail when a dependency's pin no longer matches `mote.lock` |
| `--target-dir <DIR>` | where the check cache lives |
| `--offline` | accepted and ignored: check never uses the network |

Results are cached under `<target-dir>/check` for multi-file runs,
keyed on the file, its mote's whole declared closure, and the running
compiler; a single-file run always does the work.

The affine usage rule always runs: a binder used twice without a `Copy`
instance is an error. A mote can opt into warnings for migration with
`[affine] mode = "warn"` in its `mote.toml`; there is no off switch (see
[Linear Types](./linear-types.md)).

## test

```text
monad test [<path>...] [options]
```

Compile and run each file's own `#[test]` defs as a native binary. A
file with no `#[test]`s is skipped, not failed. A file that defines its
own `main` is fine: that `main` is renamed out of the way and the
generated test driver becomes the entry point. With no path, the mote
containing the working directory is tested; its `[mote] targets` decides
which `[[bin]]` roots are native-testable.

| Option | Meaning |
|---|---|
| `-w, --workspace` | test every mote in the enclosing workspace |
| `-v, --verbose` | print per-file timing and module-cache statistics |
| `-j, --jobs <N>` | files in flight (default 4; `1` is the serial runner) |
| `--locked` | fail when a dependency's pin no longer matches `mote.lock` |
| `--no-cache` | skip the test cache |
| `--target-dir <DIR>` | where the test cache lives |
| `--offline` | accepted and ignored: test never uses the network |

## clean

```text
monad clean [options]
```

Remove build output, keeping the store: every output directory under
`<target-dir>` (the profile directories).

| Option | Meaning |
|---|---|
| `--all` | remove `<target-dir>` itself, the store included |
| `--target-dir <DIR>` | the target directory to clean |

## gc

```text
monad gc [<path>...] [options]
```

Remove store entries the named files cannot reach. Dry run by default;
`--apply` removes them. Refuses to remove **anything** when it cannot
derive a complete reachable set, because an incomplete one would delete
the store itself.

| Option | Meaning |
|---|---|
| `--apply` | remove the entries (dry run by default) |
| `-w, --workspace` | consider every mote in the enclosing workspace |
| `--target-dir <DIR>` | where the store lives |

## store

```text
monad store <sub> [options]
```

List the store (`ls`), or check its entries (`verify`). Each line is
`<kind> <key> <bytes> <state>`; an artifact is its binary **and** its
IR. `verify` is structural: an entry records neither the file nor the
sources behind it, so it checks that an entry is complete and readable,
not that its key is the right key. It exits non-zero on any incomplete
entry.

| Option | Meaning |
|---|---|
| `--target-dir <DIR>` | where the store lives |

## fetch

```text
monad fetch [<dir>] [options]
```

Resolve git dependencies into `$MONAD_HOME/cache/git` and write
`mote.lock`. The only verb that uses the network. `fetch` keeps the
commit `mote.lock` already names, so a tag that moved upstream does not
change a locked build; `fetch` is the one to run after a manifest edit.

| Option | Meaning |
|---|---|
| `--offline` | use only what is already cached; a missing mirror is an error naming the URL |

## update

```text
monad update [<dir>] [options]
```

Like `fetch`, but re-resolve every tag/branch/HEAD pin. Writes
`mote.lock` from scratch.

| Option | Meaning |
|---|---|
| `--offline` | use only what is already cached; a missing mirror is an error naming the URL |

## doc

```text
monad doc [<mote>...] [options]
```

Generate an API reference from the motes' own sources. Each mote is its own
small site under the output directory: `<mote>/index.html` (the mote's `lib`
doc and its module list) and one page per module at `<mote>/<module>.html`,
plus an `index.html` hub linking every mote and the `docgen.css` stylesheet
every page links. monad-lang.org publishes the same layout under
`/motes/docs/` (`/motes/docs/init/` for `init`). Each `pub`
declaration gets its signature and its `///` doc comment, rendered as
markdown. The pages are written through the site generator's link gate, so a
reference that links to a module with no page fails the build instead of
shipping a 404. A declaration's anchor is its source spelling:
`<kind>.<name>` (`def.List.map`, `struct.Point`).

With no mote named, the enclosing mote (`.`) is documented, the same default
`check` and `test` take.

| Option | Meaning |
|---|---|
| `-o, --output <DIR>` | the output root the `api/` tree is written under (default `target/docs`) |
| `--include-private` | include package-private and `priv` declarations, not just `pub` |

`monad doc` is the compiler's spelling of the same generator the standalone
`docgen` binary runs (`motes/docgen`); the site build uses it too, and
[The Standard Library](./stdlib.md) links to its output.

## kernels

```text
monad kernels <file-or-mote> [-v] [--probe-dir DIR] [--gpu-dir DIR]
```

One line per `#[kernel]` def: its MLIR signature, its C ABI, and `ok` when
`build` will compile it through MLIR. A kernel that is not ready is listed
with the diagnostics that keep it an ordinary function; that is not an
error, and `build` still compiles it, as its plain body. Nothing is
compiled.

`--probe-dir DIR` writes `<stem>.probe.mlir` for each ready kernel: the
kernel's own function plus a zero-argument `<stem>__probe` that allocates
and fills its buffers, calls it, and returns one scalar. `scripts/check-mlir-probes.sh`
lowers those files and runs them under `mlir-runner`, which is how a kernel's
numbers are asserted without linking. A kernel whose shape the runner cannot
print (`f64`, rank-2 buffers) is skipped with a line saying so.

A kernel whose whole body is one
`Tensor.matmul_kernel a b (Shared.of c) m k n` call followed by `IO.pure c`
(the kernel ABI `motes/tensor/src/kernel.mo` provides; the host-facing
`Tensor.matmul_into` is pure and not a kernel body) is lowered as a rank-2
`linalg.matmul` and tiled by a transform-dialect schedule instead of as
counted walks. `monad kernels` marks it
`[structured]`. The tile size and pass order were measured, not guessed;
`scripts/check-mlir-linalg.sh` builds the naive and structured forms of the
same matmul, asserts the structured artifacts really carry `linalg.matmul`
and the schedule, and (`--require-win`, manual) requires the structured arm
to be faster. Any other body, or a structured lowering that fails, falls
back to the ordinary scalar kernel object — the build log says which, and
the C ABI is the same either way.

`--gpu-dir DIR` writes `<stem>.gpu.mlir` for each GPU-ready kernel — a
`module attributes {gpu.container_module}` holding the device
`gpu.module`/`gpu.func` and a host `<stem>__launch` function with the
`gpu.launch_func`. The outermost counted walk becomes a one-dimensional grid
(128 threads per block, guarded by `gid < n`); inner walks stay `scf.for`.
`scripts/check-mlir-ptx.sh` lowers those modules through the pinned NVVM
pipeline and compares the PTX text with a checked-in golden.
`gpu-module-to-binary{format=isa}` emits PTX directly, so **no `ptxas`, no
CUDA toolkit and no GPU** are needed; a scalar-returning kernel (a PTX entry
point cannot hand a value back) is skipped with a line saying so.

`monad build --gpu-chip CHIP` (or `MONAD_GPU_CHIP=CHIP`) turns that text into
an executable: the PTX is embedded in the kernel's object, whose host
function keeps the kernel's own symbol and C ABI, and a launch calls
`runtime/src/cuda_shim.c` to load the module and copy each `Buf` payload to
and from the device. `scripts/check-gpu-execution.sh` builds
`motes/kernel_gpu_example/` on a machine with a device and compares device
saxpy and matmul against their ordinary Monad loops; it prints `SKIP` and
exits 0 where there is no device.

## print-targets

```text
monad print-targets
```

List the triples `--target` accepts, and what this llc can build for.
Each is the spelling the emitter writes; `(llc ...)` adds the argv when
llc needs more than the triple to select the target. A `--target` name
whose architecture this llc does not register is rejected by name.

## lsp

```text
monad lsp
```

Speak the Language Server Protocol on stdin and stdout, until stdin
ends. Started by an editor, which is told nothing else: no arguments, no
flags.

## version

```text
monad version
```

Print the git commit this binary was built from.

## Paths and the enclosing mote

`build`, `check`, `test`, `fmt` and `gc` take the same path forms:

- A **directory** is expanded recursively to its `*.mo` files; hidden
  directories (`.devenv`, `.git`) are skipped by every walk.
- With **no path**, the mote containing the working directory is used;
  with no mote above the working directory the command says so and exits
  1, rather than reporting a pass for having done nothing.
- `-w`/`--workspace` covers every mote in the enclosing workspace (only
  directories that **are** motes: `examples/` has no manifest).

`build`/`check`/`test` verify `mote.lock` before compiling and take
`--locked`, which also fails when a dependency's declared
tag/branch/rev no longer matches the lock. They accept `--offline` too,
and ignore it: they never use the network. `clean`, `gc` and `store`
take the same `--target-dir <dir>` flag as `build`; without it the
config and the default decide where the store and output directories
live.
