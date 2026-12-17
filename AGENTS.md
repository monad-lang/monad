# Monad Language Developer Guide

How to modify the Monad language codebase and write correct Monad code.

**All development happens in the current worktree directory.** Do not switch
to other worktrees (e.g. `../monad/`, `../monad-main/`) unless explicitly
instructed — they may target a different branch.

## Project Structure

```
monad/
├── rust/              # The Rust bootstrap host ("the Rust host")
│   ├── Cargo.toml     # cargo workspace root (members: core, rust-cli)
│   ├── core/          # Rust reference compiler/interpreter
│   │   └── src/
│   │       ├── parser.rs + parser/   # Lexer/parser
│   │       ├── core_check_module.rs  # Module type checker (with core_unify.rs)
│   │       ├── core_eval.rs          # Closure-based CoreTerm evaluator
│   │       ├── core_native.rs        # Native function dispatch + implementations
│   │       ├── lower_core_ir.rs      # Term -> CoreIr lowering
│   │       └── term/ + term.rs       # AST, modules, motes
│   └── rust-cli/      # `monad-rs`: the Rust host binary (cargo-run surface)
├── cli/               # The self-hosted compiler, written in Monad (`monad build cli`)
├── lang/              # Self-hosted compiler front end: parser, typecheck, module
├── codegen/           # LLVM backend by concern (emit, natives, validate, ...)
├── llvm/              # Self-hosted LLVM IR + linking (llc/clang via exec_cmd)
├── runtime/           # C runtime linked into every compiled binary (runtime.c)
├── build/             # Build orchestrator: input hashing, content store, cache
├── eval/              # The shared evaluator: `monad eval`, `monad repl`, and /try's engine
├── init/              # Pure, portable core mote (prelude, IO type, parser) — no deps
├── std/               # OS-specific side effects (io, process, path, map, test, ...)
├── motes/             # Monad packages (json, lsp, clap, toolkit, fmt, shuttle, mcp_client, ...)
├── examples/          # Example programs (not a mote — no manifest)
├── bench/             # Standalone .mo micro-benchmarks, #[test]-driven (not swept by check)
├── slow_tests/        # Real tests too slow for every-commit sweeps (not swept by check)
├── docs/              # mdBook (scripts/check-docs.sh type-checks its fences)
├── scripts/           # CI + dev scripts (build-self-hosted.sh, check-docs.sh, ...)
├── plans/             # Symlink to the external plans repo (design docs)
└── nix/ + flake.nix   # Packaging; CI pushes to monad-lang.cachix.org
```

## Compiler roles: Monad is the reference; the Rust host bootstraps

`monad` (the self-hosted compiler built from `cli/src/main.mo` on top of
`lang/` and `codegen/`) is the **reference implementation and the only
verification authority**. Every answer to "does this type-check?" comes
from `monad check` / `monad test`; every rule in this document describes
what the self-hosted checker does.

`monad-rs` / `rust/` is the **Rust bootstrap host**, and is second priority.
It exists to build the first rung of the self-hosted compiler and to serve
the bootstrap-window fallback (`bootstrap/nightly-floor.txt`). It must keep
**accepting the compiler-source surface** (`init std lang cli llvm runtime
build` and the compiler motes) so bootstrap works, but it is not required to
implement proof types, cubical semantics, level variables, affine usage or
the other rules the self-hosted checker owns. Where the two differ on
anything outside that surface, the self-hosted answer wins.

A proof mote may declare a host policy in its `mote.toml`:

```toml
[host]
verify = "declarations"
```

The Rust host then parses, resolves and registers the mote's declarations
but does not type-check proof bodies or proof terms; `#[proof]`-annotated
defs are treated the same way in every mote. `proofs/` opts in. This is an
**acceptance policy, not verification** — `monad check proofs` / the
self-hosted test sweep is the gate. Do not use it to hide checking in a mote
the compiler source depends on.

## Motes

`init/`, `std/`, `lang/`, `cli/`, `eval/`, and everything under `motes/` are
**motes** (Monad's packages). A mote's modules live in its `src/` directory; a `use`
path's first segment names the mote, the rest is the path within its `src/`
(`use codegen::emit {...}` reads `codegen/src/emit.mo`).

- **`init/` vs `std/`**: `init/` holds pure, portable code that must work in
  any environment (wasm included); `std/` holds OS side effects (file I/O,
  processes, env). `init/` must never `use` anything from `std/`. Both are
  ambient: bare `init`/`std` references resolve to their `src/lib.mo`
  re-export hubs, so ordinary files never need `use init`/`use std`.
- **`lib` is the mote's self-reference** (like `crate::`): `use lib::io`
  names this mote's own `src/io.mo`. It is rewritten to the mote-qualified
  path at load time; no mote may be named `lib`.
- **Targets**: `[lib] path` defaults to `src/lib.mo`; with no `[[bin]]` table
  a mote has exactly one target, `src/main.mo`. `monad build <mote>` refuses
  when more than one exists — `--bin <name>` picks one.

### Visibility

```monad,check
pub def exported : I64 := 1     // visible everywhere
def package_private : I64 := 2  // visible inside this mote (the default)
priv def module_only : I64 := 3 // visible only in this file's module
```

Both boundaries are **enforced as load errors by the self-hosted compiler**
on every load path (`check`/`run`/`test`/`build`/the LSP); the Rust bootstrap
host enforces the same rule in its own loader (`rust/core/src/term/module.rs`)
so the compiler-source surface stays honest, but the rule is defined by the
self-hosted compiler. A `priv` declaration is invisible outside its own module, and a package-private (unmarked) one is
invisible outside its own mote. The rule is judged at the *reference* — every
name a file reaches, including dotted member names, glob imports, `open`ed
names and the ambient prelude — by the `use`-completeness gate
(`lang/src/use_completeness.mo`, `rust/core/src/term/module.rs`), so naming a
hidden declaration in a `use` line does not help; the declaration itself has
to be marked `pub`. Instances follow the same rule: a hidden instance is not
a dictionary candidate for another mote. A macro's own NAME is exempt (a
`defmacro`/`DeclGen` carries no visibility field, so no remedy could be
offered), but the declarations it generates are `pub`: expansion decides,
because `MetaDecl.d_def`/`d_instance` carry no visibility either and a
derive's output is the type's public API.

The **affine usage rule** (an unannotated binder may be used at most once
unless `Copy A` resolves) is enforced by the self-hosted compiler, on every
check/compile path. `monad-rs check` does not enforce it, and is not required
to: the Rust host only bootstraps.
A mote's `mote.toml` may carry `[affine] mode = "warn"` only as **migration
debt**: the linear rules are the standard, the default (no table) is `error`,
there is no off switch, and the escape hatch is being removed. **A new mote is
born affine-clean and must not add a table** — `motes/monadup`'s templates
already refuse to scaffold one (`src/template.mo:21-24`). `String` is
`Copy` (an immutable pointer); `ByteBuf` is not (it is mutable).

A def's declared single-variable constraints are its **dictionary
parameters**, decided by the self-hosted compiler from the declaration
alone: every `[Foo A]` whose class has a method (`[Copy A]` included) becomes
one, whether or not the body visibly uses it; a body-less `#[native]` and a
def returning a type take none. They are likewise a **call-site obligation**
in the self-hosted compiler: once the call's types are solved, every
constraint needs a matching instance, or the call is a `no instance of ...`
error. A
still-generic caller forwarding its own parameter is not decidable and stays
accepted, and so is a bare reference (`let f : S -> S := op`). A class
*method* call on a single-param class whose method takes the carrier as its
first parameter (`Foo.foo x`) is rejected the same way; a higher-kinded
carrier (`Monad.pure`), a multi-param class and shapes whose promoted method
does not exist yet (a `#[derive]`'d instance before promotion) keep the
abstract-signature fallback. The Rust host leaves an unresolvable call as a
plain application instead (see
`plans/implementations/class-constraint-not-enforced-at-call-sites.md`).

### Affine rule quick reference

```monad,ignore
def f (x : Thing) : I64 := x.a + x.b      // error: Thing is used twice
def g [Copy A] (x : A) : A := x           // ok: Copy A licenses sharing
def h (s : String) : I64 :=               // ok: String is Copy
    String.length s + String.length s
```

A `Shared.get` result is a borrowed VIEW, not an owner: storing it,
returning it, or handing it to an owning parameter is
`borrowed_value_escapes` unless the payload is `Copy`. That holds for the
INLINE form too — `Pair.pair (Shared.get (Shared.of x)) x` is rejected
exactly like the bound `let v := Shared.get (Shared.of x)` — and a
closure's body counts as a value position, so `fn _ => Shared.get h`
escapes as well. The fix is to OWN the value at the store — take it as an
owned parameter and move it in (`Sha256.expand_loop`), or `Clone.clone`
the view deliberately — rather than laundering it through an inline
`Shared.get (Shared.of x)`. A view whose payload type the walk cannot name
(a `let h := Shared.of x` binder) is currently exempt under enforcement;
do not rely on that — it is a migration gap, not a licence.

## Building and Running

`monad` is the standard binary: `monadup` installs a nightly at
`~/.monad/bin/monad` (`monadup default` installs the latest and makes it
active — run it before self-compile work). `monad build cli` (or
`scripts/build-self-hosted.sh`) builds the self-hosted compiler from
`cli/src/main.mo` as `monad`. `cargo run --manifest-path rust/Cargo.toml
--release --` (or `monad-rs`) is the Rust host — use it when iterating on the
Rust compiler itself.
`monadup doctor` reports whether the active nightly and the `llc`/`clang`/
`pkg-config`/Boehm-GC build prerequisites are healthy, and `monadup env`
prints the resolved home/platform/toolchain roots.

```bash
monad run examples/hello.mo            # compile and run a file
monad check <path>... [--workspace]    # parse + typecheck (no execution)
monad test <path>... [--jobs N]        # run each file's #[test] defs
monad build <path|mote> [--release]    # compile to a native binary
monad fmt [paths] [--check] [--diff]   # format, or verify with --check
monad fmt --workspace [--check]        # format/verify every workspace mote
monad lsp                              # language server on stdio
cargo build --manifest-path rust/Cargo.toml -p monad-core   # build the Rust host crate
cargo test --manifest-path rust/Cargo.toml -p monad-core <name>   # one Rust test
scripts/bump-nightly-pin.sh [--check|--dry-run]   # move nix/nightly.nix to the newest nightly
```

- **`monad check <file>` type-checks only the file(s) named, not their
  dependencies.** A dependency's broken def is NOT reported: naming a file that
  imports a mote type-checks that file against the dependency's *declared
  signatures* and never re-checks the dependency's own bodies. `monad build` is
  stricter — it elaborates every reachable dependency decl — so a tree can
  `check` green on a file and fail to build, and the failure names a def you did
  not touch. MEASURED (2026-12-06, canopy Phase 17): injecting
  `def is_focusable (n) : Bool := String.length n.name` into `canopy::a11y` left
  `monad check fixtures/wasm/canopy_web_counter.mo` at 0 errors (and a SIBLING
  mote that imports `canopy` at 0 errors too — a dependency edge is not enough),
  while `monad check motes/canopy` — the directory the broken file lives in —
  reported it. So the remedy is to name the **directory** of anything you
  changed, or `--workspace`; a single-file check only vouches for that file.
- `monad fmt` canonicalizes whitespace and indentation; it never reorders or
  rewrites tokens, never moves a comment across a token, and preserves the
  author's line breaks. `--check` exits 1 if anything would change.
  `scripts/check-fmt.sh` runs it over the whole corpus in CI (only the
  intentionally unparseable fixtures are excluded). The library lives in
  `motes/fmt/`: a reusable lossless tokenizer (`lexer.mo`) plus the layout
  policy (`rules.mo`, `render.mo`).
- Use `--release` for self-hosted workloads (anything running
  `cli/src/main.mo` against large files) — the debug build is several times
  slower.
- Prefer the `monad` binary as the host when self-compiling:
  `MONAD_HOST_BIN=monad scripts/build-self-hosted.sh <out>` compiles
  `cli/src/main.mo` at native speed, much faster than the default
  `cargo run --manifest-path rust/Cargo.toml --release --` host interpreting it.
- `bootstrap` (devenv) / `scripts/bootstrap-compile.sh` / `devenv tasks run
  monad:bootstrap-compile` self-compiles the compiler; CI runs it after
  every change to `lang/`, `runtime/`, `init/` or `std/` because those are
  compiled INTO the binary (`scripts/build-self-hosted.sh` skips a build only
  when its output is newer than every input).
- The flake's packages are on `monad-lang.cachix.org`; `nix build
  --accept-flake-config .#monad` pulls them with no local build.

### Bootstrap compatibility

The **last published nightly must be able to compile the next compiler.**
`scripts/ci-self-compile.sh` enforces that in CI: it installs the latest
nightly with `monadup default`, forces a fresh build of `cli/src/main.mo` with
that nightly, and then runs the built binary's `check cli/src/main.mo`. A
failure is a failure — the in-tree Rust host is not a substitute for the
nightly gate. It is the *bootstrap-window fallback* only, used while the
newest nightly predates `bootstrap/nightly-floor.txt`; falling back past that
window is how an incompatible tree used to pass.

The **compiler-source surface** is exactly what `scripts/build-self-hosted.sh`
scans: `init std sys lang codegen cli llvm runtime build eval`, the motes in
its input list (`clap fmt json serde log lsp parsec toml toolkit`, plus
`docgen` -- which backs `monad doc` -- and its closure `acorn markdown unicode
xml_html oak http web_event`),
their `mote.toml`s and `runtime/src`.
`MONAD_STDLIB` points the host at the checkout's `init/src`, so a prelude
change is in this surface too.

**Two-step rollout.** When a new construct or native is needed:

1. Land its support (parser/checker/codegen/native wiring) and tests. Do not
   use it in the compiler-source surface yet; the old nightly must still be
   able to read the tree.
2. Wait for a nightly whose commit contains step 1. Only then use the
   construct from the surface (and, for a rename/removal, delete the old
   path) — and bump the pinned host in `nix/nightly.nix` to a nightly that
   contains step 1: the release family's rung 1 is compiled by that pinned
   binary (`nix/monad.nix`, `monadNightlyRung1`), so a pin older than the
   surface fails loudly, at rung 1, with the host's own unknown-construct
   error. `plans/bootstrapping/native-rollout.md` specifies the native half.

**Exercising a native before its nightly.** A native's wiring is usable from
the compiler-source surface as soon as the tree can compile itself with it on,
so a change does not have to wait for a nightly to prove it end to end. Put the
uses behind a feature (`#[cfg {feature := "sys"}]`), list that feature in
`bootstrap/next-features.txt`, and run `monad script bootstrap-next`:
rung 1 is the current host compiling the tree with features OFF (the two-step
gate above, unchanged), rung 2 is that binary compiling it again with
`MONAD_FEATURES` set to the list. `--fixpoint` adds the ladder's own turn
(rung 2 builds a third rung; the two `.ll` files must match), and
`--test a,b` runs suites through rung 2. CI runs it only while the file names a
pending feature, so an empty file costs nothing. Once the nightly lands,
delete the line and (for a migration) flip the default.

A red gate means the change used something the nightly lacks (split it), the
tree advanced past a nightly that cannot build it (wait for the next nightly —
do not weaken the gate), or the nightly miscompiles (fix it).

**Keep the pin fresh.** `nix/nightly.nix`'s pin is the host of the release's
rung 1 (`monadNightlyRung1`), so it must never lag the compiler-source
surface. Adopt a new nightly as soon as one is published:
`scripts/bump-nightly-pin.sh` reads the newest `nightly-*` release from the
releases API, fetches each platform's published `.sha256`, and rewrites the
tag, URL and SRI of every pin entry in one atomic write (`--dry-run` previews,
`--check` exits 1 when the pin is behind; `devenv tasks run monad:bump-nightly`
is the local task, and the scheduled `Bump nightly pin` workflow runs the same
script daily and opens a PR). Commit the bump — do not hand-edit the entries.
The 2026-11-06 nightly outage is the worked example: the prelude started using
a class-head `{u : Universe}` binder in `03bf783e`, but the pin still named
`nightly-2026-11-01-d6238985`, published two hours before the parser support
landed (`f74a03eb`), so rung 1 could not parse the prelude and both native legs
failed. The tree itself was fine — the latest nightly compiled it — the pin
was stale. A bump PR touches **only** `nix/nightly.nix`, and `nightly.yml`
ignores a push whose only change is that file: otherwise each merge would
publish a nightly whose only content is the bump, the next scheduled run would
adopt it, and a nightly would beget a nightly forever. Keep the bump PR
pin-only; a pin bump alongside a real change still releases (it is not
pin-only), which is the two-step-rollout case.

`bootstrap/nightly-floor.txt` is a one-time bootstrap window: while the latest
nightly predates the commit named there, the script says so and uses the Rust
host. Once a nightly at or after the floor exists the check is strict; do not
raise the floor to make a later change pass. A nightly exactly AT the floor is
strict (it carries the requirement). The floor now names `f4028217`, where
`std` began building on the `sys` floor (its `file_exists`/`is_dir`/
`file_size`/`list_dir`/`get_env` are Monad over `Sys.*`), so a nightly older
than it cannot build the tree; the `pending` sentinel remains for a future
window. `MONAD_ALLOW_RUST_FALLBACK=1` exists for a local checkout with no
network and is never set in CI.

## Inhabitation and opaque types

An inductive with no constructors is the empty type (`False`). Only `Void`
is deliberately empty; it may never be inhabited and a `#[native]`/
`#[extern "c"]` may not return it. Every opaque native-backed value type
(`I64`…`F64`, `Ptr`, `Cell`, `At`, future handles) declares `#[opaque]` and
exactly one nullary WITNESS constructor:

```monad
#[opaque]
pub type Handle { handle_witness }
```

The witness is the inhabitation proof and is unreferenceable: naming it in
an expression or a pattern is an error, and matching on an `#[opaque]`
scrutinee is rejected type-directed in both checkers (its native
representation has no constructor tag to dispatch on). Values come only from
the type's natives. Say "this type has a value" with `Inhabited a`
(`default : a`, a class) or `NonEmpty a` (`Pred`, carrying a `witness`);
never by inventing an empty type.

## Writing Monad Code

### Declarations

```monad
// Inductive type
type Maybe A { some (a: A), none }

// Struct-like type (single-constructor: prefer struct -- style rule 1)
struct Point { x : I64, y : I64, z : I64 := 0 }   // := default value

// Type class with constraint and default implementation
class [Functor M] Monad (M: Type -> Type) {
    def bind (a: M A) (f: A -> M B) : M B
}
class Show A {
    def show (a: A) : String := "<generic>"
}

instance Functor Maybe {
    def map f m := match m { some a => some (f a), none => none }
}
instance myShow : Show I64 { def show x := "int" }   // named instance

def add (a: I64) (b: I64) : I64 := a + b
def identity {A : Type} (x: A) : A := x               // implicit parameter
```

### Do notation and lets

`do { ... }` (or a `{ ... }` def body) desugars through `Monad.bind`.
Statements: `let x <- m` (bind), `let x := v` (let), `return v`
(`Monad.pure`), or a bare expression. Separate statements with `;`.

- **Outside do-notation** (`:=` bodies) a `let` REQUIRES `in`:
  `let x := 10 in x + 1`.
- **Nested `return` is not supported** — extract it, or wrap the branch in
  its own `do { ... }`.
- A `let x <- ...` inside a do-block inside a `match` arm is a bad shape:
  give each stage its own small `def` instead (this is also how you dodge
  the checker's nested-match limitation below).

### Match, records, literals

```monad
match m { some a => a, none => default }     // sum types: positional is fine
match v { { x, .. } => x }                    // structs: prefer field patterns
{ x := 1, y := 2 }                            // struct literal
[a, b, c]                                     // List literal
r"no \n escapes"  r#"with " inside"#          // raw strings: backslashes literal
```

Numeric literals: `42` (I64), `42u8`/`i32`/`u64`..., `3.14` (F64), `0xFF`.
`'c'` char literals parse but `Char` has no operations — do not use it.

### Gotchas that bite

- **Reserved keywords cannot be field/param names** (`class`, `type`,
  `match`, `if`, `in`, `fn`, ... — see `RESERVED_KEYWORDS` in
  `rust/core/src/parser.rs`). One keyword in a `(name: Type)` position cascades
  into a misleading `unexpected: Eof` at the NEXT declaration. Rename the
  field (`cls`, `kind`).
- **Annotated lambda parameters need parens**: `fn (s : String) => s`, not
  `fn s : String => s` (a parse error).
- **Match on two different type variables**: avoid nested `match` on
  `ParseResult A` inside a match on `ParseResult B` (`A != B`) — the
  checker cannot handle it. Extract per-type helper defs.
- **A struct field added breaks every POSITIONAL match on that struct**, at
  runtime, with no diagnostic naming the site (`expected 9 constructor
  fields, got 10`). Prefer field patterns or `value.field`; when you add a
  field, `grep` for positional matches.
- **Bare struct literals in argument/`return` position** can compile to
  garbage self-hosted; bind to an annotated local first
  (`let r : T := { ... } in ...`), or move the literal into its own def with
  a declared return type. Annotated literals are safe anywhere.
- **`String.slice`/`drop` are byte-oriented** and return `""` when an offset
  lands mid-character; `'` (0x27) is below 0x80 so slicing at its index is
  always safe.

### Imports

```monad,check
// `::` separates use-path segments; the first segment names a MOTE or `lib`.
use std::process {exec_cmd}

// Open a NAMESPACE (keeps `.`): make defs available without their prefix.
open IO {println}

def status : IO Unit := do {
    let rc <- exec_cmd "true" [];
    println (I64.to_string rc)
}
```

- A bare `use greet` is an error: name the mote (`use example::greet`) or
  write `use lib::greet` for this mote's own.
- Brace items are NAME PATHS matched against declarations' own spelling:
  `use std::list {List.intercalate}` (dotted), not `{intercalate}`.
  Constructors are named `Type.Ctor` (`use std::option {Option.some}`) or
  through their type's name (`{Option}`, which also selects its
  constructors). The legacy bare tail (`{some}`, `{of}`) is still accepted
  during the migration window — the last published nightly needs it to
  read the compiler-source surface — and becomes an error once a nightly
  carrying dotted support is published (two-step rollout). `open T {some}`
  still binds the bare name inside the opening module.
- Avoid qualified `module::name` TERM references at call sites — the
  self-hosted compiler does not resolve them yet; import the name instead.
- `use prelude` is an error (the prelude is ambient, auto-loaded).

## Attributes and Operators

Attributes come before visibility: `#[test] pub def ...`, never
`pub #[test] def ...`.

| Attribute | Meaning |
|---|---|
| `#[native "name"]` | Declares a Rust/C-native function (below) |
| `#[test]` | Run via `monad test` |
| `#[partial]` | Parser-table function (loops as ordinary code) |
| `#[terminating]` | Suppresses the termination check where it is too weak |
| `#[shared]` | Marks the shared read handle type (`init/src/shared.mo`); the affine checker keys recognition on it, not on the type's name |
| `#[opaque]` | An opaque native-backed value type: exactly one NULLARY witness constructor, which source may neither construct nor match. A type with no constructors is `False`, and a native may not return one (`opaque_rules.mo`, both checkers) |
| `#[at decl]` / `#[at term]` | On a `defmacro`: the positions it may be used in. Absent means both; a use at an excluded position is an error |
| `#[returns expr]` / `#[returns decls]` | On a `defmacro`: what its body produces, checked against the body form at the definition site |

Operators (precedence low→high): `|>`/`<|` (5), `>>=` (10), `<*>` (15),
`<|>` (20), `||` (25), `&&` (30), `==`/`!=`/`=`/`<=`/`>=` (40), `++` (50),
`>>`/`<<` (60), `+`/`-` (65), `*`/`/` (70), `.` (12, right; also path
concatenation).
Declare with `infix (>>=) := Monad.bind`; precedence comes from the fixed
table above, never from a clause in the declaration. `x.f` desugars to `Type.f x`
(receiver type prepended); an `x.y.z` chain on a local binding is sugar for
field access.

## Modifying the Compiler

**Primary — the self-hosted compiler (authoritative):**

| Concern | File |
|---|---|
| Syntax | `lang/src/parser.mo` + `lang/src/parser/` |
| Term/AST representation | `lang/src/types.mo` (core `Term`) and `lang/src/surface.mo` (the pre-elaboration `Surface`/`DeclS` tree the pre-check passes run on) |
| Type checking | `lang/src/typecheck/` (`infer.mo`, `unify.mo`, `whnf.mo`, ...), `lang/src/module.mo` |
| Codegen | `codegen/src/` (emit.mo, natives.mo, validate.mo, ...); IR is `llvm/src/ir.mo` |
| Module loading / motes | `lang/src/module.mo`, `lang/src/mote.mo` |

**Bootstrap host — second priority (must accept the compiler-source surface;
not a reference for semantics):**

| Concern | File |
|---|---|
| Syntax | `rust/core/src/parser.rs` + `rust/core/src/parser/` |
| Term/AST representation | `rust/core/src/term.rs` + `rust/core/src/term/` |
| Type checking | `rust/core/src/core_check_module.rs`, `core_unify.rs` |
| Evaluation | `rust/core/src/core_eval.rs` |
| Natives | `rust/core/src/core_native.rs` (`exec_native` dispatch) |
| Lowering to IR | `rust/core/src/lower_core_ir.rs`, `core_ir.rs` |
| Module loading / motes | `rust/core/src/term/module.rs` |

The self-hosted pipeline: parse → pre-check on `Surface` (`DeclS`: macro
expansion, infix, instance promotion, dict params) → one embed to core
`Term` → scope → elaborate → typecheck → codegen (LLVM IR → llc → clang,
via `llvm/src/link.mo`). The self-hosted compiler is
the definition of the language; the Rust host must keep **accepting** the
compiler-source surface so bootstrap compiles, but it need not mirror the
type-system rules (proof types, cubical, levels, affine usage). A surface
change is gated by `devenv tasks run monad:bootstrap-compile` for anything
touching `lang/`, `runtime/`, `init/` or `std/`; a divergence that only shows
up in the self-compiled binary is a bug in whichever side is wrong — and the
self-hosted answer wins unless the host cannot build the tree at all.

## Testing and Memory Discipline

```bash
monad test std/src/process_tests.mo  # one Monad test file (VERIFIES the language)
monad test std                       # directory sweep
monad check proofs                    # the proof corpus, with the self-hosted checker
cargo test --manifest-path rust/Cargo.toml -p monad-core <name>   # one bootstrap-host test
scripts/check-docs.sh                # type-check md/AGENTS code fences
```

`monad` is the verification authority; `cargo test` and `monad-rs check` only
cover the bootstrap host. **A whole-corpus check or full `cargo test
--manifest-path rust/Cargo.toml --release` can exhaust system
memory when name resolution regresses** — it has hard-restarted machines.
The safeguards, in order:

1. Run heavy commands under a kernel-enforced cap (exit 137 = the signal):

   ```bash
   systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 \
       cargo run --manifest-path rust/Cargo.toml --release -- check init std
   ```

   A polling watchdog does NOT work — allocation spikes finish between
   polls. Use the cap.
2. One cargo invocation at a time. Narrow the scope (`check init` is cheap,
   `check init std` is where blow-ups first show; `cargo test --manifest-path rust/Cargo.toml -p monad-core
   --lib <name>` beats the full run). Bound parallelism:
   `cargo test --manifest-path rust/Cargo.toml -j 2 -- --test-threads=2`.
3. Bisect by narrowing the target, not by widening the cap.

Tests for `std/` modules live in `std/` (`std/src/<module>_tests.mo`), never
in `init/`. A `#[test]` inside a file re-exported by `std/src/lib.mo` (or
`init/`'s) is undiscoverable — that is why test files are separate. Use
`use std::test` / `Test.assert` for assertion-style tests.

## Adding Native Functions

**Where a `#[native]` may live.** Only the **core motes** — `init`, `std`,
`sys`, and the compiler's own (`lang`, `codegen`, `cli`, `llvm`, `eval`,
`build`, `runtime`) — may declare one. A `#[native]` names a symbol in the
compiler's runtime table (`codegen/src/natives.mo` + `runtime/src/*.c` +
`rust/core/src/core_native.rs`), and that table is **shared by every program
built**: one mote's native is every program's native. So the declaration is a
claim on shared ABI vocabulary, not a local choice. A library mote under
`motes/` reaches the runtime by **importing** the core declaration (`init`/
`std`/`sys` are ambient, so this needs no manifest change) or, when the symbol
really lives in a foreign library, by binding it with `#[extern "c"]` — which
resolves at LINK time from `link_name` and needs no table entry at all (see
`motes/ffi_example/src/libc.mo`).

`validate_native_declaration_scope` enforces this on every compile path, and is
the deliberate complement of `validate_no_monad_externs` (which stops an
`#[extern]` from binding a `monad_*` runtime symbol): between them the runtime
table has exactly one owner and one vocabulary. The worked example is
`term_ctl` — it began in `motes/tui` as that mote's only native and moved to
`sys/src/term.mo`, because `sys` is the honest owner of a POSIX terminal call
and `sys/lib.mo` already listed `term` as a planned floor module. `#[extern
"c"]` is deliberately NOT restricted: it is the sanctioned way for any mote to
bind a foreign symbol.

A native needs **four wiring touchpoints** (plus a fifth when the runtime
signature differs). Wiring only the first two compiles and fails at runtime.

1. **Declare it** in a core mote's `.mo` file; mark `pub` if another mote
   imports it:

   ```monad
   #[native "function_name"]
   pub def function_name (args: Types) : ReturnType
   ```

2. **Interpreter**: `rust/core/src/core_native.rs` — an `exec_native` dispatch
   arm. `PURE_NATIVES` is only for effect-free natives.
3. **Compiled backend**: `runtime/src/runtime.c`, beside the existing
   helpers (the function generated code calls).
4. **Codegen**: `codegen/src/natives.mo` — `native_op_table` (only for
   natives whose direct calls should inline), `native_runtime_fn_name` (the
:   `NativeWrapKind` — below), and `runtime_declarations` (the `declare`, or
   the call-target gate fails the compile). Note the split: a native
   implemented as **generated IR** in `runtime/src/natives.mo` must NOT also
   appear in `runtime_declarations` (a `declare` + `define` of one name is an
   invalid redefinition).
5. **Verify in BOTH backends** — `validate_no_unwired_natives` catches a
   missing `natives.mo` entry at compile time, but NOTHING catches a missing
   `runtime.c` implementation until a compiled binary calls it. Working only
   interpreted is the classic failure.

### The IO wrapping rules

- **Side-effecting declarations return `RawIO A`.** Any `#[native]` or
  `#[extern "c"]` declaration that mutates state, writes memory or an
  out-parameter, or does I/O is declared `RawIO A` — never `IO A`, never a
  bare payload type. There is no exception and no grandfathered `IO A`
  form: the codegen has no IO-producing wrap kind. The user-facing
  operation is a thin `.mo` wrapper (`IO.mk raw`). An extern declared
  `RawIO A` gets exactly one `RawIO.io`
  box from its generated wrapper (`compile_extern_def_wrapper_ir`), so it
  composes with `IO.mk` exactly like a `RawIO` native; the wrapper also
  reads the payload type out of `RawIO A` for the C ABI declaration, so
  `RawIO I32` still sign-extends and `RawIO Ptr` is still `i8*`. Pure
  getters (`strlen`, `sqlite3_column_int64`, `SSL_get_error`) keep their
  raw return type.
- A native declared `RawIO A` returns the payload wrapped once as
  `RawIO.io raw` (`raw_io_passthrough` in codegen, `raw_io_wrap` in
  `core_native.rs`); a C `Bool` producer that uses the truthy-pointer
  convention (`monad_file_exists`) uses `raw_io_truthy_ptr_bool_result`,
  which materializes the `Bool` and still wraps once. Either way the
  `.mo` wrapper adds the `IO.mk` layer. Pair it with a thin `.mo` wrapper
  that builds the user-facing type:

   ```monad
   #[native "proc_read"]
   priv def proc_read (c : Child) (stream : I64) : RawIO (Result String (Option String))

   pub def Proc.read_line (c : Child) : IO (Result String (Option String)) :=
       IO.mk (proc_read c 0)
   ```

   Prefer this split for new native families: the C stays a raw payload
   producer, and the `.mo` wrapper owns naming, defaults and the
   user-facing type.
- **A mutation through a linearly-owned value is not an effect.** A native
  that writes only memory reached through a `#[linear]` value it consumes
  and returns (or consumes for good, like a `free`), and exposes no other
  state, is declared with its BARE return type — not `RawIO A`, and with
  no `IO.mk` wrapper. The handle's linearity is what makes the write
  unobservable: the checker guarantees the caller holds the only reference
  and gets it back (or gives it up), so no other reference can witness the
  change. `init/src/view.mo`'s `Cell`/`Slot` accessors are the standing
  family (`view_get_raw : [Copy A] (c : Cell A) : Pair A (Cell A)`);
  allocation qualifies too (`Cell.new`, `Slot.new`, `Slot.empty`), because
  the fresh handle is the only route to the new block. Two consequences
  follow. A nullary def may not return a linear value at all (P12: a
  global is named, not moved, so every reference would hand out the same
  handle). And anything mutated but not reached through the returned
  handle — a shared registry, an out-parameter, a foreign object — is
  still `RawIO`; the rule is about *who can observe*, not about whether
  memory was written.
- **Merge twin natives behind an I64 flag rather than duplicating them** —
  `proc_read`'s stream flag (stdout/stderr) and `proc_wait`'s kill flag
  (reap only / SIGKILL-then-reap) are the standing examples. The dispatch
  arm, the wrap-kind entry and the `.mo` declaration move together.
- Share C helpers instead of copying loops (`monad_build_argv` serves both
  `monad_exec_cmd` and `monad_proc_spawn`).

## Memory Safety

Monad is intended to be a memory-safe language. The `#[extern "c"]` /
`#[native]` boundary is the only place raw memory exists, and it must be
kept as narrow as possible. **Never introduce a primitive that lets Monad
code forge or dereference an arbitrary address.** The compiler, `init/`,
`std/`, `runtime/`, and motes are all in scope: a generic helper in the
runtime is reachable from every program.

Rules:

- **No `I64 -> Ptr` conversion.** A helper like `Ptr.of_i64` is forbidden,
  even if the immediate caller is trusted. If a fixed sentinel is needed,
  add a zero-argument helper that returns only that constant (for example
  `monad_ptr_minus_one` for SQLite's `SQLITE_TRANSIENT`).
- **No general pointer load/store.** A C out-parameter must be read through
  a *typed* wrapper that validates its input — for example, an 8-byte
  `ByteBuf`, a tag/length check, and a typed return — never through a
  `load(ptr)` helper that accepts any `Ptr`.
- **No `Ptr` arithmetic**, and no `memcpy`/`memset` whose length does not
  come from a typed length (a `ByteBuf` length or the C API's own reported
  byte count). Copying foreign text or bytes into Monad belongs in
  `std/src/cstring.mo`: it takes the C-owned `Ptr` plus the count that same
  API reported, copies into a fresh `ByteBuf`, and keeps its `memcpy`
  extern package-private — it never exposes a general `memcpy`.
- **Externs bind only FOREIGN symbols.** An `#[extern "c"]` declaration —
  including its `link_name` — must never name a Monad-defined native or a
  runtime symbol (the `monad_*` functions in `runtime/src/`). Those have the
  uniform i64 native ABI and a safe `#[native]` wrapper, both of which an
  extern call bypasses. Runtime functionality belongs in `init`/`std` as a
  `#[native]` with the full wiring; the compiler rejects a `monad_*` extern
  link (`validate_no_monad_externs`). `Ptr.minus_one` and
  `ByteBuf.take_ptr` are the migrated examples.
- **Do not expose raw handles as public API.** Keep `sqlite3*`-style values
  package-private (the `#[extern "c"]` declarations already are). If a
  driver must expose one, document it as an unsafe FFI detail and never
  feed it back to another C function through a generic helper.
- **Take the least authority needed.** A fixed sentinel takes no arguments;
  an out-parameter read takes a typed buffer; a string bind takes `String`
  plus its length, not a `Ptr` plus an unchecked count.
- **Reviewers must reject** a change that adds a generic address-producing
  or address-reading primitive, even when the current caller is safe. The
  next caller is the threat model.

The `monad_ptr_from_i64` / `monad_ptr_load` pair from the first SQLite
milestone is the worked counterexample: both were removed in favour of
`monad_ptr_minus_one` (fixed sentinel, no input) and
`monad_bytebuf_take_ptr` (typed 8-byte buffer, validated). Do not
reintroduce their shape under another name.

**The safe alternative is the linear view types.** `Cell A` (one `Copy`
payload) and `Slot s A` (empty or full, any payload) in `init/src/view.mo`
are opaque linear handles: every operation consumes the handle and returns
it, so a use-after-free or two cursors into one allocation are untypable.
Those operations are also **pure** — the native mutates only the handle it
consumes and returns, so there is no `IO`/`RawIO` wrapper (see "The IO
wrapping rules") and callers use plain `let`s. `Cell.swap`/`Slot.swap`
exchange two handles' payloads, and
`init/src/linked.mo` builds a mutable linked list whose nodes are `Slot`s —
`Linked.reverse` and `Linked.swap_adjacent` relink in place by refilling
each node's own handle, which is "pointer swapping" with no address in
sight. `Slice n A` is the contiguous one: the element count is in the type,
`Slice.of_list` takes that count as a value and checks the list against it,
`Slice.split`/`split_at` type their halves by the split point, and a LITERAL
index makes `get`/`set` total — the checker proves the implicit
`Fits i n` (`pub def Fits (i n : Nat) : Prop := Lt i n`) at the call by
building an `Lt` constructor chain (`lang/typecheck/proof.mo`), so the
static access returns the value and the handle directly. A computed index uses
`get_at`/`set_at`/`split_at`, which bounds-check and return the handle in
`Result.err` rather than losing the slice — a failed operation never leaks a
linear value, and a static proof never turns a runtime check into an
out-of-bounds read (the in-bounds natives trap on a violated invariant).

A type that *contains* a linear handle must itself be `#[linear]`
(`Link` is): the P11 rule does not look through a user inductive, so the
marker is what keeps `Shared.of` of such a type untypable.

## Style Conventions

4-space indent, lowercase for functions/variables, uppercase for
types/classes, `//` comments.

1. **Single-constructor types are `struct`s**, not `type X { mk ... }` —
   they gain named-field construction, dot access and update syntax at zero
   cost (identical match syntax).
2. **Use struct literals, dot access, named args** once a type is a
   `struct`: `{ f := v }`, `x.field`, `{ base with field := v }`; in match
   arms prefer `{ field1, field2, .. }` over positional. Positional is fine
   for multi-constructor sums.
3. **No type-prefixed field names** (`cr_ctx`, `mcr_blocks`) — the struct
   already namespaces them.
4. **Avoid nested `if`** — use `match` for multi-way dispatch, `&&`/`||` to
   combine conditions.
5. **Delete dead/duplicated code** in files you are already touching.
6. **Prefer a real map lookup over an `if beq x "a" else if beq x "b"` chain**
   for genuine key→value dispatch. Self-hosted, use the `str_map_*` /
   `modpath_map_*` helpers, not the `Map` class (its instance resolution has
   known bugs). Measure before converting a table that is rebuilt per call.
7. **Call the standard library directly** — no one-line forwarder shims
   (`def empty := List.empty`). Pin inference with a local annotation when
   a position has no expected type.
8. **Prefer literal syntax**: `[a, b]`, `(a, b)`, `{ f := v }` over
   constructor calls that spell out the data structure — except the bare
   struct literal in argument/return position (see Gotchas).
9. **Simplify: remove complexity, reduce lines.** Fewer concepts, fewer
   helpers, fewer indirections is the default, not a preference. No ratcheted
   counter may rise (`scripts/style_metrics.py`'s `RATCHETED`); take the
   reduction when you touch the code, and prefer collapsing two defs into one
   over adding a third. A helper that exists only to work around a checker
   limitation gets a comment naming the limitation, so it can be deleted when
   the limitation is fixed.
10. **Comments short and concise; shorter is better.** A doc comment is for
   the CALLER: what it does, what it costs, what it forbids — not why the
   design is what it is. Aim for three lines or fewer. Design rationale,
   history, and measured evidence belong in `docs/` or `plans/`, with a
   one-line pointer from the source. A file header longer than the declarations
   it introduces is a bug: move it out.

Doc comments (`///`) are parsed and kept for tooling. Write them on public
declarations.

## Workflow

1. **Reproduce first**; minimize the failing case; identify the stage
   (parse error / elaboration free-var error / `TypeError` / eval error /
   missing native / `unreachable!` panic).
2. **TDD**: write the failing test, fix, confirm pass. Parser tests:
   `rust/core/src/parser/test/`; eval tests in `core_eval.rs`; Monad tests in
   the owning mote (`init/src/tests.mo`, `std/<module>_tests.mo`, ...).
3. `cargo fmt --manifest-path rust/Cargo.toml && cargo test --manifest-path rust/Cargo.toml` before committing.
4. Small, focused commits — one logical change each. Update the relevant
   plan in `plans/` when a feature lands.

When assumptions fail or tests break unexpectedly: explain the root cause
before proceeding; ask for direction rather than silently picking a fix.

### Committing

- Message format: `scope: msg` or `scope/sub: msg`
  (`scripts/check-commit-msg.sh`). Never include a `Claude-Session:` trailer.
- Always commit with hooks enabled — **never `git commit --no-verify`**.
  Pre-commit hooks: rustfmt, clippy, shellcheck, docs-check, monad-fmt,
  style-ratchet. Pre-push hook: corpus-check. (`commit-msg-format` runs at
  `commit-msg`.)
- Run `cargo fmt --manifest-path rust/Cargo.toml` BEFORE committing: if the rustfmt hook modifies files,
  the commit was REJECTED, not made — retry with `git add` + commit, and
  verify with `git log -1`.
- The two whole-corpus sweeps — `cargo test --manifest-path rust/Cargo.toml --release` and `monad check init
  std examples lang cli llvm runtime build motes` — do not all run per commit:
  `cargo test` stays in CI, and the corpus `check` is the **pre-push**
  `corpus-check` hook (`scripts/check-corpus.sh`, ~3m40s), which is the point
  this bullet always named. Both also run in CI (`.github/workflows/ci.yml`).
  The cheap whole-corpus gate that DOES run per commit is the style ratchet
  (`scripts/check-style-ratchet.sh`, ~15s).
- **`proofs/` is gated by `monad check proofs`, and only in CI** (the
  `corpus-sweep` job, a BLOCKING step, 23 files / 0 errors / ~5m). Nothing local
  runs it: `scripts/check-corpus.sh` does not list `proofs` at all, and the
  `proofs` half of the corpus sweep uses `monad test`, which builds each file
  rather than checking the module graph — `nat.mo`/`vec.mo` went red under
  `check` while that sweep stayed green. So before pushing anything that
  touches `proofs/`, `init/`, `std/` or `lang/`, run it yourself:

  ```bash
  monad check proofs
  ```
- When an agent: the user saying "don't run tests" includes not committing.

### Finishing a plan

When a plan item or plan is done and its checks pass, finish it through a PR:

1. **Open the PR**: push the branch, then open a PR against `main` whose
   description headlines what changed and why, taken from `<base>...HEAD`
   (`git log <base>..HEAD`, `git diff <base>...HEAD`); list the checks run.
2. **Review it**: read the full `gh pr diff <n>`, then post the review to the
   PR itself — `gh pr review <n> --comment --body-file -`, or
   `gh pr comment <n> --body-file -` if GitHub rejects a self-review — with
   findings anchored to file:line.
3. **Fix by fixup**: one `git commit --fixup=<target-sha>` per finding, hooks
   enabled (fixup subjects are exempt from the `scope:` rule). Never edit a
   `fixup!` subject: autosquash matches it verbatim.
4. **Squash and push**: `GIT_SEQUENCE_EDITOR=true git rebase -i --autosquash
   <base>`, rerun the checks the findings move, then
   `git push --force-with-lease private HEAD:<branch>`. The PR head is the
   squashed result; no fixup commit is left on the branch.
