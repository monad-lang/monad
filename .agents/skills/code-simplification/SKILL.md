---
name: code-simplification
description: Simplify Monad code that is correct but written the long way — single-constructor types, positional patterns, if-chains, forwarder shims, List.cons chains — using the repo's own style doctrine and the linter as the oracle.
---

# Simplifying Monad code

A simplification is a change that makes a file easier to read **without**
changing what it computes. This skill is for the case where the code
already works and `monad check` already passes, but it is written the long
way around.

Two rules govern everything below:

1. **One simplification per commit.** Each rewrite has its own failure
   mode. Batched together, a breakage has many suspects.
2. **`monad test`, not just `monad check`, is the gate.** See "Verifying" —
   the checker is silent about the single most common way a
   simplification breaks.

## Find candidates with the linter

The repo ships a linter whose rules are exactly this doctrine, machine-checked.
Run it before reading the file:

```bash
monad run motes/linter/src/main.mo -- --list-rules        # what exists
monad run motes/linter/src/main.mo -- path/to/file.mo     # what it finds here
```

Rules that matter for simplification, with their default levels:

| Rule | Default | Means |
|---|---|---|
| `single_ctor_type` | allow | a `type X { mk ... }` that should be a `struct` |
| `wide_positional_pattern` | warn | positional binders on a struct-like value |
| `nested_if` | warn | an `if` inside an `if` |
| `unused_use` / `unused_open` | warn | dead imports (delete them — a simplification with no risk) |
| `unused_def` | allow | a `priv` def nothing reaches |
| `list_cons_chain` | allow | `List.cons a (List.cons b ...)` instead of `[a, b]` |
| `forwarder` | allow | a nullary def that only names another def |

The `allow` rules are off by default because the corpus has legitimate
uses; ask for them explicitly while working:

```bash
monad run motes/linter/src/main.mo -- --deny single_ctor_type,forwarder,list_cons_chain,unused_def <file>
```

**Silence a rule you deliberately keep** rather than editing the rule:

```monad
#[allow unused_open] use io {read}
```

## The simplifications, in order of payoff

### 1. Delete dead imports and unused `priv` defs

Zero risk, so do it first. `unused_use`/`unused_open` report a name that
appears nowhere but its own import line; `unused_def` reports a `priv` def
nothing in the file reaches.

- Keep `pub use` — that is a re-export, and the importers are in other
  files this rule cannot see. It is never flagged, so do not "fix" a
  `lib.mo` hub anyway.
- `unused_def` cannot see references produced by a **macro** (the index is
  built pre-expansion). Verify by hand that nothing derives it before
  deleting, or you will break a `#[derive]`.

### 2. Single-constructor `type` → `struct` (AGENTS.md rule 1)

```monad
// before
type Point { mk (x : I64) (y : I64) }
def get_x (p : Point) : I64 := match p { Point.mk x _ => x }

// after
struct Point { x : I64, y : I64 }
def get_x (p : Point) : I64 := p.x
```

**Do this one in its own commit, and never inline during another
rewrite.** `plans/implementations/code-style-and-lint-enforcement.md`
Phase 7 records the hazard: adding a struct field breaks every
*positional* match on it at run time with no diagnostic naming the site
(`expected N constructor fields, got M`). So:

- `grep` the whole tree for positional matches on the type before you
  convert, not just the file you are editing.
- A **parameterized** single-ctor type is **not** convertible —
  `struct F (A : Type) { ... }` does not parse. The linter's
  `single_ctor_type` counter separates these; do not force it.
- A type with **no named fields** (`type Unit { unit }`, a dependent
  constructor) buys nothing as a struct. Skip it.

### 3. Positional pattern → field pattern (rule 2)

Only for a scrutinee that is a **struct or a single-constructor type**.
Positional destructuring is *correct* for a multi-constructor sum — that
is why the linter checks the scrutinee's constructor count instead of
counting binders.

```monad
// before
match cfg { Config.mk name port verbose => ... }
// after — bind only what you use
match cfg { { name, port, .. } => ... }
```

Prefer `value.field` when you need a single field and have the value.

### 4. `if beq x "a" else if beq x "b"` → a real lookup (rule 6)

A chain of string comparisons for genuine key→value dispatch is a map
written the hard way (rule 6). Self-hosted, use the `str_map_*` /
`modpath_map_*` helpers — **not** the `Map` class, whose instance
resolution has known bugs.

Measure before converting a table that is **rebuilt per call**: building
a map on every invocation can be slower than five string compares.

### 5. One-line forwarder shims (rule 7)

```monad
// before
def empty : List I64 := List.empty
// after — call List.empty at the use site
```

`AGENTS.md` rule 7 is explicit: call the standard library directly. Two
exceptions that are **not** simplifications:

- a nullary def that exists to give a value a name (`Build.no_exe_path_error`
  is a `String` constant expressed this way) — that is documentation;
- a forwarder that pins a type so inference succeeds. Annotate a local
  instead of adding a def, but do not delete one that is load-bearing.

### 6. `List.cons` chains → list literals (rule 8)

```monad
// before
List.cons a (List.cons b List.empty)
// after
[a, b]
```

**This is syntax-level only, not a free win.** List literals desugar to
`FromListLiteral.cons`/`.empty` **class-method calls** resolved through
instance resolution (`init/src/prelude.mo`), with a documented fallback to
runtime class dispatch when the desugaring does not resolve. So:

- it is a readability change with a small run-time cost, not an
  optimisation;
- a single `List.cons` with a tail (`List.cons x rest`) is **not** a chain
  and has no literal form — leave it.

### 7. `nested if` → `match` or a combined condition (rule 4)

```monad
// before
if a then (if b then 1 else 2) else 3
// after
if a && b then 1 else if a then 2 else 3      // when the arms allow
// or, for genuine multi-way dispatch:
match Pair.pair a b { Pair.pair true true => 1, ... }
```

Nested `if` is not always wrong — a two-level guard on distinct
conditions can read better than the alternatives. `nested_if` warns so
you look at it, not so you mechanically rewrite it.

### 8. Delete dead and duplicated code (rule 5)

In a file you are **already** touching. Do not open a file only to hunt
for dead code — that is a separate campaign, and the
`code-style-and-lint-enforcement` plan tracks it.

## Verifying

In this order, and the order matters:

```bash
# 1. types
monad check <file>

# 2. behaviour — THE STEP THAT CATCHES STRUCT-FIELD BREAKAGE
monad test <the mote>

# 3. the simplification is actually gone from the linter's view
monad run motes/linter/src/main.mo -- --deny <rule> <file>

# 4. nothing else regressed
git diff --stat
```

**`monad check` alone is not sufficient for any change touching a
struct or a `type`.** The recorded failure mode
(`MatchTraversalMismatch`) is silent under `check` and only surfaces when
the code is *run*. If `monad test` is slow, run the one test file that
covers the type rather than skipping the step.

## When NOT to simplify

- The code is in a **hot path** and the "simpler" form adds indirection.
  This is why `List.cons` chains and map tables are metric-only.
- The shape is **deliberate documentation** — a named constant, an
  explicitly-typed forwarder.
- The rewrite needs a **visibility change** to compile (a `priv` def you
  must `pub` to reach from another file): that is a design change, not a
  simplification, and belongs in its own commit with a reason.
- You cannot run `monad test`. A simplification you cannot verify is a
  guess.

## Reporting

Say what changed and what you verified. "Converted `Point` to a struct,
grep'd for positional matches (3 sites updated), `monad test motes/canopy`
passes 42/42" is a useful report. "Simplified the code" is not.
