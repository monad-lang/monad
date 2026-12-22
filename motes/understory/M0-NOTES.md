# M0 landed — review notes and drift against `plans/products/understory-architecture.md`
#
# (Extended 2026-12-05 with `motes/css` Phase 0 and Understory's style stage — see §6.)

The plan document lives in a **separate repo** (`/home/anderscs/src/monad-plans`,
reachable here as the git-ignored `plans/` symlink). This session could not write
it, so the corrections and findings from landing M0 are recorded here instead. They
should be folded into the plan (as a `plan:`-prefixed commit in that repo) the next
time it is edited.

Landed: `motes/understory/` — `mote.toml`, `src/types.mo`, `src/stage.mo`,
`src/reference.mo`, `src/style.mo`, `src/lib.mo`, `src/tests/frame_tests.mo`,
`src/tests/style_tests.mo`, plus the `motes/understory` entry in the root
`mote.toml` `[workspace] members` and `[workspace.dependencies]`.

Also landed: `motes/css/` Phase 0 (§6) and the Understory style stage that consumes it.

Verified on HEAD `74d9b3c` with `monad` (nightly `nightly-2026-12-02-7a9bd5e2`):

- `monad check motes/understory` — 5 files, 0 errors (at the default affine mode,
  `error`; no `[affine]` exception was needed).
- `monad test motes/understory` — 20/20.
- `monad fmt --check motes/understory` — clean.
- `monad check motes/canopy_layout motes/canopy_paint motes/canopy` — 0 errors,
  258 warnings (all pre-existing; those motes carry `[affine] mode = "warn"`).

---

## 1. Decisions taken (user, 2026-12-05) — plan §"Repo" and §10 Q2 now answered

| Question | Decision | Where the plan should record it |
|---|---|---|
| Where does Understory live? | **`motes/understory/` in the Monad workspace**, not a standalone `../understory` workspace | The header table's `Repo` row |
| M3 layout vs `motes/canopy_layout`? | **A NEW block/inline solver in Understory, reusing the geometry vocabulary** (`Point`/`Size`/`Rect`/`Edges`), not extending `canopy_layout`'s flex model | §2 and §8's M3 row |
| M2 CSS? | **A shared `motes/css` mote**, i.e. adopt `library-ideas/css.md` Phases 0–4 rather than a private parser | §10 Q2 — answered **yes, extract it** |
| First scope? | **M0 only**, then re-plan from what it teaches | §8 |

---

## 2. Drift found against the plan (for §2, §5.4, §6.2, §9)

### §2 substrate table — four rows are stale

The table says box layout, display lists and font metrics are **Absent**. They are
not, and M3/M5 should align with what exists rather than inventing a second
vocabulary:

| Plan said | Tree at `74d9b3c` |
|---|---|
| **Box layout** absent | `motes/canopy_layout`: a pure measure/arrange solver over a `LayoutSpec` ADT (leaf / flex / overlay / sized / box), with `Point`/`Size`/`Rect`/`Edges`, `Rect.contains`, `Rect.pad`/`expand`/`intersect`, `lines_of` greedy wrapping, and a `TextMetrics` seam. 40+ golden tests. |
| **Display list / paint** absent | `motes/canopy/src/display.mo`: `DisplayItem` with `draw`/`chrome`/`caret`/`selection`/`push_clip`/`pop_clip`, `DisplayList`, `offset_items`, `scale_items`. P8's nesting property already has a representation. |
| **Font metrics / text shaping** absent | `motes/canopy_text`: TrueType (`sfnt`/`cmap`/`glyf`/`kern`) parsing, `Font.measure`/`prefix_width`, and word-based greedy `linebreak.wrap`/`breaks`. §6's "fixed-advance approximation" is a *choice*, not a limitation. |
| **CSS** absent | Still true. `oak_ui/src/css.mo` only *emits* CSS strings. `motes/css` is 0% (`library-ideas/css.md`). |

### §5.4 — OBSOLETE: instance signatures ARE now checked

§5.4 says "an instance method's signature is never compared to its class
declaration" and calls it a limitation the proof obligations depend on. **It is
fixed.** On `74d9b3c` this compiles no longer:

```monad,ignore
pub class Peek A { def peek : A -> Pair A A }
pub struct Line { used : I64 }
pub instance Peek Line { def peek (l : Line) (extra : I64) : Line := l }
```

It now reports

```
error: instance method `peek` of class `Peek` has type (Line -> (I64 -> Line)),
but the class declares (Line -> (Pair Line Line)) in Peek.peek
```

(`lang/src/typecheck/diagnostic.mo:136`, the `instance_method_signature` arm, pinned
by `lang/src/tests/typecheck_negative_tests.mo:781` under the heading
"Instance methods against their class (ISSUE-14)"). The proof obligations P3/P4/P7
are therefore stronger than §5.4 states: the dictionary *is* checked against the
interface. `implementations/instance-method-signature-unchecked.md` needs closing.

### §1.1 / §6.2 — `BEq` instances are not where the plan says

§6.2 says "`List`, `Pair` and records already have instances". Measured:

- `BEq (List A)` is in **`std/src/list.mo:43`**, not `init`. Without `use std::list`
  it does not resolve (`no instance of BEq for (List I64)`).
- **`Pair` has no `BEq` instance at all** (`no instance of BEq for (Pair I64 I64)`).
- A record needs `#[derive BEq]` (from `std::derive`), and it works over a record
  whose fields all have instances. `Rect` had none, so `motes/understory` writes one.

Consequence for P6: `Frame` equality needed three hand-written/derived instances
(`Rect`, `NodeKey`, `Box`) plus derived ones on `Command`/`Frame`, not "records
already have instances".

### §9 gap 5 — the `derive_copy` failure has TWO causes

The gap records that a missing `use std::derive {derive_copy}` silently no-ops and
surfaces as an affine error. Reproduced. But `canopy_layout/src/types.mo` records a
second, independent cause: the derive macro is registered by `std::derive`, so a
mote that depends on `init` alone cannot use it at all ("no macro named `Copy`" /
"unknown derive target `Copy`"). `canopy_layout` writes its `Copy` instances by hand
for exactly this reason, and `motes/understory` does the same.

### §9 gap 8 — still true

`combine.scoped` is still private (`std/src/concurrent/combine.mo:180`, `def scoped`,
no `pub`). Only `sleepIO`, `all`, `race`, `timeout` are public.

### §6.2 — `Document` needs an arena, and the plan's sketch has none

The plan's `Document` is `{ roots, generation }`, but §6.2's own prose says a
document is "a flat `List Node`". The landed type carries `nodes : List Node` as
well, because a `NodeKey` that indexes nothing is not a key.

---

## 3. NEW finding — the affine rule blocks P6 as literally worded

This is the one finding M0 produced that changes a gate's *wording*, and it belongs
in §7/§9.

A `Frame` and a `Document` are affine, so **a test cannot reuse one binding**. Both
of these are rejected, the first with "`f` : Frame is used 2 times but is affine":

```monad,ignore
let f := frame doc sheets vp in
Bool.and (I64.beq (Frame.box_count f) 0i64) (I64.beq (Frame.command_count f) 0i64)
```

```monad,ignore
let d := doc_of 4 in
let a := frame d no_sheets vp in
let b := frame d no_sheets vp in
a == b
```

That is §1.1's design working as intended — a frame is produced once and consumed
once — but it means **P6 ("run `frame` at 1/2/4/8 fibers and compare with `==`) is
not writable as one document fed to several runs.** The honest form of the test is
*two equal inputs*, which is what `frame_tests.mo` does (`doc_of n` is pure, so
calling it twice yields two equal values). The alternative, if a genuinely shared
input is wanted, is to rebuild the document per run through `Shared`, which makes
the test measure something else.

Two consequences worth stating in the plan:

1. P6's gate should be reworded to "`frame` on *equal* documents at 1/2/4/8 fibers
   gives equal frames".
2. **One assertion per test** is a consequence rather than a style preference: a
   test that asks two questions about one value needs two values. This shows up
   throughout `frame_tests.mo` and will shape every later test file.

Note also that `#[derive Copy]` does **not** apply to `Frame`/`Document` by design:
giving a `Document` a `Copy` instance would let two threads each think they own it,
which is the exact hazard the rule exists to prevent. `motes/understory` gives
instances only to `NodeKey`, `Viewport`, `Attr`, `Stylesheet` (identifiers and
geometry, where reading a field twice is ordinary) and to `Stage` (a bundle of
immutable closures, needed for `Stage.with_paint` and friends to compose).

---

## 4. Minor corrections

- **`I64` has `lt`/`gt` and no `le`** (`init/src/number.mo:217,220`). Code that
  wants "count reached zero" writes `if I64.lt count 1i64 then ...`, not `le count
  0i64`. Worth knowing before M3's loops.
- §5.2's `Specificity` snippet's trailing sentence ("nothing checks that it does,
  which is §5.4") is obsolete along with §5.4.
- §9 gap 4 (`String.get_char` decodes per call) is still true; `motes/canopy_text`
  works around it the way the gap describes.
- §9 gap 3's citation `runtime/src/runtime_core.c:1255` is correct (re-verified).
  The comment lives at `:1255`; `monad_release` itself is at
  `platform_posix.c:87`.

---

## 4b. NEW finding — a bare type name in this mote collides with `canopy`

`motes/canopy/src/headless.mo:36` already declares `pub type Frame (Msg : Type)`,
a single-constructor parameterised type. M0's frame struct was called `Frame` at
first, and `scripts/check-style-ratchet.sh` failed with
`wide_positional_pattern_violation: 421 -> 432 (+11)`: the style metrics key wide
positional patterns by **bare** type name across the whole corpus, so a second
`Frame` (a `struct`, i.e. a "named field type") reclassified `canopy`'s eleven
convertible-struct patterns as violations. Nothing failed to *compile* —
whole-program qualification kept the two apart — so this is exactly the class of
problem the plan's §9 gap log should carry: the ratchet is what noticed.

The type is therefore `EngineFrame`. Two things worth carrying into M1–M7:

- The plan's `Frame` name is not available in the workspace scope while `canopy`
  declares `Frame`. Either this mote's is `EngineFrame` (chosen) or `canopy`'s is
  renamed; the plan should say which.
- **Before adding any type to this mote, grep the corpus for the bare name.** The
  names already taken that matter for a browser engine are `Frame` (canopy),
  `Command` (oak/trunk and `cli`), `Node` (`xml_html`, `oak`), `Element` (oak/trunk),
  `Primitive` (canopy), `Size`/`Rect`/`Point`/`Edges` (`canopy_layout` — shared on
  purpose here). `Command` and `Box` survived only because the corpus's existing
  ones are multi-constructor sums or already-named types, which is luck rather than
  design.

---

## 5. What M0 did NOT build, and why (matching the plan's own order)

- **No `StageDescriptor`/`Requires`/`satisfied`** (§4.1). Capability checking is
  M6's job and it needs Loom's `Loader`, which is landed (`motes/loom/src/loader.mo`)
  but whose *contract* Understory has not yet needed. Building a capability checker
  with nothing to check against is the speculation §3.3 argues against.
- **No `StyledTree` type.** `Stage.style`'s output is a `Document` for now. M2
  designs the real type; inventing a placeholder would give that change a migration
  to pay for.
- **No fibers.** M4. `Stage`'s fields have no `IO` in their types, which is the
  property M4 relies on.
- **No P1–P8 proof statements.** They land with the stage each one constrains, so an
  obligation is never recorded against a function that does not exist.

---

## 6. `motes/css` Phase 0, and the style stage wired to it (2026-12-05)

The plan's §8 order is M0 -> M1/M2/M3. M0 shipped, and the review below found that
M2 was the higher-value next push because **nothing else depends on M1**: the HTML
parser is a leaf, while CSS unblocks the cascade the proof obligations P3/P4 name.
So `motes/css` Phase 0 landed first, then Understory's style stage on top of it.

### `motes/css` — Phase 0 (commit `54442a64`)

Per `plans/library-ideas/css.md` Phase 0: the value model, the printer and the error
type, with the `.oak-btn` golden test as the gate. `monad test motes/css` 15/15.

Three decisions the plan left implicit and the implementation settled:

| Question | Answer, and why |
|---|---|
| `Decl` or `CssDecl`? | **`CssDecl`.** `lang/src/types.mo` already declares a bare `Decl`, and the style metrics key wide positional patterns by BARE type name, so a second `Decl` reclassified twelve of `lang`'s patterns as violations (421 -> 438). Identical in kind to the `EngineFrame` collision in §4b -- and it confirms that gap's advice: **grep the corpus for the bare name before declaring a type in a new mote.** `Rule` collides with `motes/linter`'s but is multi-constructor there, so it is harmless. |
| Does a rendered list terminate each element with a newline, or join? | **Join.** The "each declaration plus a newline" spelling emits a blank line before every closing brace; the golden test caught it. |
| How is mutual recursion handled? | `render_at_rule` and `render_items` are mutually recursive (an at-rule body holds items, an item may be an at-rule) and the structural check follows only SELF-recursion, so `#[terminating]` is required. The measure is real: each cycle descends one at-rule nesting level. |

`url()` arguments print **unquoted** (`url(a.css)`, not `url("a.css")`), which is the
canonical spelling and what makes the round-trip a fixpoint. That is a printer rule the
plan does not state and Phase 2's parser must mirror.

Gate met, including "no `motes/css` source imports `oak` or `xml_html`": the only
imports are `std::list`, `std::derive`, `lib::*` and (from the tests) `css::lib`.

### The Understory style stage (commit `0d7639a7`)

`src/style.mo` replaces the `Document -> Document` placeholder with a real
`style_reference : I64 -> List Sheet -> StyledTree`: every rule applies to every node,
the last declaration for a property wins, and declarations inside an at-rule body are
walked rather than dropped. `src/tests/style_tests.mo` pins exactly those properties so
M2's real cascade can be diffed against them.

**The affine rule dominated this, and three of its lessons are reusable:**

1. **It found a real inefficiency.** The obvious spelling computed the cascade inside
   the per-node loop; the rule rejected it for reading `sheets` once per element. The
   fix (compute once, share the result) is also the faster program. That is the rule
   doing design review rather than being an obstacle.
2. **`Shared` is the right handle, but `Shared.get` returned a VIEW.** (The call is
   `Shared.read` now — the `Shared.get` names in these notes record the API as it was when
   the bug was found.) A `Shared (List A)`
   handle is `Copy` unconditionally, so the handle may be reused across nodes; the
   payload may not be stored, so each node rebuilds an owned list from the view. That
   per-node copy is not a workaround -- M2's real cascade gives each element its own
   resolved set anyway.
3. **`Clone.clone` on a `List` does not resolve a dictionary; it fails at RUNTIME.**
   `[Clone (List A)]` / `Clone.clone (Shared.of xs)` selects the bare class method, an
   instance is never found, and a *compiled* binary reports "no instance found" while
   `monad check` is clean. A hand-written walk is both clearer and checkable. Worth
   knowing before M3, where list manipulation is the main activity.

### What is still open for M2 proper

- `Stage`'s `style` field is still `Document -> List Stylesheet -> Document`. Wiring
  `StyledTree` through it is a change to `stage.mo` plus `reference.mo` and touches no
  other module, as §4.1 predicted.
- Selector matching (`Css.matches`) and the real cascade (`Css.cascade`) are Phases 3-4
  of the CSS plan, not of this one.
- `motes/css` has no parser yet, so an engine reads sheets built by hand. Phase 2 of
  the CSS plan is what lets Understory M1's parser feed M2's stage.

---

## 7. `motes/css` Phase 1 — the lexer and the declaration grammar (2026-12-05)

Per `plans/library-ideas/css.md` Phase 1: `src/lex.mo` (cursor, trivia, token and component
scanners) + `src/parse/decl.mo` (the declaration grammar) + `src/parse.mo` (the entry points),
with two test files. Verified: `monad check motes/css` 0 errors 0 warnings, `monad test
motes/css` **86/86**, `monad fmt --check` clean, `scripts/check-style-ratchet.sh` ok,
`monad test motes/understory` 30/30, `monad check motes/canopy*` 0 errors.

### The gate, and what it is actually measured on

The plan's Phase 1 gate is "`color red;` reports `err_syntax` at the byte of `red` and
`CssError.position` renders `1:7`; round-trip over 40 hand-written declaration fixtures". Both
halves land, plus something stronger that the plan does not ask for and that is worth more than
the 40: **all 380 distinct declarations `motes/oak_ui` ships are extracted into
`src/tests/oak_ui_declarations.mo` and every one is asserted to parse AND re-print to itself.**
That is the declaration half of Phase 2's "the whole oak_ui sheet parses" gate, available a phase
early -- and it is what caught the printer bug below.

### Decisions the plan left implicit

| Question | Answer, and why |
|---|---|
| A `Css.Cursor` struct, or parsec's `Text`? | **A struct WRAPPING `Text`.** `Text` already is "suffix + absolute offset", so a from-scratch cursor would have re-earned `Text.of_string`'s single `strlen` and `Input.input_scan`'s monomorphic loop. The wrapper keeps the plan's vocabulary (`Cursor.peek`/`advance`/`slice`) and costs one field read. It also needs its OWN `Input Cursor` instance delegating to `inner` -- see the codegen trap below. |
| A new `CssParse` result type? | **No.** `Result CssError (Pair CssDecl Cursor)` is two things that already exist. A bespoke wrapper would be a third name for them. |
| Where does a top-level `,` live? | **A component (`Component.comp_comma`), not a list split.** CSS comma lists nest (a function's args and a top-level value list both use them), so `List (List Component)` would have to encode which level a comma is at. One leaf, one reader, and the printer owns the spacing. This is a SIXTH constructor the plan does not have. |
| Is `:` a value stop? | **Yes.** Without it `color: red background: blue` parses as ONE declaration whose value is `red background : blue` -- i.e. a missing semicolon is *silently* absorbed. With it the error lands on the offending colon. Found by driving the parser from a `monad run` program, not by reading the code. |

### Bugs the tests caught (all in code written in this session)

1. **`skip_trivia` looped forever on an unterminated comment.** `skip_comment` hands back the
   opening cursor when the input ends first, and `skip_trivia (skip_comment body c)` then
   re-enters with the same cursor. A `monad test` run hung for six minutes rather than failing --
   worth remembering, because a hung gate reads like a slow machine. Fixed with
   `skip_comment_trivia`, which stops when the comment did not close.
2. **The comma printed twice** (`a ,, b`): `render_component` emits `comp_comma` as `,` AND the
   separator logic added another. The fix is that the separator is decided by the NEXT component,
   not by a generic join.
3. **`width: 100 %` is genuinely two tokens.** My first fixture asserted the printer would merge
   them; it must not. A fixture that "corrects" the author's value is a printer that rewrites
   what was written, which is the one thing the round-trip contract forbids.

### Substrate traps worth carrying to Phases 2-4

- **A class method on a wrapper type fails at CODEGEN, not at check.** `Input.input_scan` on a
  `Cursor` with no `Input Cursor` instance reported `no instance found for
  parsec.input::Input.input_scan` while `monad check` was clean. Every `Input`/`Copy`/`Clone`
  method reached through a wrapper needs its own instance. (Same family as the `Clone (List A)`
  finding in §6.)
- **`quote` and `open` are reserved keywords** (`RESERVED_KEYWORDS`,
  `rust/core/src/parser.rs:66`). AGENTS.md lists this hazard and it still cost two rounds,
  because the diagnostic for a reserved keyword in a `(name : Type)` position points at the
  *previous* declaration (`expected '(' at 123:5`). If a def that looks fine reports a parse
  error on the line above it, grep its parameter names against that list.
- **EVERY match arm needs a trailing comma, including non-final ones.** `Option.none => a` then
  `Option.some b => c,` produces the same "expected '(' at the PREVIOUS def" symptom.
- **A `match` binder is typed by the payload variable, not by the constructor.** Reading one
  twice is an affine warning (`b : A is used 2 times`). The fix is parsec's own
  `number_body_out` shape: destructure in one def and pass the pieces to a def whose parameters
  are TYPED (`(b : U8)`, `(c : Cursor)`). Six warnings in `lex.mo` and two in `parse/decl.mo`
  were this; all eight are gone.
- **Mutually recursive defs need `#[terminating]`** even when the measure is real: the
  structural check follows only SELF-recursion. `read_component` -> `ident_or_function` ->
  `function_component` -> `general_function` -> `read_components` is one such cycle, and so are
  `string_body`/`string_escape` and the `url` readers.
- **`Cursor.slice` must slice the SUFFIX**, not the whole source at `from`'s offset
  (`Cursor.text from n`), or every token copy is O(remaining input).
- **Monad has no type-alias syntax.** `pub type Cursor := Text` is `expected '('`; the wrapper
  struct above is the answer, and `pub def Cursor.type : Type := Text` is not valid either
  (`expected : return type`).

---

## 8. `motes/css` Phase 2 — the sheet walk (2026-12-05)

`src/parse/rule.mo` (selector text, rule bodies, at-rule bodies) + `Css.parse`/`Css.parse_with` in
`src/parse.mo`, with `src/tests/oak_ui_sheet.mo` (the corpus) and `src/tests/sheet_tests.mo` (the
gate). Verified: `monad check motes/css` 0 errors 0 warnings, `monad test motes/css` **105/105**,
`monad fmt --check` clean, `scripts/check-style-ratchet.sh` ok, `monad test motes/understory`
30/30, `monad check motes/canopy*` 0 errors.

### The gate is met, on the corpus the plan names

Phase 2 asks that "the whole oak_ui sheet corpus parses ... and re-renders to a fixpoint".
`oak_ui_sheet.mo` holds the 13 `Ui.css_*` raw strings byte for byte (a Python re-extraction
compares them chunk for chunk), and `sheet_tests.mo` asserts, over all 13:

- every sheet parses, and the failure report names the sheet and the diagnostic;
- `to_string (parse (to_string (parse s))) == to_string (parse s)` -- the plan's own property;
- the printed form re-parses to a sheet that prints identically (the parse half of the same
  property, which the first alone would not catch);
- 913 declarations and >100 rules and >5 at-rules actually came out, so a walk that produced
  almost nothing could not pass;
- no rule has an empty selector;
- every at-rule prelude survives the round trip verbatim;
- pretty and minified prints are the same value (equal once whitespace drops).

913 is also what an independent Python extraction of `prop: value;` runs from `Ui.css_*` counts,
which is why the floor in the test is 900 and not a rounder number.

### The change the plan does not anticipate: the prelude is a `String`, not a component list

The plan's `Item` sketch carries `prelude : List Component`. **That cannot represent the at-rules
the tree ships.** `@media (max-width: 640px)` begins with `(`, and `(` is an atom stop in `lex.mo`
(the open paren is only consumed by the FUNCTION reader, which requires an IDENT before it), so a
prelude that starts with a parenthesis has no component to read: the list comes out empty and the
printer emits a bare `@media {`. Phase 1's `:`-is-a-value-stop rule makes the prelude's `:` a
terminator as well, so even a prelude that got partway would stop.

The field is therefore a verbatim `String`, which is what the plan's own prose says ("Prelude kept
verbatim") and the only shape that round-trips. `render.mo` prints `@name prelude` with the prelude
as-is. This is a type change to `Item`, so it also changed `Item.at_rule`/`Item.at_block`'s
signature; the only call sites were the golden test and one `motes/understory` style test, both
updated.

### Other decisions

| Question | Answer, and why |
|---|---|
| Where does the selector split into a list happen? | **At the walk**, on `,`. `Rule.selectors` is already `List String`, so splitting later would mean re-parsing text the walk just produced. Phase 3 replaces the reader, not the field. |
| How is selector text normalised? | **One space per trivia run, ends trimmed, nothing else.** `tidy` is `String.trim` and NOT an interior collapse: an attribute value may legitimately hold two spaces (`[title="a  b"]`) and the capture keeps it verbatim, which is the same reason the plan keeps an unmodelled selector's text. |
| Is `{` inside a selector an error? | **Yes when nothing precedes it.** `{ color: red }` has no subject and would print back as a selector-less rule. `}` and end-of-input in selector position are errors too. |
| What does `depth_limit` bound? | **At-rule nesting only** (the only form that nests in CSS), checked before recursing. 70 unclosed `@media` gives `err_unsupported`, not a stack overflow -- and there is a test for exactly that. |
| Is there a `parse_with`? | **Yes**, `Css.parse_with depth_limit source`, per the plan. A caller pasting untrusted text may want a shallower limit; a generator emitting a known-deep prelude may want more. |

### Trap: a `String.concat_list` of long raw strings fights the `lines_over_120` ratchet

The fixture is ~33 KB of CSS. Emitting it as raw strings means some source LINES are long, and the
ratchet counts source lines, not rendered ones. Two further wrinkles cost three iterations:

1. `monad fmt` re-indents the elements of a `String.concat_list` literal to 24 spaces, so a chunk
   sized to fit at column 14 does not fit after formatting. The fix is one `def` PER SHEET at top
   level (`def css_base : String :=`), which keeps the indentation shallow and lets `fmt` leave it
   alone.
2. The chunker must keep each newline at the END of the chunk it terminates, or a leading newline
   (`Ui.css_*` strings all start with one) is lost and every fixture is off by a byte. The
   generator asserts `"".join(chunks) == text` and a separate Python pass re-extracts the corpus
   and compares, so the fixture cannot silently drift.

---

## 9. `motes/css` Phase 3 — selectors and specificity (2026-12-05)

`src/selector.mo` (the `Simple`/`Combinator`/`Selector` model, `Specificity` and its comparison) +
`src/parse/selection.mo` (the two-pass parser) + `src/tests/selector_tests.mo`. Verified: `monad
check motes/css` 0 errors 0 warnings, `monad test motes/css` **147/147**, `monad fmt --check` clean,
`scripts/check-style-ratchet.sh` ok, `monad test motes/understory` 30/30, `monad check motes/canopy*`
0 errors.

### The gate

Phase 3 asks for two things, and both are pinned:

- a **30-case hand-computed specificity table** transcribed from Selectors Level 4 §18, written
  twice: once as ~30 individual tests (so a failure names the rule that broke) and once as the
  `table` def that `test_the_table_holds_thirty_cases` counts. Every case agrees.
- **every selector in the oak_ui corpus is structurally parsed**: each comes back with at least one
  non-empty compound part and exactly one fewer combinator than parts, across all 13 sheets and into
  at-rule bodies.

### Four bugs the table caught in code written here (all in the same afternoon)

The specificity table is the most valuable artefact of this phase, and not because it passes -- because
it failed four times, each time on a real defect in the code I had just written:

1. **No nesting tracking in the splitter.** The doc comment claimed `[title="a b"]` and `:is(.a, .b)`
   stayed one part; the code split on every space. The table's `:is(#a, .b)` case reported `parts=2`.
2. **A `(0,1,0)` seed on the `:is`/`:not`/`:has` maximum.** Seeding the fold meant the seed won every
   comparison against a type-only argument, so `:is(a, b)` scored `(0,1,1)` instead of `(0,0,1)`.
3. **The text fallback ignored TYPE selectors entirely**, so `:not(a)` and `:is(a, b)` scored
   `(0,0,0)` -- below `*`, which is the one outcome a conservative fallback must never produce.
4. **Quotes were tracked as brackets.** `[href^="https"]` opened a level at the `"` and closed it at
   the `]`, leaving depth 1: the selector got NO parts and fell back. The fix is to not track quotes
   at all -- they only ever appear inside a `[…]` or `(…)`, whose bracket already protects them.

A separate bug from `monad run` probing: **combinators came back reversed** (`a > b + c` gave `+ >`)
because the split accumulated them and the assemble step reversed only the parts.

### Decisions

| Question | Answer, and why |
|---|---|
| `Selector.parts : List Css.Simple` (the plan's sketch) or `List (List Simple)`? | **The nested form, with a parallel `combs` list.** `.a.b` and `a.b` are different selectors, and a flat list cannot say where one compound part ends. This is the one place the phase departs from the plan's data sketch, and the departure is forced. |
| Does `parse_selector` return a `Result`? | **No.** It is total: an unmodellable selector keeps its `text` and gets zero `parts`, so the printer reproduces it verbatim -- the contract `Rule.selectors` has offered since Phase 2. A specificity is still computed from the text, because the cascade must not skip a rule it could not parse (that would reorder the sheet). |
| Is `&` an error? | **No**, it is `Simple.simple_nesting`, worth `(0,0,0)`. Resolving it is a nested-CSS concern; the grammar's job is to represent it. |
| Is `:nth-child(2n+1)` parsed? | **Only its `of S` suffix**, by searching for ` of `. The `An+B` microsyntax contributes nothing to specificity, so there is no reason to understand it -- and `find_of` is ~10 lines instead of a sub-grammar. |
| What does an unknown pseudo-class score? | **(0,1,0).** It must never be worth LESS than a known pseudo-class, or an unknown selector silently loses the cascade. |

### Trap carried forward

`Item`/`Rule`/`Selector` constructors are reached through `use css::lib {...}` as bare names. A
QUALIFIED constructor in a PATTERN (`css::lib::Item.item_rule r => …`) is a parse error -- the same
limitation the plan notes for qualified term references. Import the constructor and match on it
unqualified.

---

## 10. `motes/css` Phase 4 — matching and the cascade (2026-12-05)

`src/cascade.mo` (`CssElement`, `Origin`, `Matched` and the four-key comparison) + `src/matching.mo`
(`matches`, the attribute operators, the structural pseudo-classes, the sheet-level `cascade`) +
`src/tests/cascade_tests.mo`. Verified: `monad check motes/css` 0 errors 0 warnings, `monad test
motes/css` **196/196**, `monad fmt --check` clean, `scripts/check-style-ratchet.sh` ok, `monad test
motes/understory` 30/30, `monad check motes/canopy*` 0 errors. **All four phases of
`plans/library-ideas/css.md` are in.**

### The gate

Phase 4 asks for a cascade table of at least 20 hand-written cases plus "the oak_ui corpus ranks
deterministically". `cascade_tests.mo` has **49 tests** covering:

- matching: type/class/id/attribute (all seven operators)/universal, every combinator (`>` and
  descendant INCLUDING the "child must not skip a level" and "descendant must" pair), `:first-child`,
  `:nth-child(An+B)` with and without spaces, `:nth-of-type`, `:is`/`:where`/`:not`, `:root`;
- the cascade: source order, specificity, id-beats-class in both orders, `!important` against higher
  specificity AND against later source order, two importants falling through to specificity, the
  origin direction flip, and one-declaration-per-property with the first position kept;
- determinism: every one of the 13 corpus sheets cascades twice to the same answer, and the
  `Matched.lt` sort is consistent over every sheet's full match set.

### `css` stays markup-agnostic

Matching cannot take Understory's `Node` or oak's DOM (Phase 0's gate forbids the import), so `css`
owns `CssElement`: a tag, attributes, a parent link and a previous-sibling link. Nothing else is
needed, because a selector is matched RIGHT TO LEFT and so never looks at a child or a following
sibling -- which is also why a match costs the element's depth rather than the document's size.
`:first-child`/`:nth-child`/`:nth-of-type` are exact (they count backwards); `:last-child`,
`:only-child` and `:nth-last-child` need the FOLLOWING count, so `supports_pseudo` reports them as
unsupported rather than answering wrongly either way.

### Six bugs the tests caught in this session's own code

1. **`word_member` matched word SUFFIXES.** It scanned from every index and checked only the closing
   boundary, so `.btn` selected `class="oak-btn"` and button styles leaked onto unrelated elements.
2. **`matches` walked `parts` LEFT to right.** `parsed.parts` is in document order, so `section p`
   tested `section` against the element itself; every multi-part selector matched nothing.
3. **`:is(…)` used `List.all` instead of `List.any`.** `:is(.a, .b)` demanded BOTH arguments, so the
   rule applied to nothing.
4. **`split_on_comma` reversed twice.** `".a, .b"` came back `[" .b", ".a"]`, scrambling every selector
   list -- including the ones `:is` depends on.
5. Two of my own TEST premises were wrong, and both were worth fixing rather than deleting:
   `2n+1` is odd (index 2 is legitimately excluded), and `!important` is part of the compact
   rendering (`color:blue!important;`).
6. **`Element` was a bare-name collision with `canopy::types::Element`**, and the style metrics key on
   the bare name -- `motes/canopy/src/route.mo`'s `Element.button … =>` patterns started counting as
   MINE, raising `wide_positional_pattern_violation` by 32 with no change to canopy. This is the
   second time this hazard has bitten (`Frame` in §6, `CssDecl`/`Decl` in §6); the rule stands and now
   has a third data point: **rename to `CssElement` before writing the first match arm.**

### Traps carried forward

- **`match` is a reserved keyword.** `src/match.mo` loads as `lib::match`, and `use lib::match` is a
  parse error with no useful position. The module is `matching.mo`.
- **`List` binders may be read ONCE.** `Copy (List A)` is deliberately absent (`init/src/copy.mo`), so
  a retry loop that tests a candidate and then tries the next must thread a `Copy` value -- the whole
  `Selector` (which has `Copy`) rather than its `parts`/`combs`.
- **`init` ships no string-to-`I64`.** `parse_i64` in `matching.mo` is a hand-written digit reader
  (~25 lines) for the `An+B` microsyntax; it exists because `:nth-child` needs a number and there is
  nothing to call.
- **`Bool` ships no `eq`.** `important_differs` is `if a then Bool.not b else b`.
- **`I64` ships no `le`/`ge` and no `rem`.** `le_i64`/`ge_i64` and `is_divisible` (repeated
  subtraction) are local, and the `I64.beq x 0i64`-instead-of-modulo shape is the one to reach for.

---

## 11. Wiring `StyledTree` through `Stage.style` — the blocker found, the fix, and the landing (2026-12-05)

`motes/css` Phases 1-4 have landed (§7-§10), so the style stage can now do the real thing: walk the
document, ask `css` which declarations select each node, cascade them. That change was attempted and
**reverted uncommitted**, because it does not type-check, and the reason is structural rather than
tactical. Recording it here is worth more than a partial commit.

**STATUS: LANDED.** The blocker, the shape of the fix, and what actually turned out to matter are
below; the last subsection ("Resolved") is the record of the landing.

### What blocks it

`style_cascade : List Sheet -> Document -> StyledTree` must hand `sheets` and `doc` to a *recursive*
walk. Both are affine:

- `Document` is a struct of owned `List`s (`nodes`, `roots`), so it is not `Copy`;
- `List Sheet` is not `Copy` either (`init/src/copy.mo` declines `Copy (List A)` on purpose).

A `concat (one_tree sheets doc key …) (node_trees sheets doc rest …)` reads both binders **twice**, and
the checker rejects it: *"`doc` cannot be used more than once"*. `motes/css` itself never hits this
because `Css.cascade` takes one `Sheet` and one element and returns — it is not recursive over a
document.

The two escape hatches the notes already record do not fit:

- **`Shared`** (§6) returns a borrowed VIEW (today through `Shared.read`; `Shared.get` when these
  notes were written) that cannot be stored, returned, or handed to
  an owning parameter — and the walk would have to hand it down repeatedly. That is exactly the
  `borrowed_value_escapes` shape §6 warns about.
- **`Clone.clone`** (§6) on a `List` fails at RUNTIME for want of an element instance, so it is not a
  repair.

### The shape of the fix (for whoever picks this up)

Make the walk read each context **once per node** rather than once per recursion frame, by folding the
"look up this node" step into a single call whose RESULT the recursion carries:

```monad,ignore
// One call reads `doc`; the result (a list of child keys plus this node's element) is what recurses.
def step (doc : Document) (key : NodeKey) (ctx : Frame) : List StyledTree
```

with `Frame` a small `Copy` record (parent element, previous sibling, the `List Sheet` already reduced
to per-node winners). The consequence is that the walk cannot recurse through `node_trees sheets doc …`
at all: it must accumulate nodes in a work list (`List (NodeKey, Frame)`), which is also a better shape
for a 900-node document than native recursion.

Two smaller blockers found on the way, both worth knowing before starting:

1. **`StyledNode.of` takes a `NodeKey`** (the field is `index : I64` behind it), not an `I64`, and
   `Node.node_element` carries its own `key` — so a walk needs no separate index bookkeeping.
2. **`Node` is a sum whose `node_element` arm carries `(key, tag, attrs, children, parent)`.** Passing
   those five positionally is a wide pattern; destructure into a named-field record first or add a
   `Node.parts` accessor, or the `wide_positional_pattern_violation` ratchet fires (it keys on the BARE
   node name, which is `Node` — a name `motes/css` and every other mote also uses).

### Resolved — `Stage.style` is wired (commit after `0847704a`)

The work list landed, and the walk is a numbered fold rather than a recursive one. What actually
mattered, in the order the compiler forced it:

1. **A `Shared` handle per CONTEXT, a `Node` never stored.** `Document.nodes` and `List Sheet` each
   go behind `Shared.of` once, `style_cascade`'s body. `element_slot` then does exactly one
   `List.get i` on the payload `Shared.read` hands it, matches the `Node` INSIDE that expression,
   and returns an `ArenaSlot` built from `Copy` pieces (`String`, `List (Pair String String)`,
   `List NodeKey`, `Option NodeKey`). The `Node` itself never leaves the view, so
   `borrowed_value_escapes` never fires. `style_walk` is a counter to the arena length, which is also the better shape for a
   900-node document. **This is the fix §11 predicted, and it works as written.**
2. **`ArenaSlot` needs a hand-written `Copy` instance.** A struct is NOT structurally `Copy` — a
   two-field record read twice is still "used 2 times but is affine" — and `#[derive Copy]` is not
   available (`std::derive` registers the macro, and this mote writes its instances by hand). One
   `Pair.pair s s` is what makes `element_of` legal.
3. **A qualified constructor in a PATTERN is still a parse error** (`css::value::Item.item_rule r
   => …`), the limitation §9 records. Any def that must match a foreign constructor therefore needs
   the bare name, which made the next finding unavoidable.
4. **THE REAL BLOCKER WAS A NAME COLLISION, NOT THE AFFINE RULE.** Once `style.mo` imported
   `cascade`, `monad test motes/understory` failed with *"`Item` is referenced from understory::style
   but declared in canopy_layout::solver, css::value"* — and the elaboration error it reported was
   `walk_items: expected (Result CssError (Pair CssDecl Cursor)), found (Result CssError (Pair (List
   Item) Cursor))`, i.e. it named `css`'s parser, not this mote. `canopy_layout/src/solver.mo`
   declares a PRIVATE `struct Item` (a flex line item); the test driver's whole-program qualifier
   sees private declarations too and refuses a bare name two modules declare. `monad check` was
   clean throughout — only the test driver noticed. Renaming the private one to `LineItem` fixed it
   and touched nothing outside that file (it is not exported from `canopy_layout`'s `lib.mo`).
   **This is the FOURTH bare-name collision in this mote** (`Frame`, `Decl`/`CssDecl`,
   `Element`/`CssElement`, now `Item`), and the first one where the colliding name lived in a THIRD
   mote. The §4b rule stands and now covers other motes' PRIVATE types: grep the whole corpus, not
   just the public surface.
5. **`Item` is still reached through the `css::lib` hub, deliberately.** Naming it as
   `use css::value {Item}` makes the driver load `css`'s at-rule reader from another mote, where its
   `{ .. }` patterns fail (*"cannot resolve `{ .. }`: the matched value's type isn't known here"*).
   That is a pre-existing whole-program elaboration gap in `motes/css`, unrelated to this stage;
   after the rename the hub import is unambiguous anyway, so nothing needs `css::value`.

### A real cascade bug this stage's own test caught

The first cross-sheet implementation folded `Css.cascade` per sheet and let the later sheet replace
the property. That is **wrong**, and the differential file found it immediately:
`.oak-btn { color: red }` in sheet 1 and `button { color: blue }` in sheet 2 came out `blue`.
Specificity is ranked BEFORE source order, so `red` must win — CSS numbers source order across the
whole document, not per sheet, which is why `Stylesheet.order` exists. The fix is `motes/css`'s own
two-step: concatenate every sheet's matches, renumber the concatenation from zero ONCE, then
stable-sort by `Matched.lt` and fold "last wins per property". No counter is threaded through the
fold, which also sidesteps the affine double-read that a running counter caused
(`I64.length here` followed by `renumber_from next_order here` is two reads of one list).

### Final shape of the seam

`Stage.style : List Sheet -> Document -> StyledTree`; `layout`/`paint` take a `StyledTree`. That is
S0's pipeline as written — `layout` and `paint` were `Document -> …` in M0 only because there was
nothing styled to read. The one deliberate departure from S0's prose is `List Sheet` instead of
`List Stylesheet`: a stage is a pure function of its inputs and parsing is not pure work.
`stage.mo`'s `sheets_of` is the bridge from bytes (`List Stylesheet`) to `Sheet`, and it DROPS a
sheet that fails to parse — an embedder that cares calls `Css.parse` itself, which is why the
`Result` stays visible at the seam rather than inside a stage. `types.mo` gains `Stylesheet.text` for
exactly that caller.

Verified: `monad check motes/understory` 0 errors 0 warnings; `monad test motes/understory` **48/48**
(30 pre-existing + 18 in `src/tests/cascade_tests.mo`); `monad test motes/css` **196/196**;
`monad test motes/canopy_layout` **36/36**; `monad fmt --check` clean; `scripts/check-style-ratchet.sh`
ok; `monad check motes/canopy*` 0 errors, 258 pre-existing warnings.

The gate §11 asked for is `test_a_styled_node_differs_from_its_unstyled_siblings`: a `div`,
`button.oak-btn`, `div` tree under `.oak-btn { color: red }` gives the button a declaration set its
siblings do not have. `cascade_tests.mo` also pins specificity beating source order, importance,
one-declaration-per-property, one styled node per arena slot, cross-sheet ranking, determinism, and
the documented difference from `style_reference` (which styles the non-element root; the cascade
cannot, because a root has no tag for a selector to match).

## M1 — the real parse stage (`src/markup.mo`)

The parser itself is NOT here. `Html.parse` landed in `motes/xml_html` (`src/html/parse.mo`), which
is what the architecture plan's M1 row asked for ("if it lands in `xml_html` first, M1 consumes it
instead"): `Html.Node` is the shared type `oak` builds and `markdown` produces, so a second grammar
inside `understory` would have been a second answer to what a parsed document is. This mote's half
is the CONVERSION, and `mote.toml` gained a `workspace = true` dependency on `xml_html` for it.

Verified: `monad test motes/xml_html` **89/89** (33 pre-existing + 56 in
`src/tests/html_parse_tests.mo`), `monad test motes/understory` **197/197** (157 + 40 in
`src/tests/markup_tests.mo`).

### Numbering is depth-first pre-order, parent before child

A `NodeKey` is an arena slot, and layout/paint walk a `StyledTree` built from this document by
ARRAY INDEX (S4.3's "one array, index walks"), so a numbering where a parent followed its children
would make that walk a tree walk. Pre-order makes it one forward pass. It also decides the shape of
`Build`: an element's child list is unknown when its slot is reserved, so the slot is written twice
-- `Build.push` an empty placeholder to RESERVE the index, then `Build.replace` the finished slot
once the children are numbered. `convert_element`'s doc says so at the site.

### What the arena does not carry, and why that is a decision

- `node_void` -> a childless `Node.node_element`. HTML's void elements are an authoring convenience;
  there is nothing to represent.
- `node_comment`, `node_doctype`, `node_raw_html` -> no slot. A comment is neither rendered nor
  styleable, a doctype is metadata, and `node_raw_html` is a serializer's literal (markup this
  document did not parse) -- re-parsing it would mean re-entering the parser mid-conversion.
- `node_raw_text` -> the ELEMENT becomes a childless node and its BODY is dropped. The engine does
  not execute scripts or apply document-level CSS, so the body is dead weight; keeping the element
  means a later stage can still find a `style` or a `script` in the tree.
- `node_fragment` -> SPLICED (its children take its place), because a fragment is a container
  rather than a node. That is what makes `Html.parse`'s result convertible at all.

### The affine rule chose `Link` over `Option NodeKey`

A tree walk spends its parent link TWICE by construction: once on the node it creates and once on
the children it descends into. `Option NodeKey` is affine, so both uses in one def is an error --
and `Link` (an `I64` slot index, `-1` for none, with a hand-written `Copy`) makes both free.
`Link.parent` is the one place the `Option` is built, so it happens once per node rather than being
threaded.

### `Stage.parse` stayed total; the real parse is its own entry point

The approved plan had `Stage.real`'s parse becoming real, with `Stage.parse` answering
`Document.empty` on failure. That was split instead, at the seam:

- `Stage.parse : String -> Document` stays total, `Document.empty` and all. A frame is a pure
  function of a document, and a stage should not be able to fail silently inside the seam.
- `Markup.parse : String -> I64 -> Result Markup.ParseError Document` is the real one. It can fail,
  and a failure the caller can report is the honest shape.
- `Stage.real_parse` and `frame_source` (source -> `EngineFrame` in one call) are the conveniences.

`Stage.real`'s parse field is still `identity_parse`. Nothing in M3/M4/M5 reads the parse stage, so
wiring a fallible one into a total slot would have bought nothing and lost the totality.

## M5 — paint (`src/paint.mo`) + the `Placed` seam

Verified: `monad test motes/understory` **237/237** (197 + 40 in `src/tests/paint_tests.mo`).

### S4.2 is structural, not promised

`paint_placed` takes a `StyledTree` and a `Placed`. No `Document`, no length, no viewport. So paint
CANNOT invent geometry, and `test_every_fill_uses_a_box_rect` can observe the consequence instead
of relying on review: every fill's rect is one layout produced. That is why the `Document` parameter
an earlier draft carried was deleted -- everything paint asks (a box's key, that key's cascaded
declarations) is in the `StyledTree`.

### `Placed` threads the EXISTING arrange fold, and `layout_block` became a projection

`layout_placed : StyledTree -> Viewport -> Placed`, and `layout_block` is now
`(layout_placed t vp).boxes`. M3's 42 geometry tests therefore pin the same solver M5's 40 paint
tests do; rewriting them for the new return type would have thrown that away. Run positions come
from the fold because only it knows where a line broke: `x` is the accumulated inline advance, `y` a
baseline from the line box.

### The fold APPENDS rather than reverse-accumulating, and that is correctness

`arrange_flow` and `arrange_roots` build both halves in forward order (`append_rev_placed` appends).
A reverse accumulator per level was the first implementation and it produced an EMPTY display list:
with two lists built at different nesting depths (a child flow's runs, then its parent's box), a
reverse at each level pairs every box with the wrong run and the whole thing collapses. Appending
keeps document order structurally, so no final reversal can get it wrong.

### What the ordering rule actually is

- A box's own background and borders paint BEFORE its children, so a child covers its parent.
- Inline content (all the runs) paints after every box's decoration. A background emitted after its
  text would erase it.
- P8 (one pop per push) is a consequence of the walk, not a property to verify: a pre-order list
  does not say where a subtree ends, so `paint_walk` carries the OPEN CLIPS as a list of depths.
  Moving to a box at depth `d` closes every clip pushed at depth >= `d`; the end closes the rest.
  Runs are emitted before those final pops, so a clipping box's text is inside its own clip.

### Three pre-existing bugs M5 exposed

1. **`style_slot_style` computed `info.text` and never wrote it into the `StyledNode`.** Every text
   run reached layout as `text := none`, so the styled tree held no text at all. Nothing before M5
   read the field. Fixed at the construction site, with the reasoning there: it is a fact about the
   node, not a declaration the cascade resolved.
2. **`ComputedStyle.of_decls_inheriting` seeded from `initial`**, whose `font_size` is the 16 px
   default, so a block with no `font-size` resolved to 16 instead of to what it inherited:
   `div { font-size: 32px }` styled the div at 32 and its text at 16. `with_font_size` seeds the
   resolved value before the fold.
3. **`color` inherits and a text node owns no declarations**, so a run's colour has to be read from
   the ancestor chain (`inherited_color_at`), the way font size already was.

### The demo lives in `examples/`, and asserts its own pixels

`examples/understory_page.mo` + `scripts/check-understory-demo.sh`. It is the whole pipeline over a
real document, and `check_pixels` reads the rasterised canvas back and fails if the stylesheet's
claims are not where it says: cream page (`html { background }`), a blue heading band, a cream lead
band, a green note band. So `monad run` IS the test, and the gate is a smoke gate rather than a
golden one -- a committed PPM would pin Canopy's antialiasing, which is not this engine's contract.

Two notes for anyone extending it. A page background belongs on `html`, not `body`: `body`'s box is
nested inside `html`'s and starts where `head` ends, so sampling the top-left corner reads the
rasteriser's clear colour. And class selectors match the `class` ATTRIBUTE (`CssElement.has_class`),
so `cls="lead"` -- which the parser happily accepts as an ordinary attribute -- does not match
`p.lead`.

### Three whole-program name collisions, all fixed at the declaration

The demo is the first program to load `canopy` + `css` + `understory` + `canopy_text` together, and
three bare `pub` type names collided: `Component` (`css::value` vs `canopy_text::glyf`), `Attr`
(`understory::types` vs `canopy::a11y`), `Bytes` (`parsec::input` vs `canopy_text::bytes`). Renamed
to `GlyphComponent`, `A11yAttr`, `InputBytes` at their declarations -- which is what gap 9 asks for,
since a qualifier that only reports at the first consumer costs a whole-corpus bisect per instance.
`monad test motes/canopy_text` (103/103) and `monad test motes/canopy` were re-run after the renames.
