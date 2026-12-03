/-
  The Lean-side exporter: walk a module's environment and print every
  declaration as one s-expression per line, for `monad-lean` to re-check.

  ## Why an exporter at all

  The Monad kernel could read `.olean` directly, but that means reproducing
  Lean's compacted binary region and its private serialization, and an error in
  THAT decoder looks like a kernel disagreement rather than a decoder bug. So
  the split is:

    * this program, run by the real Lean toolchain, owns `.olean` reading. It
      uses Lean's own `Environment` API, so the decoder is Lean's;
    * `motes/lean` owns verification, from TEXT.

  Everything below produces the schema `codec/decl.mo` documents. If the two
  disagree, the round-trip tests in `codec/decl_tests.mo` catch it in Monad
  before any Lean declaration is involved.

  ## Usage

      lean --run lean/Export.lean Init > init.sexpr
      monad-lean check init.sexpr

  ## What is deliberately NOT exported

    * Theorems' bodies: a theorem's value is a proof, and the kernel treats it
      as opaque (`ConstantInfo.value_of` refuses to unfold it). Exporting it
      would be megabytes of proof term for no verification value.
    * Metadata (`mdata`): the kernel's reader drops it.
    * `fvar`/`mvar`: after elaboration there are none. A term containing one is
      rejected rather than exported, because it would make the kernel invent an
      index for it.
    * The four quotient primitives: they are the kernel's own builtins
      (`Environment.init_quot`), so exporting them would be a duplicate.

  Written against Lean 4.21's API (`Lean.Environment`, `Lean.Declaration`,
  `Lean.Expr`, `Lean.Level`).
-/

import Lean

open Lean

namespace MonadLeanExport

/-! ## Atoms -/

/-- Quote a string for the codec: `"` and `\` escaped, and every control
    character written as an escape.

    Control characters are not decoration. A `lit str` can hold a newline (Lean's
    own `Init` has one), and the format is ONE DECLARATION PER LINE -- so an
    unescaped newline splits a declaration in two and the replay reads half a
    term. The reader's escapes (`codec/sexpr.mo`) understand `\n`, `\t`, `\r`
    and `\\`, so writing them keeps the line intact and the value exact. -/
def quoteAtom (s : String) : String :=
  let cs := s.toList
  let body := String.mk (cs.flatMap fun c =>
    if c == '"' then ['\\', '"']
    else if c == '\\' then ['\\', '\\']
    else if c == '\n' then ['\\', 'n']
    else if c == '\t' then ['\\', 't']
    else if c == '\r' then ['\\', 'r']
    else [c])
  "\"" ++ body ++ "\""

/-- Whether a bare atom would be misread: empty, or containing a byte the
    grammar stops at (whitespace, `(`, `)`, `,`, `"`, `;`). -/
def atomNeedsQuotes (s : String) : Bool :=
  s.isEmpty || s.toList.any fun c =>
    c == ' ' || c == '\t' || c == '\n' || c == '\r' ||
    c == '(' || c == ')' || c == ',' || c == '"' || c == ';'

/-- Escape one `Name` component: `\` and `.` get a backslash, and a LEADING `#`
    is escaped so the component cannot be read back as a numeric one. -/
def escComponent (s : String) : String :=
  let escape (cs : List Char) : String :=
    String.mk (cs.flatMap fun c =>
      if c == '\\' then ['\\', '\\']
      else if c == '.' then ['\\', '.']
      else [c])
  match s.toList with
  | '#' :: rest => "\\#" ++ escape rest
  | cs => escape cs

/-- The unquoted spelling of a name. -/
partial def nameRaw : Name → String
  | .anonymous => ""
  | .num p d => match p with
    | .anonymous => "#" ++ toString d
    | _ => nameRaw p ++ ".#" ++ toString d
  | .str p s =>
    let esc := escComponent s
    match p with
    | .anonymous => esc
    | _ => nameRaw p ++ "." ++ esc

/-- Render a `Name` in the codec's spelling: components joined by `.`, with `\`
    escaping `\` and `.`, `#` introducing a numeric component, and the WHOLE
    atom quoted when a component contains a character the bare-atom grammar
    stops at.

    Quoting is not optional. Lean's generated names contain spaces and
    parentheses (`Lean.Parser.Command.declId_(_):=._closed_9`), and a bare atom
    stops at the first of those, so an unquoted spelling silently truncates the
    name. This MUST agree with `Name.encode` in
    `motes/lean/src/kernel/name.mo` plus the s-expression reader's quoting rule;
    the codec's round-trip tests pin the agreement. -/
partial def nameAtom (n : Name) : String :=
  let raw := nameRaw n
  if atomNeedsQuotes raw then quoteAtom raw else raw

/-! ## Levels and binders -/

/-- Render a universe level. -/
partial def levelText : Level → String
  | .zero => "0"
  | .succ l => "(succ " ++ levelText l ++ ")"
  | .max a b => "(max " ++ levelText a ++ " " ++ levelText b ++ ")"
  | .imax a b => "(imax " ++ levelText a ++ " " ++ levelText b ++ ")"
  | .param n => nameAtom n
  | .mvar _ => "0"  -- unreachable after elaboration; see the header

/-- `default`, `implicit`, `strictImplicit`, `instImplicit` -- exactly the atoms
    `BinderInfo.of_string` accepts. -/
def binderInfoText : BinderInfo → String
  | .default => "default"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instImplicit"

/-- Render a literal. Numerals are QUOTED because Lean's `Nat` is arbitrary
    precision and a truncated literal is a wrong term, not a slow one. -/
def literalText : Literal → String
  | .natVal n => "(lit nat " ++ quoteAtom (toString n) ++ ")"
  | .strVal s => "(lit str " ++ quoteAtom s ++ ")"

/-! ## Terms -/

/-- Render a term in the codec's schema. `Expr`'s constructors are Lean's:
    `forallE` is what the codec calls `forall`. -/
partial def exprText : Expr → String
  | .bvar i => "(var " ++ toString i ++ ")"
  | .sort l => "(sort " ++ levelText l ++ ")"
  | .const n ls =>
    "(const " ++ nameAtom n ++ " (" ++
      String.intercalate " " (ls.map levelText) ++ "))"
  | .app f a => "(app " ++ exprText f ++ " " ++ exprText a ++ ")"
  | .lam n t b _ =>
    "(lam (" ++ nameAtom n ++ " default) " ++ exprText t ++ " " ++ exprText b ++ ")"
  | .forallE n t b i =>
    "(forall (" ++ nameAtom n ++ " " ++ binderInfoText i ++ ") " ++
      exprText t ++ " " ++ exprText b ++ ")"
  | .letE n t v b _ =>
    "(let " ++ nameAtom n ++ " " ++ exprText t ++ " " ++ exprText v ++ " " ++
      exprText b ++ ")"
  | .lit l => literalText l
  | .proj n i s => "(proj " ++ nameAtom n ++ " " ++ toString i ++ " " ++ exprText s ++ ")"
  | .mdata _ e => exprText e  -- metadata is dropped, per the header
  | .mvar _ => panic! "mvar reached the exporter (the kernel rejects these)"
  | .fvar _ => panic! "fvar reached the exporter (the kernel rejects these)"

/-! ## Declarations -/

/-- `(opaque|abbrev|(regular n))` from Lean's `ReducibilityHints`. -/
def hintsText : ReducibilityHints → String
  | .opaque => "opaque"
  | .abbrev => "abbrev"
  | .regular n => "(regular " ++ toString n ++ ")"

/-- The level-parameter list of a declaration, as a codec list. -/
def levelsList (ls : List Name) : String :=
  "(" ++ String.intercalate " " (ls.map nameAtom) ++ ")"

/-- Render one recursor rule. -/
def ruleText (ctorName : Name) (nfields : Nat) (rhs : Expr) : String :=
  "(rule " ++ nameAtom ctorName ++ " " ++ toString nfields ++ " " ++
    exprText rhs ++ ")"

/-- Render one declaration in the codec's schema.

    The field ORDER is the contract with `codec/decl.mo`, so a change here is a
    change there. -/
def declText : ConstantInfo → String
  | .axiomInfo v =>
    "(axiom " ++ nameAtom v.name ++ " " ++ levelsList v.levelParams ++ " " ++
      exprText v.type ++ ")"
  | .defnInfo v =>
    "(def " ++ nameAtom v.name ++ " " ++ levelsList v.levelParams ++ " " ++
      exprText v.type ++ " " ++ exprText v.value ++ " " ++ hintsText v.hints ++ ")"
  | .thmInfo v =>
    -- The proof is NOT exported: the kernel treats a theorem as opaque, so its
    -- value would be megabytes of proof term with no verification value. The
    -- placeholder `(sort 0)` is `Prop`, which is what a proof of a proposition
    -- IS, and the kernel's `check_body` never sees it because
    -- `ConstantInfo.value_of` refuses to unfold a theorem.
    "(thm " ++ nameAtom v.name ++ " " ++ levelsList v.levelParams ++ " " ++
      exprText v.type ++ " (sort 0))"
  | .opaqueInfo v =>
    "(opaque " ++ nameAtom v.name ++ " " ++ levelsList v.levelParams ++ " " ++
      exprText v.type ++ " " ++ exprText v.value ++ ")"
  | .quotInfo v =>
    let k := match v.kind with
      | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind"
    "(quot " ++ nameAtom v.name ++ " " ++ levelsList v.levelParams ++ " " ++
      exprText v.type ++ " " ++ k ++ ")"
  | .inductInfo v =>
    "(induct " ++ nameAtom v.name ++ " " ++ levelsList v.levelParams ++ " " ++
      toString v.numParams ++ " " ++
      toString v.numIndices ++ " " ++ toString v.isRec ++ " " ++
      toString v.isReflexive ++ " (" ++
      String.intercalate " " (v.all.map nameAtom) ++ ") (" ++
      String.intercalate " " (v.ctors.map nameAtom) ++ ") " ++
      exprText v.type ++ ")"
  | .ctorInfo v =>
    "(ctor " ++ nameAtom v.name ++ " " ++ levelsList v.levelParams ++ " " ++
      nameAtom v.induct ++ " " ++
      toString v.cidx ++ " " ++ toString v.numParams ++ " " ++
      toString v.numFields ++ " " ++ exprText v.type ++ ")"
  | .recInfo v =>
    -- `numParams` IS a field of `RecursorVal` in 4.21, and it must be exported:
    -- it is the recursor's first `numParams` binders, so iota needs it to find
    -- the major premise in the application spine. Emitting 0 (which this used
    -- to) made iota read the first PARAMETER as the major premise, so no
    -- recursor ever reduced.
    "(rec " ++ nameAtom v.name ++ " " ++ levelsList v.levelParams ++ " " ++
      toString v.numParams ++ " " ++
      toString v.numIndices ++ " " ++
      toString v.numMotives ++ " " ++ toString v.numMinors ++ " " ++
      toString v.k ++ " (" ++
      String.intercalate " " (v.all.map nameAtom) ++ ") (" ++
      String.intercalate " " (v.rules.map fun r =>
        ruleText r.ctor r.nfields r.rhs) ++ ") " ++
      exprText v.type ++ ")"

end MonadLeanExport

/-! ## Dependency ordering

`Environment.constants.map₁` is an `SMap` keyed by `Name`, so iterating it yields
NAME order, not dependency order. For a streaming replay that matters: a
declaration's dependencies must already be in the kernel's environment, or the
replay rejects on "unknown constant" for a perfectly good declaration -- which
is what `unknown constant List` at declaration 0 was.

So the emitter walks each declaration's referenced constants and emits it only
after them (`topoEmit`). Cycles are impossible: an inductive's constructors and
recursor refer to the inductive, not the other way round, and Lean's kernel would
not have accepted a cyclic pair. `visited` is what keeps the walk linear instead
of exponential. -/

open MonadLeanExport in
/-- Every constant a declaration's type/value/body mentions. -/
partial def refsOf : Expr → List Name
  | .app f a => refsOf f ++ refsOf a
  | .lam _ t b _ => refsOf t ++ refsOf b
  | .forallE _ t b _ => refsOf t ++ refsOf b
  | .letE _ t v b _ => refsOf t ++ refsOf v ++ refsOf b
  | .proj n _ e => n :: refsOf e
  | .mdata _ e => refsOf e
  | .const n _ => [n]
  | _ => []

open MonadLeanExport in
/-- Every constant a declaration refers to, across all its fields. -/
def declRefs : ConstantInfo → List Name
  | .axiomInfo v => refsOf v.type
  | .defnInfo v => refsOf v.type ++ refsOf v.value
  | .thmInfo v => refsOf v.type
  | .opaqueInfo v => refsOf v.type ++ refsOf v.value
  | .quotInfo v => refsOf v.type
  -- An inductive's constructors and recursor are separate declarations that
  -- refer BACK to it, so they are NOT dependencies of it.
  | .inductInfo v => refsOf v.type
  -- The inductive COMES FIRST: a constructor needs its inductive declared
  -- before it, and `refsOf v.type` alone would not see that (the type mentions
  -- the inductive only THROUGH the recursive reference inside its own fields).
  | .ctorInfo v => v.induct :: refsOf v.type
  | .recInfo v =>
    v.all ++ refsOf v.type ++
      (v.rules.flatMap fun r => r.ctor :: refsOf r.rhs)

open MonadLeanExport in
mutual
/-- Emit `n` and everything it depends on, in dependency order. `visited` is
    threaded so a shared dependency is emitted once. -/
partial def topoEmit (env : Environment) (n : Name)
    (visited : Std.HashSet Name) : IO (Std.HashSet Name) := do
  if visited.contains n then return visited
  match env.constants.find? n with
  | none => return visited.insert n  -- not in this env; a builtin or a param
  | some ci =>
    let mut seen := visited.insert n
    for r in declRefs ci do
      seen ← topoEmit env r seen
    match ci with
    | .quotInfo _ => pure ()  -- the kernel's builtins; see declText
    | _ =>
      IO.println (declText ci)
      -- A declaration's constructors (only an inductive has any) are emitted
      -- IMMEDIATELY after it, the way Lean's `addInductDecl` adds them as one
      -- unit. They have to be: a constructor's type mentions the inductive, so
      -- it cannot go first, and a projection (`Proj s i e`) needs the
      -- CONSTRUCTOR's field types -- the inductive alone is not enough.
      -- Leaving them to the name-order walk declared `Membership.mem` before
      -- `Membership.mk`, and the replay rejected it with
      -- "unknown constant Membership.mk".
      seen ← emitCtors env ci seen
    return seen

/-- Emit a declaration's constructors, each through the ordinary dependency
    walk so their own references are ordered too. -/
partial def emitCtors (env : Environment) (ci : ConstantInfo)
    (seen : Std.HashSet Name) : IO (Std.HashSet Name) := do
  match ci with
  | .inductInfo v =>
    let mut acc := seen
    for c in v.ctors do
      acc ← topoEmit env c acc
    return acc
  | _ => return seen
end

open MonadLeanExport in
/-- Export every declaration in the given modules' environments, in DEPENDENCY
    order.

    A single `importModules` over all requested modules gives one environment
    holding all of them; the walk then covers it. -/
def main (args : List String) : IO Unit := do
  let mods := if args.isEmpty then ["Init"] else args
  let imports : Array Import :=
    (mods.map fun m => { module := Name.str .anonymous m }).toArray
  let env ← Lean.importModules imports {}
  let mut seen : Std.HashSet Name := {}
  for (n, _) in env.constants.map₁.toList do
    seen ← topoEmit env n seen
  IO.eprintln s!"exported {seen.size} constants from {mods}"
