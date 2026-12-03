import Lean
open Lean

/-!
  The differential generator for substitution: random small terms, Lean's own
  `Expr.instantiateRev` applied to each, and both printed in the s-expression
  schema `motes/lean` reads.

  ## Why this file exists

  Substitution is the operation every other judgement rests on, and a
  self-consistent substitution bug is INVISIBLE: the kernel agrees with itself
  and disagrees with Lean about which variable a term names, which surfaces much
  later as a type mismatch inside some unrelated declaration. That is exactly
  what happened -- `Init`'s `Membership.mem` and `Nat.below` were both rejected
  by de Bruijn bugs in `Expr.instantiate_at`, `Expr.instantiate_rev` and
  `Expr.get_app_args`.

  So the answers come from Lean, not from us. Run

      lean --run GenDiff.lean > cases.sexpr

  and feed the result to `replay_diff` (see the plan): every line is
  `(case term value expected)` or `(rev term v1 v2 expected)`, and the kernel
  must reproduce `expected` exactly. The corpus is a fixed LCG seed, so a
  disagreement is reproducible.

  The four bugs this found are pinned case-by-case in
  `src/kernel/subst_tests.mo`; this generator is how a NEW one would be found,
  which is why it is checked in rather than thrown away.
-/

namespace Diff

partial def dumpLevel : Level → String
  | .zero => "0"
  | .succ l => s!"(succ {dumpLevel l})"
  | .max a b => s!"(max {dumpLevel a} {dumpLevel b})"
  | .imax a b => s!"(imax {dumpLevel a} {dumpLevel b})"
  | .param n => n.toString
  | .mvar _ => "0"

partial def dump (e : Expr) : String :=
  match e with
  | .bvar i => s!"(var {i})"
  | .sort l => s!"(sort {dumpLevel l})"
  | .const n ls => s!"(const {n} ({String.intercalate " " (ls.map dumpLevel)}))"
  | .app f a => s!"(app {dump f} {dump a})"
  | .lam n t b _ => s!"(lam ({n} default) {dump t} {dump b})"
  | .forallE n t b i =>
    let bi := match i with
      | .default => "default" | .implicit => "implicit"
      | .strictImplicit => "strictImplicit" | .instImplicit => "instImplicit"
    s!"(forall ({n} {bi}) {dump t} {dump b})"
  | .letE n t v b _ => s!"(let {n} {dump t} {dump v} {dump b})"
  | .lit (.natVal n) => s!"(lit nat \"{n}\")"
  | .lit (.strVal s) => s!"(lit str \"{s}\")"
  | .proj n i s => s!"(proj {n} {i} {dump s})"
  | .mdata _ e => dump e
  | _ => "(sort 0)"

/-- A small deterministic LCG, so the corpus is reproducible. -/
structure Gen where
  state : UInt64
deriving Inhabited

def Gen.next (g : Gen) : UInt64 × Gen :=
  let s := g.state * 6364136223846793005 + 1442695040888963407
  (s >>> 33, { state := s })

def Gen.below (g : Gen) (n : Nat) : Nat × Gen :=
  let (r, g') := g.next
  ((r.toNat) % n, g')

/-- A random term over `depth` binders, at most `size` nodes. -/
partial def genTerm (g : Gen) (depth : Nat) (size : Nat) : Expr × Gen :=
  let (k, g1) := g.below (if size == 0 then 2 else 6)
  match k with
  | 0 =>
    if depth == 0 then (.sort .zero, g1)
    else
      let (i, g2) := g1.below depth
      (.bvar i, g2)
  | 1 => (.sort (.succ (.param `u)), g1)
  | 2 => (.const `Nat [], g1)
  | 3 =>
    let (f, g2) := genTerm g1 depth (size / 2)
    let (a, g3) := genTerm g2 depth (size / 2)
    (.app f a, g3)
  | 4 =>
    let (t, g2) := genTerm g1 depth (size / 2)
    let (b, g3) := genTerm g2 (depth + 1) (size / 2)
    (.forallE `x t b .default, g3)
  | _ =>
    let (t, g2) := genTerm g1 depth (size / 2)
    let (b, g3) := genTerm g2 (depth + 1) (size / 2)
    (.lam `y t b .default, g3)

/-- A random value to substitute: closed under `depth` binders. -/
partial def genValue (g : Gen) (depth : Nat) : Expr × Gen :=
  let (k, g1) := g.below 4
  match k with
  | 0 =>
    if depth == 0 then (.const `A [], g1)
    else
      let (i, g2) := g1.below depth
      (.bvar i, g2)
  | 1 => (.const `B [], g1)
  | 2 =>
    let (v, g2) := genValue g1 depth
    (.app (.const `f []) v, g2)
  | _ =>
    let (b, g2) := genTerm g1 (depth + 1) 2
    (.lam `z (.const `C []) b .default, g2)

/-- A random small level over the parameters `u`, `v`, plus numerals. -/
partial def genLevel (g : Gen) (size : Nat) : Level × Gen :=
  let (k, g1) := g.below (if size == 0 then 3 else 6)
  match k with
  | 0 => (.zero, g1)
  | 1 =>
    let (p, g2) := g1.below 2
    (.param (if p == 0 then `u else `v), g2)
  | 2 =>
    let (n, g2) := g1.below 3
    (.ofNat (n + 1), g2)
  | 3 =>
    let (l, g2) := genLevel g1 (size / 2)
    (.succ l, g2)
  | 4 =>
    let (a, g2) := genLevel g1 (size / 2)
    let (b, g3) := genLevel g2 (size / 2)
    (.max a b, g3)
  | _ =>
    let (a, g2) := genLevel g1 (size / 2)
    let (b, g3) := genLevel g2 (size / 2)
    (.imax a b, g3)

/-- Level cases: two random levels and whether LEAN says they are equivalent.

    This is the oracle for `Level.is_equiv`, which is what decides whether two
    references to the same constant agree -- so a wrong answer here turns
    definitionally equal terms into a type mismatch, with no term-level symptom
    to look at. The Lean arena's `Nat.brecOn` rejection was of that shape.

    `Level.isEquiv` is Lean's own normalizer, so a disagreement is our bug, not
    one to argue about. -/
def dumpLevelCase (a b : Level) : String :=
  s!"(level {(dumpLevel a)} {(dumpLevel b)} {(if a.isEquiv b then "yes" else "no")} {(if a.isEquiv b then dumpLevel (a.normalize) else "n/a")})"

/-- 2000 cases from a fixed seed. Depth and size are small on purpose: a failure
    then names the rule that broke rather than a 300-node term. -/
def main : IO Unit := do
  let mut g : Gen := { state := 987654321 }
  let mut n := 0
  for _ in [0:2000] do
    -- The term to substitute into lives at some ambient depth; the value must
    -- be well scoped there too.
    let (amb, g1) := g.below 3
    let (term, g2) := genTerm g1 (max 1 amb) 5
    let (val, g3) := genValue g2 (max 1 amb)
    g := g3
    IO.println s!"(case {(dump term)} {(dump val)} {dump (term.instantiateRev #[val])})"
    -- instantiateRev with two values: index 0 is the LAST of the two.
    let (v1, g4) := genValue g (max 1 amb)
    let (v2, g5) := genValue g4 (max 1 amb)
    g := g5
    IO.println s!"(rev {(dump term)} {(dump v1)} {(dump v2)} {dump (term.instantiateRev #[v1, v2])})"
    -- Two random levels and Lean's verdict on their equivalence.
    let (la, g6) := genLevel g 3
    let (lb, g7) := genLevel g6 3
    g := g7
    IO.println (dumpLevelCase la lb)
    n := n + 1
  IO.eprintln s!"generated {n} cases"

end Diff

def main : IO Unit := Diff.main
