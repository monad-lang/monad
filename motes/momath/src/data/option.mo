// `Option` lemmas that are MACHINE-CHECKED.
//
// Same rule as `data/list.mo`: a lemma lands here only if its proof is checked,
// which (see `plans/implementations/elim-captured-motive-skips-arms.md`) means
// either no eliminator at all, or an eliminator whose motive captures nothing.
//
// `Option` is where the checked shapes are PLENTIFUL, because a single-constructor
// law can be discharged by a `match` on the value with no family at all -- the
// dependent-match path checks each arm against the refined scrutinee, and the
// `#[allow_non_affine]` on the FAMILY is not needed because there is no family.
// A `match` whose arms mention no other binders is the safest proof shape in the
// language today, and this file prefers it.
//
// Every def below was MUTATION-verified: swap an arm for `refl Option.none` and
// the check must fail.
use init::equiv {Path}
use proofs::paths {refl, sym, trans, ap}

// ─── Predicates ─────────────────────────────────────────────────────────

/// `is_some`, as a `Bool` (the prelude has `Option.is_none` only).
pub def is_some {A : Type} (o : Option A) : Bool :=
    match o {
        Option.some _ => Bool.true,
        Option.none => Bool.false,
    }

/// `is_some (some a) = true`, definitionally -- no induction, so nothing can be
/// skipped.
pub def is_some_some {A : Type} (a : A) :
    Path Bool (is_some (Option.some a)) Bool.true :=
    refl Bool.true

/// `is_some none = false`, definitionally.
pub def is_some_none {A : Type} : Path Bool (is_some (Option.none)) Bool.false :=
    refl Bool.false

/// `is_some` and the prelude's `is_none` are complementary.
///
/// A `match` on `o` with NO family: each arm is checked against the refined
/// scrutinee, so `refl` at the arm's own value is the whole proof.
pub def is_some_not_none {A : Type} (o : Option A) :
    Path Bool (is_some o) (Bool.not (Option.is_none o)) :=
    match o {
        Option.some a => refl Bool.true,
        Option.none => refl Bool.false,
    }

// ─── `map` and `bind`, elementwise ──────────────────────────────────────

/// `map id o = o`.
///
/// Both arms are `refl` at the constructor, checked against the arm's own
/// refined type. No family, so no capture, so nothing is skipped.
pub def map_id {A : Type} (o : Option A) :
    Path (Option A) (Option.map (fn (a : A) => a) o) o :=
    match o {
        Option.some a => refl (Option.some a),
        Option.none => refl Option.none,
    }

/// `map (constant b) (some a) = some b`, definitionally.
pub def map_const_some {A B : Type} (b : B) (a : A) :
    Path (Option B) (Option.map (fn (_ : A) => b) (Option.some a)) (Option.some b) :=
    refl (Option.some b)

/// `map f none = none`, definitionally.
pub def map_none {A B : Type} (f : A -> B) :
    Path (Option B) (Option.map f Option.none) Option.none :=
    refl Option.none

/// `bind (some a) f = f a`, definitionally -- the monad's left identity at a
/// CONCRETE argument, which is the half `proofs/src/lawful.mo` needs.
pub def bind_some {A B : Type} (a : A) (f : A -> Option B) :
    Path (Option B) (Option.bind (Option.some a) f) (f a) :=
    refl (f a)

/// `bind none f = none`, definitionally.
pub def bind_none {A B : Type} (f : A -> Option B) :
    Path (Option B) (Option.bind Option.none f) Option.none :=
    refl Option.none

// ─── `map` composition ──────────────────────────────────────────────────
//
// The `List` version of this lemma is BLOCKED (`data/list.mo`'s removed list):
// its induction family must mention `f` and `g`. Here it is ONE `match` on the
// `Option` with no family at all, so both arms are checked against the arm's own
// refined type -- which is why the same theorem is writable for `Option` and not
// for `List`. MEASURED: `refl (Option.some a)` in the `some` arm fails.
pub def map_map {A B C : Type} (g : B -> C) (f : A -> B) (o : Option A) :
    Path (Option C) (Option.map g (Option.map f o)) (Option.map (fn (a : A) => g (f a)) o) :=
    match o {
        Option.some a => refl (Option.some (g (f a))),
        Option.none => refl Option.none,
    }

// ─── Removed, with the reason ────────────────────────────────────────────
//
//   map_map   : map g (map f o) = map (f . g) o
//               `Option`'s version of the `List` lemma; it is ONE `match` with
//               no family, so unlike the `List` case it should be checked -- it
//               is left for the next pass rather than written unverified here.
//   bind_assoc: the monad associativity law; `proofs/src/lawful.mo` already
//               proves it for `Option` through its own eliminator, and that
//               file's instance is the record of it.

// ─── Presence pin ──────────────────────────────────────────────────────

#[test]
def test_data_option_elaborate : Bool := true
