// Quantifiers, and the line between the constructive fragment and classical
// logic.
//
// ─── `Forall` and `Exists` are already in the prelude ─────────────────────
//
// `Exists A P` is `Sigma A P` instantiated at `Prop`
// (`init/src/prelude.mo`), and universal quantification is a dependent
// function type `(x : A) -> P x` -- there is no separate `Forall` type to
// declare. This module therefore supplies the ELIMINATION and INTRODUCTION
// lemmas those shapes need, plus the classical axioms as separate, opt-in
// values, which is what makes "no axioms by default" checkable rather than
// aspirational.
//
// ─── Why the lemmas are here and not in `props.mo` ────────────────────────
//
// A quantifier lemma reasons about a PREDICATE, so it mentions `A -> Prop` and
// is a `Pi`/`Sigma` shape rather than a connective. Keeping the split means a
// consumer that only wants propositional logic does not pull quantifier
// machinery in.
use init::equiv {Path}
use proofs::paths {refl, sym, trans, ap}
use lib::logic::props {And, Or, Not, absurd_prop, and_left, and_right, not_not_intro}

// ─── Universal quantification ───────────────────────────────────────────
//
// `(x : A) -> P x` IS the universal quantifier; these are the two rules, named
// so a proof can cite them.

/// Universal instantiation: a proof for all `x` gives one at `a`.
pub def forall_elim {A : Type} {P : A -> Prop} (h : (x : A) -> P x) (a : A) : P a :=
    h a

/// Universal introduction, for a predicate that holds at every point.
pub def forall_intro {A : Type} {P : A -> Prop} (h : (x : A) -> P x) : (x : A) -> P x :=
    h

// ─── `forall_mp`, and why it is NOT a library def ──────────────────────────
//
// The natural lemma "a universally quantified implication composes with a
// witness" has body `himp a (h a)`, which reads its witness binder TWICE, so it
// is rejected by the affine rule for every carrier without `Copy A` (measured:
// "`a` : A is used 2 times but is affine"). Constraining it `[Copy A]` would make
// the lemma useless at exactly the abstract carriers algebra needs, and the call
// site already has `a` in hand -- so the honest form is to write `himp a (h a)`
// where the witness is available. A lemma that only holds for `Copy` carriers
// would be a smaller fact wearing a general name.

// ─── Existential quantification ─────────────────────────────────────────
//
// `Exists A P` is `Sigma A P` at `Prop`, so its constructor is
// `Sigma.dpair` and its projections are `Sigma.fst`/`Sigma.snd`. `Exists.witness`
// and `Exists.witness_proof` name those two readings.

/// Wrap a witness together with its proof.
pub def exists_intro {A : Type} {P : A -> Prop} (w : A) (h : P w) : Exists A P :=
    Sigma.dpair w h

/// The witness of an existential.
pub def exists_witness {A : Type} {P : A -> Prop} (e : Exists A P) : A :=
    Sigma.fst e

/// The proof that the witness satisfies the predicate.
///
/// `Sigma.snd`'s declared type is `P (Sigma.fst e)`, which is what makes this
/// a one-liner; the dependent projection is the prelude's, not this mote's.
pub def exists_proof {A : Type} {P : A -> Prop} (e : Exists A P) : P (Sigma.fst e) :=
    Sigma.snd e

/// Existential elimination: a proof that `C` follows from any witness gives `C`.
///
/// The motive is a CONSTANT family, so this is the non-dependent eliminator and
/// does not need the dependent-match machinery.
pub def exists_elim {A : Type} {P : A -> Prop} {C : Prop}
    (e : Exists A P) (k : (w : A) -> P w -> C) : C :=
    match e { Sigma.dpair w h => k w h }

// ─── Interaction with the connectives ───────────────────────────────────

/// `Exists` distributes over `Or` on the predicate: this direction is
/// constructive.
pub def exists_or {A : Type} {P : A -> Prop} {Q : A -> Prop}
    (e : Exists A (fn (x : A) => Or (P x) (Q x))) :
    Or (Exists A P) (Exists A Q) :=
    match e {
        Sigma.dpair w h =>
            match h {
                Or.inl p => Or.inl (Sigma.dpair w p),
                Or.inr q => Or.inr (Sigma.dpair w q),
            },
    }

/// `(Exists x, P x) -> C` is `forall x, P x -> C`. The same proof, renamed so a
/// caller can pick whichever reads better at the call site.
///
/// The witness and its proof are EXPLICIT: `exists_elim`'s continuation needs
/// both, and a bare `p : P w` cannot be retyped as `P x` for the continuation's
/// own binder (measured: `expected (P w), found (P x)`). Taking them as
/// parameters is what makes the dependent pair land in the right place.
pub def exists_to_forall {A : Type} {P : A -> Prop} {C : Prop}
    (h : Exists A P -> C) (w : A) (p : P w) : C :=
    h (Sigma.dpair w p)

// ─── `forall_to_exists`, and why it is NOT a library def ──────────────────
//
// The converse of `exists_elim` has body `exists_elim e h`, which types the arm
// binder as `P w` while `h`'s own continuation binder is `P x` -- two distinct
// variables the checker does not unify (measured: `expected (P w), found (P x)`).
// This is the same positional-variable limitation `proofs/src/linear.mo` records
// for `distrib_inv`'s factored arms. A caller destructures the existential with
// its own `match` instead, where the binder and the continuation are written
// together.

// ─── The classical axioms, opt-in ────────────────────────────────────────
//
// These are the ONLY values in MoMath that are not proved from the type theory.
// They are ordinary `def`s taking an argument, so a theorem that uses one names
// it in its own signature -- a reader can grep for `lem` or `choice` and see
// exactly which results are classical. That is the AnTT model the plan asked
// for ("Classical logic (LEM, choice) is opt-in per-module, tracked and
// reported") made mechanical.
//
// They are NOT declared as `#[native]` or as postulates: a postulate would need
// a body-less `def`, which the termination checker and the codegen both treat as
// a native call. A def that takes the axiom as a PARAMETER is honest and needs
// neither.

/// The law of the excluded middle, as a hypothesis a theorem can take.
///
/// `Lem A` is uninhabited constructively; a caller that supplies one has opted
/// into classical reasoning, and the proof that follows is classical.
pub def Lem (A : Prop) : Prop := Or A (Not A)

/// Double-negation elimination, derived from `Lem`.
pub def dne_from_lem {A : Prop} (lem : Lem A) (h : Not (Not A)) : A :=
    match lem {
        Or.inl a => a,
        Or.inr na => absurd_prop (h na),
    }

/// `Lem` from double-negation elimination, so the two are interderivable and a
/// consumer may supply whichever it has.
///
/// The witness is `Or A (Not A)`'s OWN constructive double negation: given
/// `h : Not (Lem A)`, the left disjunct is refutable (so `Not A` holds) and the
/// right disjunct is refuted directly. `h` is read twice, which is why
/// `Copy (Not A)` above must exist.
pub def lem_from_dne (dne : (B : Prop) -> Not (Not B) -> B) (A : Prop) : Lem A :=
    dne (Lem A) (fn (h : Not (Lem A)) => h (Or.inr (fn (a : A) => h (Or.inl a))))

/// De Morgan's other law, which needs `Lem` -- recorded in `props.mo` as NOT
/// constructive.
pub def not_and_elim {A B : Prop} (lem : Lem A) (h : Not (And A B)) : Or (Not A) (Not B) :=
    match lem {
        Or.inl a => Or.inr (fn (b : B) => h (And.both a b)),
        Or.inr na => Or.inl na,
    }

// ─── Presence pin ──────────────────────────────────────────────────────

#[test]
def test_logic_quantifiers_elaborate : Bool := true
