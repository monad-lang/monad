// The `momath` mote's library root -- bare `use momath` resolves here.
//
// A SMALL, NAMED surface rather than `{*}` globs, for the reason
// `lang/src/lib.mo`'s header gives: a glob over a module this size pulls its
// whole namespace into every importer's scope, which is both slow and a
// name-collision hazard. A consumer that wants more names one module
// (`use lib::logic::props {...}`).
//
// This is the AMBIENT hub of the mote: `use lib::logic::props` and
// `use momath::logic::props` reach the same file.
//
// ─── What is deliberately NOT re-exported ────────────────────────────────
//
// Nothing from `proofs/`'s own `lib.mo` -- that hub re-exports the whole
// mathematical half and a `{*}` here would pull `univalence`, `linear` and the
// `Path` machinery into every importer whether it wants them or not. A module
// that needs a `proofs` def names it (`use proofs::nat {add_assoc}`).
//
// `Path` itself is NOT re-exported either. It is spelled `use init::equiv
// {Path}` everywhere in the tree, deliberately: `Path` re-exported from an
// ambient hub collides with `std::path`'s (the 12-file regression
// `slow_tests/src/path_elaboration_tests.mo` records). Consumers of a MoMath
// module that mentions `Path` get it through that module's signature.
//
// `Exists` is NOT re-exported: it is the PRELUDE's (`Sigma` at `Prop`), so it is
// already ambient, and a brace item can only name a declaration that lives in
// the module it is written against.
pub use lib::logic::props {And, Or, Not}
pub use lib::logic::equality {
    congr, congr_l, congr_r, eq_refl, eq_sym, eq_trans, eq_trans3,
}
pub use lib::logic::quantifiers {forall_elim, exists_intro, exists_elim}

// ─── Sets ────────────────────────────────────────────────────────────────
//
// The definitions a consumer builds on, not every lemma. The lemmas are reached
// as `use momath::sets::sets {...}`.
pub use lib::sets::sets {Set, mem, subset, set_eq, union, inter, compl}
pub use lib::sets::relations {Rel, Endo, reflexive, symmetric, transitive, equivalence, partial_order}
pub use lib::sets::functions {comp, id_fn, Injective, Surjective}

// ─── Algebra ──────────────────────────────────────────────────────────────
//
// The LAW RECORDS and the operations they are stated over. NOT the projections
// and NOT the theorems: a consumer names `use momath::algebra::group
// {cancel_l, ...}` for those, which keeps a name like `id_unique_l` (there is
// one in `monoid.mo` and another in `group.mo`) from colliding at the hub.
//
// The concrete VALUES (`nat_add_comm_monoid`, `bool_xor_abelian`, ...) are in
// `algebra/instances.mo` and are not re-exported either: a caller who wants a
// group instance names the one it wants, because "there is a group here" is a
// claim about a SPECIFIC carrier and operations.
pub use lib::algebra::semigroup {SemigroupLaw, CommSemigroupLaw}
pub use lib::algebra::monoid {MonoidLaw, CommMonoidLaw}
pub use lib::algebra::group {GroupLaw, AbelianGroupLaw}

// ─── Data ─────────────────────────────────────────────────────────────────
//
// The `data/` modules hold lemmas BEYOND `proofs/`. They are re-exported by
// MODULE, not by name: `data/nat.mo` and `data/list.mo` both define a `*_fam`, and
// the point of those modules is their theorems, which a caller names
// (`use momath::data::option {map_map}`).
//
// A consumer should know that the `data/` layer is DELIBERATELY small: it only
// contains lemmas whose proofs are machine-checked, which today excludes any
// induction whose family mentions a variable other than the eliminated one. See
// `plans/implementations/elim-captured-motive-skips-arms.md`.
pub use lib::data::nat {add_zero_recheck, zero_add_recheck}
pub use lib::data::list {map_id, append_nil}
pub use lib::data::option {map_id as option_map_id, map_map as option_map_map}

// ─── Number theory ────────────────────────────────────────────────────────
//
// The DEFINITIONS only. `Divides` and `Prime` are `Prop`-valued defs, and they are
// what a specification needs. The lemmas about them are absent, and
// `number_theory/basic.mo` records why one by one -- the short version is that
// number theory is two-variable, which is the one shape the checker does not
// verify (`plans/implementations/elim-captured-motive-skips-arms.md`).
pub use lib::number_theory::basic {Divides, Prime, mul_one}

// ─── Tactics ──────────────────────────────────────────────────────────────
//
// The proof-term CONSTRUCTORS, not a tactic engine. `TacticResult` is the shape a
// tactic returns (a proof or nothing), and the `simp_*` lemmas are the rule set an
// engine would consume. `omega`'s own gate is NOT met and
// `tactics/basic.mo` records why: an `omega` for a two-variable goal must emit the
// captured-family induction the checker does not verify.
pub use lib::tactics::basic {TacticResult, try_refl, tactic_fail}
pub use lib::tactics::basic {simp_add_left, simp_add_right, simp_chain, simp_succ}
