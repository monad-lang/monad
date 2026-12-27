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
