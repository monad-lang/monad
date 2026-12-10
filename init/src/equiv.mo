// Equivalence and contractibility (univalence.md Stage 6a).
//
// These defs live in `init` (they moved back from `proofs/src/equiv.mo`).
//
// `#[proof]` is on `Path` ALONE, and it is an ACCEPTANCE policy for the Rust
// bootstrap host rather than a kernel property: the host parses no cubical
// forms and cannot apply `Cubical.PathP` dependently, so it fails on `Path`'s
// body -- `Cubical.PathP (fn _ => A) a b` -- with `type mismatch: <unknown>
// vs. (_ Cubical.i0)`. `#[proof]` is what makes the host skip that body.
//
// The other four defs (`isContr`, `fiber`, `isEquiv`, `Equiv`) carried it too
// and do NOT need it: they only MENTION `Path` in a signature, and the host
// types those fine without the attribute. Measured -- with `#[proof]` on all
// five the host reported 0 errors, and with it on `Path` alone it still
// reports 0. The redundant four are gone, so the exception is as small as it
// can be.
//
// AGENTS.md says `init` may not take that escape -- `proofs/` may, via
// `[host] verify = "declarations"` in its own mote.toml -- so this one site is
// a KNOWN, DELIBERATE exception. It is invisible to the affine rule now: the
// `#[proof]`-on-a-def retirement notice and the `is_equiv_path_holdout`
// exemption that suppressed it were both deleted once the corpus migrated, so
// nothing in `lang/typecheck/affine.mo` reads the attribute any more. What
// still needs it is the HOST. It is retired by giving the Rust host cubical
// support, not by dropping the attribute: without it `monad-rs check init`
// fails at `Path`, and that sweep is CI's `pre-commit-checks` corpus gate.
//
// `Path` is deliberately NOT re-exported from `init/src/lib.mo`: its `Path`
// would be ambient and collide with `std::path`'s (`slow_tests/src/
// path_elaboration_tests.mo` records the 12-file regression when that was
// tried). Callers reach it as `init::equiv`.
//
// Ordinary library defs -- no new `CubicalPrim` tag -- because the standard
// HoTT statements are pure `Sigma`/`Pi`/`Path` compositions and none of them
// ever unfolds `Path`'s own body; only its signature is needed. `Path`
// itself carries the body `Cubical.PathP (fn _ => A) a b`.
//
// Universe-polymorphic like `Sigma`: each def takes its own level(s), so the
// same statements serve `Prop`- and `Type`-level carriers.
//
// Every def below is affine-clean -- a type former mentions each parameter
// once -- so none of them relies on `#[proof]`'s (retired) body exemption.
// `#[proof]` on a TYPE is a different thing and is untouched; see
// `init/src/view.mo`'s `At`.

#[proof]
pub def Path {u : Universe} (A : Sort u) (a : A) (b : A) : Sort u :=
    Cubical.PathP (fn _ => A) a b

/// A proof is `Copy`: a path never reaches run time (the compiled form of a
/// `Path` is erased -- there is nothing to own), so sharing one costs nothing
/// and two uses cannot double-free. Without it the affine rule rejects the
/// ordinary cubical proofs that mention the same path twice -- a contraction's
/// `pair_path p (fn i j => p (ijoin i j))`, a `path_pair` whose two components
/// depend on the same path.
///
/// It is a LIBRARY instance rather than a kernel rule about `Path`, for the
/// same reason `Copy Cubical.I` is: `Copy` is an ordinary class, and a proof
/// type is whatever the library says it is. Note this licenses duplicating a
/// PROOF, not the data a proof is about (`b : A` in `Sigma.dpair b (refl b)` is
/// still affine unless `A` has its own instance).
pub instance {u : Universe} {A : Sort u} {a : A} {b : A} Copy (Path A a b) {
    def copy (p : Path A a b) : Pair (Path A a b) (Path A a b) := Pair.pair p p
}

/// `isContr A` -- a point of `A` with every point equal to it.
pub def isContr {u : Universe} (A : Sort u) : Sort u :=
    Sigma A (fn center => ((x : A) -> Path A x center))

/// The homotopy fiber of `f` over `b`: a preimage together with a path from
/// its image to `b`.
pub def fiber {u : Universe} {v : Universe} (A : Sort u) (B : Sort v)
    (f : A -> B) (b : B) : Sort (max u v) :=
    Sigma A (fn a => Path B (f a) b)

/// `isEquiv f` -- every fiber is contractible.
pub def isEquiv {u : Universe} {v : Universe} (A : Sort u) (B : Sort v)
    (f : A -> B) : Sort (max u v) :=
    (b : B) -> isContr (fiber A B f b)

/// An equivalence is a map with a proof that it is one.
pub def Equiv {u : Universe} {v : Universe} (A : Sort u) (B : Sort v) : Sort (max u v) :=
    Sigma (A -> B) (fn f => isEquiv A B f)
