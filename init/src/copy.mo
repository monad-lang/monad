/// `Copy` — the only route to unrestricted (ω) use under the
/// affine-by-default experiment.
///
/// Part of Milestone 2 of that experiment (*Design B: Viability
/// Experiment*). Nothing enforces
/// multiplicity yet; this file declares the gate that enforcement will
/// consult, and `lang/src/typecheck/copy_class.mo` is the side that
/// consults it.
///
/// ## `Copy` is a commitment, not a convenience
///
/// An instance is a STANDING permission: from the moment it exists, every
/// two-use site on that type anywhere in the program duplicates silently,
/// with nothing at the call site to show it happened. `Clone.clone` is the
/// opposite — one visible call, one fresh owner, cost on the line that
/// pays it. So when the checker reports an over-used binder it names the
/// explicit routes first and offers an instance last
/// (`lang/typecheck/diagnostic.mo`'s `copy_required` message).
///
/// The cost is genuinely different per route, which is why the ordering is
/// not cosmetic. `Clone.clone` on a `List A` rebuilds the spine. `Copy`
/// on a heap-allocated type duplicates the POINTER, and stays sound only
/// because a `Copy`-typed allocation is Region-classified and never freed
/// individually (see "`Nat` IS `Copy`" below). Granting an instance to a
/// type whose duplicates are large is how a borrow-shaped workload quietly
/// becomes a copying one — the reason `List`, `Map`, `ByteBuf` and
/// `HashMap` deliberately have none.
///
/// ## Why this lives in `init`
///
/// `init` is the pure, portable core — it "depends on nothing: it must
/// work in any environment, wasm and embedded targets included"
/// (`init/mote.toml`). `Copy` is a type-system concept with no OS
/// surface, and `Pair`, which `copy` returns, is already here
/// (`init/src/prelude.mo`). It started out in `std` and had to move:
/// `Shared A` belongs in `init` for the same reason, `std` depends on
/// `init` and never the reverse, so a `Copy` in `std` would strand
/// `instance Copy (Shared A)` away from its own type and put it out of
/// reach of every `init`-only consumer.
///
/// ## Why a class and not a compiler table
///
/// Under Design B every binder is affine by default: usable at most
/// once, droppable. Sharing has to be *requested*, and the request is
/// checked by the same instance machinery that types the rest of the
/// program rather than by a list baked into the checker. That makes the
/// gate user-extensible — a plain-old-data type of your own can opt in —
/// where a hardcoded table would not.
///
/// ## Why `copy` returns a pair
///
/// Duplication is the thing being authorised, so the method's type says
/// exactly that: one value in, two out. Design B's rule R3 names this
/// primitive `dup`, and a use that needs ω elaborates to it — `x * x`
/// becoming `let (a, b) = copy x; a * b`, inserted by the compiler, not
/// written. **There is no copy call in the surface language**, and none
/// of the instances below is meant to be called by hand.
///
/// ## The instance bodies duplicate, and cannot not
///
/// `Pair.pair x x` uses `x` twice. Under the very rule this class
/// gates, that is a double use needing `Copy I64` — which is what is
/// being defined. The circularity is real and it is why Design B says
/// builtin instances lower to a core `dup` primitive rather than to a
/// checkable Monad body: bitwise duplication of a scalar is trusted, not
/// verified. Until erasure and `dup` exist these bodies are ordinary
/// code, and an affine checker run over this file would flag every one
/// of them. That is expected, and this comment is the reason not to
/// "fix" it.
///
/// ## What is deliberately absent
///
/// `List`, `Map` and every other heap-allocated inductive. Design B
/// shares those through a borrow, and deep-copies them through an
/// explicit `Clone` whose cost stays visible at the call site. M1
/// measured why this matters: `List` is the second largest source of
/// over-used binders in the compiler's own corpus, so a `Copy (List A)`
/// instance would quietly convert a borrow-shaped workload into silent
/// deep copies.
///
/// **`String` IS `Copy`, and that is not a contradiction.** A compiled
/// `String` is a bare `char*` (`runtime/src/runtime_core.c`) pointing at
/// immutable UTF-8 bytes; no operation mutates a string's bytes, so two
/// pointers to the same bytes are observationally indistinguishable and
/// aliasing cannot be observed. `copy` therefore duplicates the POINTER,
/// never the bytes -- this is the `&str` reading of a string, not a
/// `Vec<u8>` reading. It is the one heap type where a bitwise duplicate
/// is the correct duplicate. The bytes themselves are the collector's
/// (or, once the collector is retired, a refcounted `StringObj`'s) --
/// that is a separate question from whether the value may be shared.
/// See `plans/type-system/quantitative-types.md`'s *Strings* section.
///
/// **`ByteBuf` is not here, and must not be.** It is a MUTABLE buffer
/// (`std/src/bytebuf.mo`); aliasing it would let one owner observe
/// another's writes, so it stays affine despite being collector-managed.
///
/// **`Nat` IS `Copy` — a pointer duplicate of an immutable chain, and a
/// region-bound one.** `Nat` is unary (`type Nat { zero, succ (n : Nat) }`,
/// `init/src/prelude.mo`), so a value is a heap chain and `copy` hands out
/// the same pointer twice. That is sound only because the allocation is
/// never freed individually: the decided memory model
/// (`plans/bootstrapping/ownership-regions-memory.md` O3) classifies
/// `Copy`-typed allocations as **Region**, freed whole with their arena,
/// and O4's `drop_<T>` skips `Copy` fields and binders. The earlier
/// version of this comment forbade the instance on the strength of a
/// double free — that argument applies to *direct free*, which is exactly
/// what O3's classification rules out. Those three invariants (same
/// `is_copy` verdict decides allocation class and field skips; drop-point
/// emission guarded by `is_copy`; never free a region cell individually)
/// are the contract this instance depends on. Until O3/O4 land nothing is
/// freed at all, so it is safe today as well.
///
/// Granting it also removes the corpus's only *unfixable* `Nat.mul`
/// violation: multiplying by `b` reuses `b` once per recursion step, which
/// no borrow can license (the argument is an owning position at every
/// callee). `Nat` is a pure immutable value; sharing it is the honest
/// model. Do NOT extend this reasoning to `List`, `Term`, `ModulePath`,
/// `HashMap` or `Scope`: those are mutable or deliberately structural, and
/// `Copy` there would turn ownership into a silent deep copy.
pub class Copy A {
    def copy : A -> Pair A A
}

/// The constrained duplication step a `#[derive Copy]` body uses. Calling
/// `Copy.copy` directly from a generated instance keeps the class's abstract
/// signature (the documented promotion gap for a `#[derive]`'d instance), so a
/// non-`Copy` field would fail open at check time; routing through this def
/// makes `[Copy A]` a real call-site obligation once match-binder attribution
/// improves (today the generated accessors are untyped, so the failure still
/// lands at codegen; see `Copy.dup_with` and the derive's Known limit).
pub def Copy.dup [Copy A] (x : A) : Pair A A := Copy.copy x

/// `Copy.dup` with the pair destructured inside `init` source. Generated
/// derive code cannot write a `Pair.pair` match arm: the meta reifier's arm
/// name is a bare `Identifier`, so a user `pair` constructor elsewhere in the
/// program can capture the arm. Keeping the one `Pair.pair` pattern here, in
/// the mote that sorts before every dependency, removes that hazard from
/// generated code.
pub def Copy.dup_with [Copy A] (x : A) (k : A -> A -> B) : B :=
    match Copy.copy x {
        Pair.pair a b =>
            let a2 : A := a in
            let b2 : A := b in
            k a2 b2,
    }

// ---------- Builtin instances ----------
//
// Scalars, `Bool`, `Char`, `Unit` — Design B's *Copy policy for core
// types*. These are the types whose duplication is a register move.

pub instance Copy I64 {
    def copy (x : I64) : Pair I64 I64 := Pair.pair x x
}

pub instance Copy U64 {
    def copy (x : U64) : Pair U64 U64 := Pair.pair x x
}

pub instance Copy I32 {
    def copy (x : I32) : Pair I32 I32 := Pair.pair x x
}

pub instance Copy U32 {
    def copy (x : U32) : Pair U32 U32 := Pair.pair x x
}

pub instance Copy U8 {
    def copy (x : U8) : Pair U8 U8 := Pair.pair x x
}

pub instance Copy I8 {
    def copy (x : I8) : Pair I8 I8 := Pair.pair x x
}

pub instance Copy I16 {
    def copy (x : I16) : Pair I16 I16 := Pair.pair x x
}

pub instance Copy U16 {
    def copy (x : U16) : Pair U16 U16 := Pair.pair x x
}

pub instance Copy F64 {
    def copy (x : F64) : Pair F64 F64 := Pair.pair x x
}

pub instance Copy F32 {
    def copy (x : F32) : Pair F32 F32 := Pair.pair x x
}

pub instance Copy Bool {
    def copy (x : Bool) : Pair Bool Bool := Pair.pair x x
}

pub instance Copy Char {
    def copy (x : Char) : Pair Char Char := Pair.pair x x
}

pub instance Copy Unit {
    def copy (x : Unit) : Pair Unit Unit := Pair.pair x x
}

/// A `String` is an immutable shared pointer (see this file's header):
/// duplicating it copies the pointer, never the bytes. Every operation
/// on a `String` is read-only, so the alias is unobservable. The bytes
/// stay collector-owned; that is why this instance needs no free.
pub instance Copy String {
    def copy (x : String) : Pair String String := Pair.pair x x
}

/// `Nat` is an immutable value; the duplicate is the same chain pointer.
/// Sound because `Copy`-typed allocations are Region-classified and never
/// freed individually — see this file's header for the invariants that
/// instance depends on.
pub instance Copy Nat {
    def copy (x : Nat) : Pair Nat Nat := Pair.pair x x
}

/// A dimension is a compile-time index, not a runtime value: codegen emits
/// `i0`/`i1` as the immediates 0/1, so a duplicate is a register move and two
/// binders cannot own the same allocation through it. This is the one case
/// where the value is not a pointer at all, which is exactly why the interval
/// needs its own instance rather than a general rule.
///
/// It exists for the cubical combinators that apply TWO paths at the same
/// dimension (`ap2`'s `f (p i) (q i)`, `path_pair`'s `dpair (p i) (q i)`); under
/// the affine-by-default rule the second use is rejected in any mote that
/// enforces it, and `proofs/` enforces it.
///
/// The QUALIFIED spelling matters: it is what keeps this instance off a bare
/// `I` type variable elsewhere (`instance Monad (Protocol I I)`) -- see
/// `filter_unknown_types` in `lang/src/scope.mo`.
pub instance Copy Cubical.I {
    def copy (i : Cubical.I) : Pair Cubical.I Cubical.I := Pair.pair i i
}
/// The product comonad: `E` is a read-only environment, so `extract` is the
/// second component and `duplicate` copies it into both halves.
///
/// `duplicate`/`extend` store `e` twice, which is a real duplication of the
/// environment — licensed by `[Copy E]`, the polymorphic half of the Copy
/// gate (`copy_vars_of_def`). Requiring `Copy` here is honest: a comonad
/// over a linear environment cannot hand out two copies of it.
pub instance {E : Type} [Copy E] Comonad (Pair E) {
    def extract (p : Pair E A) : A :=
        match p { Pair.pair _ a => a }

    // `e` is duplicated deliberately, through `Copy.copy`: the affine
    // rule sees ONE use of the binder, and the duplication it licenses is
    // the instance's `[Copy E]`. (The rule's syntactic type attribution
    // reads the constructor's declared field type, `A`, not this
    // instance's `E`, so a bare second mention would be reported as a
    // double move of an affine binder.)
    def duplicate (p : Pair E A) : Pair E (Pair E A) :=
        match p {
            Pair.pair e a =>
                match Copy.copy e {
                    Pair.pair e1 e2 => Pair.pair e1 (Pair.pair e2 a),
                },
        }

    def extend (f : Pair E A -> B) (p : Pair E A) : Pair E B :=
        match p {
            Pair.pair e a =>
                match Copy.copy e {
                    Pair.pair e1 e2 => Pair.pair e1 (f (Pair.pair e2 a)),
                },
        }
}
