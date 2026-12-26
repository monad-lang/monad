/// `Copy` — the class that licenses unrestricted (ω) use.
///
/// An instance is a STANDING permission: from then on, every two-use site on
/// that type duplicates silently. `Clone.clone` is the opposite -- one visible
/// call, one owner, cost at the call site -- which is why the checker offers an
/// instance last (`copy_required`).
///
/// `copy` returns a `Pair` because duplication is what is being authorised: one
/// in, two out. There is no copy call in the surface language; a use that needs
/// ω elaborates to it.
///
/// The instances below use their binder twice, which under this very rule is a
/// double use. That is expected: Design B lowers builtin instances to a trusted
/// core `dup`, so these bodies are not meant to be checkable (or called).
///
/// `String` and `Nat` are `Copy` (pointer duplicates of immutable data); `List`,
/// `Map`, `ByteBuf` and `HashMap` deliberately are not. See
/// `plans/type-system/quantitative-types.md` §"`Copy` is a commitment" for why,
/// per type.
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

/// `Copy (Option String)`: a `Option String` is a nullable pointer, so
/// duplicating it shares one immutable string. CONCRETE, because a parametric
/// `[Copy A] Copy (Option A)` is unsound on this checker -- its premise is not
/// discharged, so it would resolve for `Option (Cell I64)` too. See
/// plans/type-system/parametric-instance-premise-not-discharged.md.
///
/// This is a common enough shape (`Ctx.header`, `Ctx.param`, `lib_doc`,
/// `Json.get_str`'s caller, a lookup that may miss) that every reader would
/// otherwise need its own instance.
pub instance Copy (Option String) {
    def copy (o : Option String) : Pair (Option String) (Option String) :=
        match o {
            // `String` is `Copy` (an immutable pointer), so its own `copy` is
            // what produces the two owners; naming the payload twice would be a
            // double move of an affine binder instead.
            some s => match Copy.copy s {
                Pair.pair a b => Pair.pair (some a) (some b),
            },
            none => Pair.pair none none,
        }
}
