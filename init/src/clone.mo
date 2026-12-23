/// `Clone` — the **explicit** copy.
///
/// `Copy` duplicates the representation implicitly whenever a binder is used
/// more than once; `Clone` is the opposite: a user-visible call that produces
/// a NEW owned value. It is never inserted by the checker — an implicit deep
/// copy would hide its own cost — so a program that wants two owners writes
/// `Clone.clone` (or gets one from `#[derive Clone]`).
///
/// ## Why the result is a `Pair A A`
///
/// `Clone.clone x` consumes `x` and returns TWO owners. That is the honest
/// signature for a duplicate: the source is not smuggled through a borrow
/// wrapper, so there is no read mode to reason about and no way for a caller
/// to believe it still owns what it just gave away. A program that wants two
/// owners writes `Clone.clone x` and works with both halves; one that wants to
/// keep reading the original uses a `Copy` type instead.
///
/// ## What has an instance, and what deliberately does not
///
/// Scalars, `String` and the structural containers are here. **Mutable state
/// and handles are not** — `ByteBuf`, `Ref`, `Array`, `Channel`, `FdStream`,
/// `Ptr` and function types have no instance, because a deep copy of a
/// mutable cell or a session handle is either a second independent resource
/// (surprising) or impossible. A caller who wants that says so with its own
/// instance, in full view.
///
/// Instances may be constrained (`[Clone A] Clone (List A)`) — ordinary class
/// dispatch, unlike `Copy`, whose resolver deliberately refuses constrained
/// parametric instances (`lang/typecheck/copy_class.mo`).

/// The explicit deep duplicate: one owner in, TWO out. That signature IS the
/// contract -- a `Clone` never reads, it duplicates, so a caller who needs a
/// second owner asks for one visibly and pays for it here.
pub class Clone (A : Type) {
    def clone (x : A) : Pair A A
}

/// The constrained clone step a `#[derive Clone]` body uses. Direct
/// `Clone.clone` from generated code keeps the class's abstract signature for
/// a `#[derive]`'d instance (the promotion gap); routing through this def makes
/// `[Clone A]` the call-site obligation the checker will enforce once match
/// binders are attributed. Today the generated binder is untyped, so a
/// non-`Clone` field still fails at codegen (`no instance found`); see
/// `Copy.dup`'s comment in `init/copy.mo`.
pub def Clone.clone_field [Clone A] (x : A) : Pair A A := Clone.clone x

/// `Clone.clone_field` with the pair destructured inside `init` source — the
/// same reason `Copy.dup_with` exists (init/copy.mo): generated derive code
/// cannot write a `Pair.pair` match arm, because the meta reifier's arm name
/// is a bare `Identifier` and a user `pair` constructor elsewhere in the
/// program can capture the arm.
pub def Clone.clone_field_with [Clone A] (x : A) (k : A -> A -> B) : B :=
    match Clone.clone x {
        Pair.pair a b =>
            let a2 : A := a in
            let b2 : A := b in
            k a2 b2,
    }

// ---------- Builtin instances ----------
//
// Their bodies are the identity: every one of these types is `Copy` and
// immutable, so the "new value" is the same immutable value. They exist so a
// constrained container instance (`Clone (List I64)`) resolves.

pub instance Clone I64 {
    def clone (x : I64) : Pair I64 I64 := Pair.pair x x
}

pub instance Clone U64 {
    def clone (x : U64) : Pair U64 U64 := Pair.pair x x
}

pub instance Clone I32 {
    def clone (x : I32) : Pair I32 I32 := Pair.pair x x
}

pub instance Clone U32 {
    def clone (x : U32) : Pair U32 U32 := Pair.pair x x
}

pub instance Clone U8 {
    def clone (x : U8) : Pair U8 U8 := Pair.pair x x
}

pub instance Clone F64 {
    def clone (x : F64) : Pair F64 F64 := Pair.pair x x
}

pub instance Clone F32 {
    def clone (x : F32) : Pair F32 F32 := Pair.pair x x
}

pub instance Clone Bool {
    def clone (x : Bool) : Pair Bool Bool := Pair.pair x x
}

pub instance Clone Char {
    def clone (x : Char) : Pair Char Char := Pair.pair x x
}

pub instance Clone Unit {
    def clone (x : Unit) : Pair Unit Unit := Pair.pair x x
}

/// A `String` is an immutable shared pointer, so its clone is the same
/// pointer — a copy of the bytes is not wanted here (`Copy` already covers
/// sharing, and `String.concat ""` is how a caller asks for real bytes).
pub instance Clone String {
    def clone (x : String) : Pair String String := Pair.pair x x
}

// ---------- Structural instances ----------
//
// Every reachable non-`Copy` node is rebuilt into fresh storage, and BOTH
// halves are rebuilt: the point of `Clone` on a `List` is that the spine is
// duplicated rather than shared, which is exactly why it has no `Copy`.

pub instance [Clone A, Clone B] Clone (Pair A B) {
    def clone (p : Pair A B) : Pair (Pair A B) (Pair A B) :=
        match p {
            Pair.pair a b =>
                match Clone.clone a {
                    Pair.pair a1 a2 => match Clone.clone b {
                        Pair.pair b1 b2 =>
                            Pair.pair (Pair.pair a1 b1) (Pair.pair a2 b2),
                    },
                },
        }
}

pub instance [Clone A] Clone (Option A) {
    def clone (o : Option A) : Pair (Option A) (Option A) :=
        match o {
            Option.some a => match Clone.clone a {
                Pair.pair a1 a2 => Pair.pair (Option.some a1) (Option.some a2),
            },
            Option.none => Pair.pair Option.none Option.none,
        }
}

pub instance [Clone E, Clone A] Clone (Result E A) {
    def clone (r : Result E A) : Pair (Result E A) (Result E A) :=
        match r {
            Result.ok a => match Clone.clone a {
                Pair.pair a1 a2 => Pair.pair (Result.ok a1) (Result.ok a2),
            },
            Result.err e => match Clone.clone e {
                Pair.pair e1 e2 => Pair.pair (Result.err e1) (Result.err e2),
            },
        }
}

pub instance [Clone A] Clone (List A) {
    def clone (xs : List A) : Pair (List A) (List A) :=
        match xs {
            List.empty => Pair.pair List.empty List.empty,
            List.cons a rest =>
                // BOTH halves of the tail pair are rebuilt: the spine itself is
                // duplicated, not shared, which is why a `List` has no `Copy`.
                match Clone.clone a {
                    Pair.pair a1 a2 => match Clone.clone rest {
                        Pair.pair r1 r2 => Pair.pair (List.cons a1 r1) (List.cons a2 r2),
                    },
                },
        }
}
