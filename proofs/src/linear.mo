/// Linear logic's connectives, as ordinary Monad types, plus the laws the
/// CURRENT checker can prove about them.
///
/// This module exists to answer one question with a machine check instead
/// of an argument: *what linear logic does Monad actually enforce?* The
/// answer, measured 2026-12-11, is "a fragment, and not the one the word
/// suggests". Everything below is written so that the difference is
/// visible in the types rather than buried in prose:
///
/// - the connectives are `#[linear]` inductives, so their binders are
///   counted exactly once by the affine rule
///   (`lang/src/typecheck/affine.mo`);
/// - every law that holds is a checked `def` in this file, so a regression
///   in the checker breaks a proof rather than a document;
/// - every law that does NOT hold has a pin in
///   `proofs/src/checker/linear_props.mo` asserting the current (wrong)
///   acceptance, so closing the gap is a test inversion, not a hunt.
///
/// ## What is enforced
///
/// | Rule | Status |
/// |---|---|
/// | Contraction is refused: a `#[linear]` binder used twice is an error | ✅ enforced |
/// | A `#[linear]` value may not be captured by a closure | ✅ enforced |
/// | `Copy`/`Clone` instances for a `#[linear]` carrier are refused | ✅ enforced |
/// | Weakening: a `#[linear]` binder left unused is **legal** | ⚠️ by design since C2 |
/// | `#[linear]` does not propagate through a struct FIELD | ❌ gap |
///
/// The weakening row is the surprising one and it is deliberate: `8ad91501`
/// (C2) retired `linear_unused` on the argument that a value is consumed by
/// its destructor. That is a coherent affine story and it is what
/// `plans/bootstrapping/ownership-regions-memory.md` O4 assumes — but it
/// means "exactly once" is really "at most once", i.e. **affine**, not
/// linear. So this module describes an *affine* implication `-o` with a
/// usable linear fragment, never `⊸`.
///
/// ## The connectives, and why `&` and `or` are absent
///
/// `Ten` (⊗) and `Plus` (⊕) are declared. The additive conjunction `A & B`
/// is NOT declared, and the multiplicative disjunction `A ⅋ B` is not
/// either, because in the current checker they would be *the same types* as
/// `Ten` and `Plus` respectively: with weakening free for non-linear
/// components, `Ten`'s elimination may discard a component
/// (`match p { Ten.ten a _ => a }` is accepted, measured), which is exactly
/// `&`'s projection. Adding a second name for an indistinguishable type
/// would suggest a distinction the checker cannot make.
/// `linear_props.mo` pins that.
///
/// The exponentials have no analogue here: `!A` (unrestricted) is what a
/// `Copy` instance licenses, and `?A` has no dual in an affine system.
use init::equiv {Path}
use proofs::paths {refl}

// ─── Multiplicative ────────────────────────────────────────────────

/// Tensor `A ⊗ B`: both components are present, and a consumer of the pair
/// consumes both. Linear because a linear *container* must not be
/// duplicated or dropped as a whole.
#[linear]
pub type Ten A B {
    ten (fst : A) (snd : B)
}

/// The multiplicative unit `1`: the empty tensor.
#[linear]
pub type One {
    one
}

/// Tensor introduction, as an eliminator: the only way to consume a `Ten`
/// and use both halves. A direct `match` is equivalent; this def names the
/// rule so a law can cite it.
pub def ten_elim {A B C : Type} (p : Ten A B) (k : A -> B -> C) : C :=
    match p { Ten.ten a b => k a b }

/// `(A ⊗ B) ⊗ C ⊸ A ⊗ (B ⊗ C)` — associativity, one direction.
pub def ten_assoc {A B C : Type} (p : Ten (Ten A B) C) : Ten A (Ten B C) :=
    match p { Ten.ten ab c => match ab { Ten.ten a b => Ten.ten a (Ten.ten b c) } }

/// The inverse of `ten_assoc`.
pub def ten_assoc_inv {A B C : Type} (p : Ten A (Ten B C)) : Ten (Ten A B) C :=
    match p { Ten.ten a bc => match bc { Ten.ten b c => Ten.ten (Ten.ten a b) c } }

/// `A ⊗ B ⊸ B ⊗ A` — commutativity.
pub def ten_comm {A B : Type} (p : Ten A B) : Ten B A :=
    match p { Ten.ten a b => Ten.ten b a }

/// `1 ⊗ A ⊸ A`.
pub def ten_one_left {A : Type} (p : Ten One A) : A :=
    match p { Ten.ten u a => match u { One.one => a } }

/// `A ⊗ 1 ⊸ A`.
pub def ten_one_right {A : Type} (p : Ten A One) : A :=
    match p { Ten.ten a u => match u { One.one => a } }

/// `A ⊸ 1 ⊗ A`. The unit is introduced, not discarded.
pub def ten_one_intro {A : Type} (a : A) : Ten One A :=
    Ten.ten One.one a

/// `1 ⊸ A ⊸ A` — the unit is genuinely consumed here.
pub def one_elim {A : Type} (u : One) (k : A) : A :=
    match u { One.one => k }

// ─── Additive ──────────────────────────────────────────────────────

/// Disjunction `A ⊕ B` (the additive sum): a consumer must handle both
/// branches, and each branch consumes exactly one component.
#[linear]
pub type Plus A B {
    inl (a : A),
    inr (b : B)
}

/// `Plus` elimination: the only way to consume a sum.
pub def plus_elim {A B C : Type} (s : Plus A B) (f : A -> C) (g : B -> C) : C :=
    match s { Plus.inl a => f a, Plus.inr b => g b }

/// `(A ⊕ B) ⊕ C ⊸ A ⊕ (B ⊕ C)`.
pub def plus_assoc {A B C : Type} (s : Plus (Plus A B) C) : Plus A (Plus B C) :=
    match s {
        Plus.inl ab =>
            match ab {
                Plus.inl a => Plus.inl a,
                Plus.inr b => Plus.inr (Plus.inl b),
            },
        Plus.inr c => Plus.inr (Plus.inr c),
    }

/// `A ⊕ (B ⊕ C) ⊸ (A ⊕ B) ⊕ C`.
pub def plus_assoc_inv {A B C : Type} (s : Plus A (Plus B C)) : Plus (Plus A B) C :=
    match s {
        Plus.inl a => Plus.inl (Plus.inl a),
        Plus.inr bc =>
            match bc {
                Plus.inl b => Plus.inl (Plus.inr b),
                Plus.inr c => Plus.inr c,
            },
    }

/// `A ⊕ B ⊸ B ⊕ A`.
pub def plus_comm {A B : Type} (s : Plus A B) : Plus B A :=
    match s { Plus.inl a => Plus.inr a, Plus.inr b => Plus.inl b }

// ─── The distributive law, and the line it draws ───────────────────

/// `A ⊗ (B ⊕ C) ⊸ (A ⊗ B) ⊕ (A ⊗ C)`.
///
/// This direction IS a linear-logic theorem and it type-checks: `A` is
/// consumed once on each branch, because the branches are alternatives.
pub def distrib {A B C : Type} (p : Ten A (Plus B C)) : Plus (Ten A B) (Ten A C) :=
    match p {
        Ten.ten a s =>
            match s {
                Plus.inl b => Plus.inl (Ten.ten a b),
                Plus.inr c => Plus.inr (Ten.ten a c),
            },
    }

/// `(A ⊗ B) ⊕ (A ⊗ C) ⊸ A ⊗ (B ⊕ C)`.
///
/// The matches are nested INLINE, and that is load-bearing rather than
/// stylistic: factoring either arm into a helper
/// (`distrib_inv_l {A B C} (p : Ten A B) : Ten A (Plus B C)`) fails with
/// `type mismatch: expected … found (Ten A (Plus A C) C)` — the helper's
/// `C` and the scrutinee's `C` are distinct variables and the checker
/// unifies them positionally through the `Plus` index. Measured 2026-12-11.
pub def distrib_inv {A B C : Type} (s : Plus (Ten A B) (Ten A C)) : Ten A (Plus B C) :=
    match s {
        Plus.inl ab =>
            match ab { Ten.ten a b => Ten.ten a (Plus.inl b) },
        Plus.inr ac =>
            match ac { Ten.ten a c => Ten.ten a (Plus.inr c) },
    }

// ─── Additive falsity: the missing eliminator ──────────────────────

/// Additive falsity `0`: the empty type. A consumer of the empty type may
/// conclude anything, and that rule (`0 ⊸ A`) is **not writable today**:
/// `match z { }` is a PARSE error (`expected '('`), so there is no
/// empty-arm match to write. `Void` (`init/src/prelude.mo`) has the same
/// limitation, and `absurd`-by-recursion is refused by the termination
/// checker.
///
/// Declared anyway, because the TYPE is the honest half of the claim: a
/// value of it cannot be built, which is what makes it falsity. The
/// eliminator is a recorded gap (`plans/type-system/linear-logic.md`), not
/// an omission.
#[linear]
pub type Zero {}

// ─── Path laws over a payload ──────────────────────────────────────

/// Commutativity is an involution on the nose, for a payload-carrying
/// tensor whose components are `Copy` (`String` here, so the checker may
/// compare the two sides).
///
/// Written with the Path type spelled OUT rather than through a named
/// family def. A family (`ten_comm_invol_fam p := Path (Ten A B) … p`)
/// fails twice over, both measured: the family uses its binder `p` twice
/// (affine rejects it, and `#[proof]`-on-a-def is retired), and the
/// checker then refuses to unfold the family at the `refl` site
/// (`expected (ten_comm_invol_fam …), found (Path (Ten String String) …)`).
pub def ten_comm_invol (a : String) (b : String) :
    Path (Ten String String) (ten_comm (ten_comm (Ten.ten a b))) (Ten.ten a b) :=
    refl (Ten.ten a b)

// ─── A payload-sized use of the eliminators ────────────────────────

/// The eliminators are usable at a concrete type, not only abstractly.
pub def ten_payload (p : Ten String String) : String :=
    ten_elim p (fn a b => String.concat a b)
