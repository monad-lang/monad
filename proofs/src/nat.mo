// Basic `Nat` theorems.
//
// Recursive induction is written through an EXPLICIT eliminator with a NAMED
// type family, not a direct recursive `match`:
//
//   * the dependent-match fallback needs the result type to be a type-level
//     function of the scrutinee that the checker can see, and a direct
//     self-call inside the arm loses the level instantiation of `Path`
//     (measured: `expected Nat, found Prop`);
//   * the family is a named def, so `nat_elim fam …` instantiates `P` once.
//
// `#[proof]` gives the defs the affine exemption: the eliminator's step uses
// its predecessor twice (`hs k (nat_elim … k)`), and a family that mentions
// its argument twice would otherwise be rejected as affine. The bodies are
// still fully type-checked; the marker only licenses sharing.

use init::equiv {Path}
use proofs::paths {refl, ap, trans}

/// Structural induction over `Nat`, into an arbitrary type family.
pub def nat_elim (P : Nat -> Type) (hz : P Nat.zero)
    (hs : (k : Nat) -> P k -> P (Nat.succ k)) (n : Nat) : P n :=
    match n {
        Nat.zero => hz,
        Nat.succ k => hs k (nat_elim P hz hs k),
    }

/// `n + 0 = n`.
pub def add_zero_fam (n : Nat) : Type :=
    Path Nat (Nat.add n Nat.zero) n

pub def add_zero (n : Nat) : Path Nat (Nat.add n Nat.zero) n :=
    nat_elim add_zero_fam (refl Nat.zero) (fn k ih => ap Nat.succ ih) n

/// `0 + n = n` holds definitionally.
pub def zero_add (n : Nat) : Path Nat (Nat.add Nat.zero n) n :=
    refl n

/// Addition is associative.
pub def add_assoc_fam (b : Nat) (c : Nat) (a : Nat) : Type :=
    Path Nat (Nat.add (Nat.add a b) c) (Nat.add a (Nat.add b c))

pub def add_assoc (a : Nat) (b : Nat) (c : Nat) :
    Path Nat (Nat.add (Nat.add a b) c) (Nat.add a (Nat.add b c)) :=
    nat_elim (add_assoc_fam b c) (refl (Nat.add b c))
        (fn k ih => ap Nat.succ ih) a

// ── The other direction, and multiplication ───────────────────────────
//
// `Nat.add` recurses on its FIRST argument, so the `zero`/`succ` equations for
// that argument are definitional (`zero_add` above, `succ_add` below) while the
// mirrored ones need induction (`add_zero` above, `add_succ` below). That
// asymmetry is the whole shape of `Nat` arithmetic here and is worth stating,
// because it is what a reader gets wrong when they assume `+` commutativity is
// free.

/// `succ a + b = succ (a + b)`: the induction STEP for `+`. Definitional,
/// because `Nat.add` scrutinises its first argument and this equation is
/// exactly what its `succ` arm returns.
pub def succ_add (a : Nat) (b : Nat) :
    Path Nat (Nat.add (Nat.succ a) b) (Nat.succ (Nat.add a b)) :=
    refl (Nat.succ (Nat.add a b))

/// `a + succ b = succ (a + b)`: the mirrored step, which is NOT definitional
/// and needs induction on `a`.
pub def add_succ_fam (b : Nat) (a : Nat) : Type :=
    Path Nat (Nat.add a (Nat.succ b)) (Nat.succ (Nat.add a b))

pub def add_succ (a : Nat) (b : Nat) :
    Path Nat (Nat.add a (Nat.succ b)) (Nat.succ (Nat.add a b)) :=
    nat_elim (add_succ_fam b) (refl (Nat.succ b)) (fn k ih => ap Nat.succ ih) a

/// `a * 0 = 0`, by induction on `a`. The `succ` case needs `add_zero` -- which
/// is why this cannot be stated before it -- and `trans` to chain that with the
/// induction hypothesis.
pub def mul_zero_fam (a : Nat) : Type := Path Nat (Nat.mul a Nat.zero) Nat.zero

pub def mul_zero (a : Nat) : Path Nat (Nat.mul a Nat.zero) Nat.zero :=
    nat_elim mul_zero_fam (refl Nat.zero)
        (fn k ih => trans (add_zero (Nat.mul k Nat.zero)) ih) a

/// `0 * a = 0`: definitional, because `Nat.mul` scrutinises its first argument
/// and `zero`'s arm is `Nat.zero` outright.
pub def zero_mul (a : Nat) : Path Nat (Nat.mul Nat.zero a) Nat.zero :=
    refl Nat.zero

/// `succ a * b = b + a * b`: the induction STEP for `*`, definitional for the
/// same reason `succ_add` is.
pub def mul_succ (a : Nat) (b : Nat) :
    Path Nat (Nat.mul (Nat.succ a) b) (Nat.add b (Nat.mul a b)) :=
    refl (Nat.add b (Nat.mul a b))

/// `a + b = b + a`. The base case IS the theorem `add_zero b`; the step chains
/// `succ_add` (definitional) with the induction hypothesis lifted by
/// `ap Nat.succ`, which is the first place `proofs/`'s path composition pays
/// for itself.
#[allow_non_affine "proof: a HoTT statement over a type VARIABLE, which cannot have a Copy instance"]
pub def add_comm_fam (b : Nat) (a : Nat) : Type := Path Nat (Nat.add a b) (Nat.add b a)

pub def add_comm (a : Nat) (b : Nat) : Path Nat (Nat.add a b) (Nat.add b a) :=
    nat_elim (add_comm_fam b) (add_zero b)
        (fn k ih => trans (succ_add k b) (ap Nat.succ ih)) a

// ── Congruence under a capture (ISSUE-20's corpus pin) ────────────────
//
// Until 2026-12-25 NO proof could congrue under a function that CAPTURES a
// variable. The checker instantiates a callee's return type by rewriting free
// NAMES, and `ap`'s own implicit parameters are literally `{a : A}`
// `{b : A}`, so a caller's captured `b` was rewritten into `ap`'s solved `b`
// (the path's right endpoint) and the reported type no longer met the written
// one. Filed as `plans/implementations/ap-mangles-a-captured-argument.md`.
//
// The def below is the minimal statement of what that blocked, and it is the
// tool every distributivity proof needs: `Nat.add b` is a congruence. The
// captured parameter is named `b` on purpose -- that is the name that
// collided, so `add_left_congr` is the corpus-level pin: it fails to check on
// the unfixed compiler and checks on the fixed one. The leaf-rule pins for
// the walk itself live in
// `lang/src/typecheck/name_subst.mo` (`test_name_subst_term_leaves_a_NAMED_
// bound_var_untouched` and its sibling), which is where the rule is, and they
// are mutation-checked: they fail on the old arm and pass on the new one.
//
// The fix is in `lang/src/typecheck/name_subst.mo`: a de Bruijn-BOUND
// occurrence is never a substitution target, whatever its debug name. That is
// what the walk's own doc had always claimed ("leaving every bound index
// alone untouched"); the code matched on the name alone.
pub def add_left_congr (b : Nat) (m : Nat) (n : Nat) (p : Path Nat m n) :
    Path Nat (Nat.add b m) (Nat.add b n) :=
    ap (fn x => Nat.add b x) p

/// The same congruence on the RIGHT, whose capture is `Nat.add`'s second
/// argument -- the shape `mul_add`'s step needs, and the one that made the
/// failure look like an `ap` bug rather than a name collision.
pub def add_right_congr (b : Nat) (m : Nat) (n : Nat) (p : Path Nat m n) :
    Path Nat (Nat.add m b) (Nat.add n b) :=
    ap (fn x => Nat.add x b) p

// ── Multiplication: what proves, and what is still open ───────────────
//
// `mul_zero`, `zero_mul` and `mul_succ` above are the equations that need no
// capture. Distributivity --
//
//     mul_add : a * (b + c) = a * b + a * c
//
// -- is now UNBLOCKED (its step is `ap (fn x => Nat.add x a) ih`, a capture,
// which is why `add_right_congr` above is stated first) but not yet written:
// the step also needs `add_comm` woven through `add_assoc` at two places, and
// getting that algebra right is its own piece of work rather than a
// side-effect of fixing the checker. It gates `mul_assoc`, which gates
// `mul_comm`.
//
// Do NOT route around a gap like that with `Clone.clone`/`Shared.of`: the
// captured values here are additions of `Nat`, which is `Copy`, so a
// laundering dance would type-check -- and it would be a workaround hidden
// inside the library that is supposed to be the honest statement of what
// holds.
