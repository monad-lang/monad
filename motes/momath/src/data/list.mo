// `List` lemmas that are MACHINE-CHECKED.
//
// ─── THE RULE THIS FILE FOLLOWS ────────────────────────────────────────────
//
// `plans/implementations/elim-captured-motive-skips-arms.md`: an eliminator
// whose motive CAPTURES a variable has its arms SKIPPED. So a lemma lands here
// only if its induction family mentions the eliminated variable and NOTHING
// else -- i.e. the statement is about ONE list.
//
// Every def below was verified by MUTATION: replace the induction step with
// `refl List.empty` (a term of the wrong type) and confirm `monad check` FAILS.
// A def that survives that mutation is not a proof and does not belong here.
// That single rule is why this file is short: `rev (rev xs) = xs`,
// `map f (map g xs) = map (f . g) xs`, `len (xs ++ ys) = len xs + len ys` and
// every other two-variable `List` lemma need a captured family, so they are
// RECORDED AS BLOCKED at the bottom rather than written and mislabelled.
//
// The `List` operations cited are the PRELUDE's (`List.append`, `List.map`) and
// `proofs/src/list.mo`'s (`list_elim`).
use init::equiv {Path}
use proofs::paths {refl, ap}
use proofs::list {list_elim}

// ─── `map` ──────────────────────────────────────────────────────────────

/// `map id xs = xs`.
///
/// The family mentions `xs` only, so both arms are compared. The step lifts the
/// induction hypothesis under `List.cons x` -- `ap` with a lambda that captures
/// `x`, which is the shape `proofs/src/nat.mo`'s `add_left_congr` pins and which
/// checks.
#[allow_non_affine "proof: the family mentions its argument twice (`Path (List A) (List.map id xs) xs`); `List A` has no Copy instance and a PROOF of a two-mention statement cannot have one"]
pub def map_id_fam {A : Type} (xs : List A) : Type :=
    Path (List A) (List.map (fn (a : A) => a) xs) xs

pub def map_id {A : Type} (xs : List A) :
    Path (List A) (List.map (fn (a : A) => a) xs) xs :=
    list_elim map_id_fam (refl List.empty)
        (fn (x : A) => fn (t : List A) => fn (ih : map_id_fam t) =>
            ap (fn (tl : List A) => List.cons x tl) ih)
        xs

// ─── `append` ───────────────────────────────────────────────────────────

/// `xs ++ [] = xs`. `proofs/src/list.mo` has this (`append_nil`) with the SAME
/// single-variable family; it is re-stated here so this module's own surface is
/// complete and so the mutation pin lives next to the lemmas it protects.
///
/// The family mentions `xs` only. MEASURED both ways: the real step
/// (`ap (fn tl => List.cons x tl) ih`) checks, and `refl List.empty` does not.
#[allow_non_affine "proof: same as `map_id_fam` -- the family mentions `xs` twice"]
pub def append_nil_fam {A : Type} (xs : List A) : Type :=
    Path (List A) (List.append xs List.empty) xs

pub def append_nil {A : Type} (xs : List A) :
    Path (List A) (List.append xs List.empty) xs :=
    list_elim append_nil_fam (refl List.empty)
        (fn (x : A) => fn (t : List A) => fn (ih : append_nil_fam t) =>
            ap (fn (tl : List A) => List.cons x tl) ih)
        xs

// ─── Removed, with the reason ────────────────────────────────────────────
//
// Each of these is a standard lemma this library SHOULD carry. None is written,
// because each needs a captured motive and would therefore be a hand proof
// masquerading as a checked one:
//
//   rev_rev       : rev (rev xs) = xs
//                   needs `rev (xs ++ ys) = rev ys ++ rev xs` (two variables),
//                   and that needs the captured family.
//   map_map       : map g (map f xs) = map (f . g) xs
//                   the family mentions `f` and `g`.
//   map_append    : map f (xs ++ ys) = map f xs ++ map f ys
//                   mentions `f` and `ys`.
//   len_append    : len (xs ++ ys) = len xs + len ys
//                   mentions `ys`. NOTE the prelude's `List.length` is an
//                   accumulating `I64` function, so even the checked
//                   ONE-variable `len (map f xs) = len xs` needs an `I64`
//                   arithmetic library this mote does not have -- a separate
//                   gap from the captured motive.
//   append_assoc  : already in `proofs/src/list.mo`, ALSO with a captured
//                   family -- so it is one of the proofs the hole covers. Do not
//                   "port" it here thinking it would be checked; it would not.
//
// Fix `elim-captured-motive-skips-arms.md` and every one of these becomes
// writable in the ordinary way. Until then, listing them is the honest record.

// ─── Presence pin ──────────────────────────────────────────────────────

#[test]
def test_data_list_elaborate : Bool := true
