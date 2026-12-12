/// Standard library: List operations and instances not covered in init/
///
/// Provides:
///   - Show class and instances (String, I64, Bool)
///   - Show (List A) instance — element-wise, uses runtime type dispatch
///   - Append (List A) instance
///   - BEq (List A) instance — full element-wise equality
///   - List.filter, List.sum
///   - list_show helper (explicit show function, for concrete call sites)

use lib::show {Show}

pub class Show A {
    def show : A -> String
}

// list_show helper for explicit show functions (concrete call-site bypass)
def list_show (show_elem : A -> String) (xs : List A) : String :=
    match xs {
        empty => "[]",
        cons a tail =>
            let body := show_body show_elem tail in
            "[" ++ show_elem a ++ body ++ "]",
        _ => "[]"
    }

def show_body (show_elem : A -> String) (xs : List A) : String :=
    match xs {
        empty => "",
        cons a tail =>
            let rest : String := show_body show_elem tail in
            ", " ++ show_elem a ++ rest,
        _ => ""
    }

// Element-wise Show (List A) - dispatches via runtime type inference
pub instance [Show A] Show (List A) {
    def show (xs : List A) : String :=
        list_show (fn a => Show.show a) xs
}

// Element-wise BEq (List A) - dispatches via runtime type inference
pub instance [BEq A] BEq (List A) {
    def beq (xs ys : List A) : Bool :=
        match xs {
            empty => match ys {
                empty => true,
                cons _ _ => false,
                _ => false
            },
            cons x x_tail => match ys {
                empty => false,
                cons y y_tail =>
                    (x == y) && (BEq.beq x_tail y_tail),
                _ => false
            },
            _ => false
        }
}
pub instance {A : Type} Append (List A) {
    def append (a b : List A) : List A := List.append a b
}

pub def List.filter {A : Type} (pred : A -> Bool) (xs : List A) : List A :=
    match xs {
        empty => List.empty,
        cons a tail =>
            if pred a
            then List.cons a (List.filter pred tail)
            else List.filter pred tail,
        _ => List.empty
    }

// TODO Fix instance resolution over constraint
// def List.contains [BEq A] {A : Type} (a : A) (xs : List A) : Bool :=
//     List.any (fn x => a == x) xs

pub def List.any {A : Type} (pred : A -> Bool) (xs : List A) : Bool :=
    match xs {
        empty => false,
        cons a tail =>
            if pred a
            then true
            else List.any pred tail,
        _ => false
    }

pub def List.all {A : Type} (pred : A -> Bool) (xs : List A) : Bool :=
    match xs {
        empty => true,
        cons a tail =>
            if pred a
            then List.all pred tail
            else false,
        _ => true
    }

def List.sum (xs : List I64) : I64 :=
    match xs {
        empty => 0,
        cons a tail => a + List.sum tail,
        _ => 0
    }

#[test]
def test_length : Bool :=
    [1, 2, 3, 4]
        |> List.length
        |> BEq.beq 4

#[test]
def test_sum : Bool :=
    [1, 2, 3, 4]
        |> List.sum
        |> BEq.beq 10

// TODO fix instance resolution, then use `|> List.contains "c"` here instead.
#[test]
def test_contains : Bool :=
    ["a", "b", "c"]
        |> List.any (fn a => a == "c")

#[test]
def test_not_contains : Bool :=
    ["a", "b", "c"]
        |> List.all (fn a => not (a == "d"))

// --- Generic combinators the compiler (lang/*.mo) re-rolled ad hoc ---
//
// Each takes its predicate/equality/ordering as an EXPLICIT function
// argument rather than a `[BEq A]`-style constraint. That is deliberate,
// not a style choice: `List.contains [BEq A]` above is commented out
// because constraint-based instance resolution doesn't dispatch reliably
// at runtime inside deeply-recursive self-hosted code paths (see this
// file's own TODO, and AGENTS.md "Known Type Checker Issues" #3). An
// explicit function value works today, everywhere.

/// First element satisfying `pred`, or `Option.none`.
/// Replaces ~20 hand-rolled `find_*` loops across `lang/`.
def List.find_by {A : Type} (pred : A -> Bool) (xs : List A) : Option A :=
    match xs {
        List.empty => Option.none,
        List.cons a tail =>
            if pred a then Option.some a else List.find_by pred tail,
        _ => Option.none
    }

/// Map + keep only the `some`s, in one pass.
/// Replaces `Toml.filter_some` and ~11 collect/filter defs in `lang/scope.mo`.
pub def List.filter_map {A : Type} {B : Type} (f : A -> Option B) (xs : List A) : List B :=
    match xs {
        List.empty => List.empty,
        List.cons a tail =>
            match f a {
                Option.some b => List.cons b (List.filter_map f tail),
                Option.none => List.filter_map f tail,
            },
        _ => List.empty
    }

/// Membership using an explicit equality function.
/// Replaces `id_member`/`ident_in_list`/`list_contains`/`str_list_contains`/...
///
/// `pub` because that "Replaces ..." list is the whole point of it and it
/// could not act on anything outside `std` while package-private:
/// `build/src/closure.mo` wants exactly this for its visited set, and
/// hand-rolling a fourth copy is the duplication this def exists to end.
pub def List.contains_by {A : Type} (eq : A -> A -> Bool) (target : A) (xs : List A) : Bool :=
    List.any (fn x => eq target x) xs

/// Join string pieces with a separator between them.
/// Replaces 28 hand-rolled `*_rest` joiner pairs across 9 `lang/` files.
pub def List.intercalate (sep : String) (xs : List String) : String :=
    match xs {
        List.empty => "",
        List.cons head tail => String.concat head (List.intercalate_rest sep tail),
        _ => ""
    }

def List.intercalate_rest (sep : String) (xs : List String) : String :=
    match xs {
        List.empty => "",
        List.cons head tail =>
            String.concat (String.concat sep head) (List.intercalate_rest sep tail),
        _ => ""
    }

/// Drop later duplicates, keeping the first occurrence (left-biased).
/// Replaces `union_ids`/`dedup_idents`/`dedup_funcs_by_name`.
pub def List.dedup_by {A : Type} (eq : A -> A -> Bool) (xs : List A) : List A :=
    // The predicate travels as a `Shared` wrapper for the same reason
    // `List.sort_by` does: `Shared A` is `Copy` regardless of `A`, and matching
    // it views the payload rather than duplicating a closure.
    List.dedup_by_go (Shared.of eq) xs (List.empty : List A)

/// `seen` is OWNED and threaded: the membership test reads it through a local
/// alias, then the element is consed onto it and the new list passed on.
def List.dedup_by_go {A : Type} (eq : Shared (A -> A -> Bool)) (xs : List A) (seen : List A) : List A :=
    match xs {
        List.empty => List.empty,
        // Both recursive calls below need an owner of `seen`, and a `List` has no
        // `Copy`; the alias is the single owner under its only name.
        List.cons a tail =>
            List.dedup_one eq a tail seen,
        _ => List.empty
    }

/// One element of `dedup_by_go`: test it against `seen`, then recurse.
#[terminating]
def List.dedup_one {A : Type} (eq : Shared (A -> A -> Bool)) (a : A) (tail : List A)
    (seen : List A) : List A :=
    let src := a in
    let f : A -> A -> Bool := match eq { of g => g } in
    let sh := seen in
    let dup : Bool := List.contains_by f src sh in
    List.dedup_decide eq dup tail sh src

/// The branch of `dedup_one`; `dup` is already decided and `src` is the owner.
#[terminating]
def List.dedup_decide {A : Type} (eq : Shared (A -> A -> Bool)) (dup : Bool)
    (tail : List A) (seen : List A) (src : A) : List A :=
    if dup
    then List.dedup_by_go eq tail seen
    else
        // Both the cons and the re-seed of `seen` name `src`, so each gets an
        // owner from `Clone`.
        match Clone.clone src {
            Pair.pair kept carried =>
                List.cons kept (List.dedup_by_go eq tail (List.cons carried seen)),
        }

#[test]
def test_find_by_found : Bool :=
    match List.find_by (fn x => I64.beq x 3) [1, 2, 3, 4] {
        Option.some v => I64.beq v 3,
        Option.none => false,
    }

#[test]
def test_find_by_missing : Bool :=
    match List.find_by (fn x => I64.beq x 9) [1, 2, 3] {
        Option.some _ => false,
        Option.none => true,
    }

#[test]
def test_filter_map : Bool :=
    List.filter_map (fn x => if I64.gt x 2 then Option.some x else Option.none) [1, 2, 3, 4]
        |> List.sum
        |> BEq.beq 7

#[test]
def test_contains_by : Bool :=
    List.contains_by String.beq "c" ["a", "b", "c"]

#[test]
def test_not_contains_by : Bool :=
    not (List.contains_by String.beq "d" ["a", "b", "c"])

#[test]
def test_intercalate : Bool :=
    String.beq (List.intercalate ", " ["a", "b", "c"]) "a, b, c"

#[test]
def test_intercalate_single : Bool :=
    String.beq (List.intercalate ", " ["a"]) "a"

#[test]
def test_intercalate_empty : Bool :=
    String.beq (List.intercalate ", " []) ""

#[test]
def test_dedup_by : Bool :=
    String.beq (List.intercalate "," (List.dedup_by String.beq ["a", "b", "a", "c", "b"])) "a,b,c"

/// Stable merge sort with an explicit `lt` comparator, O(n log n). Stable:
/// equal elements keep their relative order. The comparator is explicit for
/// the same reason `contains_by`/`dedup_by` take one -- class-based dispatch
/// is runtime-only and unreliable inside recursive self-hosted code.
#[partial]
pub def List.sort_by {A : Type} (lt : A -> A -> Bool) (xs : List A) : List A :=
    // The comparator travels as a `Shared` WRAPPER. `Shared A` is `Copy`
    // regardless of `A`, which is exactly what a merge sort needs: two recursive
    // halves both carry the comparator, and a bare function type has no `Copy`.
    // The wrapper is sound here because `Shared.get` no longer exists -- matching
    // it yields a VIEW of the payload, so no closure is ever duplicated.
    List.sort_by_go (Shared.of lt) xs

#[partial]
def List.sort_by_go {A : Type} (lt : Shared (A -> A -> Bool)) (xs : List A) : List A :=
    match xs {
        List.empty => List.empty,
        List.cons x rest =>
            match rest {
                List.empty => List.cons x List.empty,
                List.cons y rest2 =>
                    match List.split_halves x y rest2 {
                        Pair.pair left right =>
                            List.merge_by lt (List.sort_by_go lt left) (List.sort_by_go lt right),
                    },
            },
    }

/// Alternate elements onto two accumulators, then reverse each into source
/// order: no length pass, and every element is consumed exactly once.
def List.split_halves {A : Type} (x : A) (y : A) (rest : List A) : Pair (List A) (List A) :=
    List.split_halves_go rest (List.cons y List.empty) (List.cons x List.empty)

#[partial]
def List.split_halves_go {A : Type} (rest : List A) (right : List A) (left : List A) : Pair (List A) (List A) :=
    match rest {
        List.empty => Pair.pair (List.reverse left) (List.reverse right),
        List.cons a rest1 =>
            match rest1 {
                List.empty => Pair.pair (List.reverse (List.cons a left)) (List.reverse right),
                List.cons b rest2 => List.split_halves_go rest2 (List.cons b right) (List.cons a left),
            },
    }

/// Merge two sorted lists; a tie keeps the LEFT element first (stability).
#[partial]
def List.merge_by {A : Type} (lt : Shared (A -> A -> Bool)) (left : List A) (right : List A) : List A :=
    // Bind the callee to a local: a local used as the callee is the shape the
    // self-hosted backend compiles, and matching the wrapper VIEWS the payload.
    let f : A -> A -> Bool := match lt { of g => g } in
    match left {
        List.empty => right,
        List.cons x xs =>
            match right {
                List.empty => List.cons x xs,
                List.cons y ys =>
                    let sx := x in
                    let sy := y in
                    if f (sy) (sx)
                    then List.cons (sy) (List.merge_by lt (List.cons (sx) xs) ys)
                    else List.cons (sx) (List.merge_by lt xs (List.cons (sy) ys)),
            },
    }

#[test]
def test_sort_by_empty : Bool :=
    List.is_empty (List.sort_by String.lt ([] : List String))

#[test]
def test_sort_by_single : Bool :=
    String.beq (List.intercalate "," (List.sort_by String.lt ["b"])) "b"

#[test]
def test_sort_by_orders : Bool :=
    String.beq (List.intercalate "," (List.sort_by String.lt ["b", "c", "a"])) "a,b,c"

#[test]
def test_sort_by_keeps_duplicates : Bool :=
    String.beq (List.intercalate "," (List.sort_by String.lt ["b", "a", "b"])) "a,b,b"

#[test]
def test_sort_by_already_sorted : Bool :=
    String.beq (List.intercalate "," (List.sort_by String.lt ["a", "b", "c"])) "a,b,c"

/// Equal keys keep their input order: "a" before "A", "B" before "b".
#[test]
def test_sort_by_is_stable : Bool :=
    let ci : String -> String -> Bool :=
        fn (a : String) (b : String) => String.lt (String.to_lowercase a) (String.to_lowercase b) in
    String.beq (List.intercalate "," (List.sort_by ci ["a", "B", "A", "b"])) "a,A,B,b"

#[partial]
def descending_text (n : I64) : List String :=
    if I64.lt n 1 then List.empty else List.cons (I64.to_string n) (descending_text (n - 1))

/// `(length, ascending?)` in one pass, so the test needs only one use of the
/// (affine) sorted list.
#[partial]
def sorted_count (xs : List String) (prev : Option String) (n : I64) : Pair I64 Bool :=
    match xs {
        List.empty => Pair.pair n true,
        List.cons a rest =>
            let ok : Bool := match prev {
                Option.some p => Bool.not (String.lt a p),
                Option.none => true,
            } in
            match sorted_count rest (Option.some a) (n + 1) {
                Pair.pair m good => Pair.pair m (Bool.and ok good),
            },
    }

/// A worst-case input for the old insertion sort: strictly descending.
#[test]
def test_sort_by_large_descending : Bool :=
    match sorted_count (List.sort_by String.lt (descending_text 1024)) Option.none 0 {
        Pair.pair n good => Bool.and (I64.beq n 1024) good,
    }
