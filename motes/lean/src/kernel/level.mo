/// Universe levels: Lean's `Level`.
///
/// A level is a universe parameter (`level_param`), a numeral
/// (`level_zero`/`level_succ`), or a `max`/`imax` over two levels.
/// `imax l1 l2` is `0` when `l2` is `0` and `max l1 l2` otherwise -- the
/// impredicative max that makes `Prop` a `Sort`, since `imax 0 l` is `l`
/// rather than `max 0 l`.
///
/// ## Why a level is not a number
///
/// `u + 1` and `v + 1` are distinct levels even when nothing says `u ≠ v`,
/// and `max u v` has no numeral value. So every operation here works on the
/// REPRESENTATION; only the level identities below simplify anything, and no
/// operation ever instantiates a parameter.
///
/// ## Normalization
///
/// `Level.norm` produces a canonical form:
///
///   * `max` is flattened (the input nests it right), `zero` is dropped, the
///     remaining arguments are sorted by `Level.compare` and deduplicated.
///     `max` is associative, commutative and idempotent, so argument order
///     carries no information -- and `Sort` conversion compares levels
///     structurally, so it needs a normal form to compare.
///   * `imax l 0` is `0`; `imax 0 l` and `imax l l` are `l`.
///   * `succ` is pushed through `max` (`succ (max a b)` is `max (succ a)
///     (succ b)`) so no `max` sits under a `succ`.
///
/// `Level.norm` is idempotent, which is what makes it safe to run before an
/// equality test.
///
/// ## Cumulativity, and where it is NOT used
///
/// `Level.leq` is the cumulative-hierarchy order, and it is deliberately
/// SOUND-ONLY: it answers `true` only when `u ≤ v` follows from the level
/// identities plus "a numeral is below every parameter". It never claims
/// `5 ≤ max u v`, because parameters range over all levels including `0` and
/// that is not provable.
///
/// The one caller is `infer`'s `Sort` rule. The CONVERSION check does NOT use
/// it: `is_def_eq` compares `Sort` arguments for exact equality
/// (`Level.is_equiv`), because putting cumulativity into conversion would make
/// `Prop ≡ Type u` and let a proof of a `Prop` inhabit a `Type`.
///
/// Depends on nothing but the prelude.
use lib::kernel::ordering {Ordering}
use lib::kernel::name {Name}
use std::list {}

/// A universe level.
pub type Level {
    /// `Level.zero`, the level of `Prop`.
    level_zero,
    /// `Level.succ l`. Kept unary: `u + 1` with a SYMBOLIC `u` has no numeral
    /// form, so numerals are `level_succ^n level_zero`.
    level_succ (l : Level),
    /// `Level.max l1 l2`, the predicative maximum used in `Type`.
    level_max (l1 : Level) (l2 : Level),
    /// `Level.imax l1 l2`: `0` when `l2` is `0`, else `max l1 l2`. This is
    /// the sort of a `Π`: `(x : Sort u) → Sort v` lives in `Sort (imax u v)`.
    level_imax (l1 : Level) (l2 : Level),
    /// A universe parameter `u`, universally quantified over by the
    /// declaration that introduces it.
    level_param (name : String),
}

/// Levels are immutable trees whose only leaf is a `String`, so a duplicate
/// is the same tree. Hand-written rather than `#[derive Copy]` for the reason
/// `init/src/meta.mo`'s `Copy Expr` gives: the derive cannot handle a
/// recursive field.
pub instance Copy Level {
    def copy (l : Level) : Pair Level Level := Pair.pair l l
}

// ─── Constructors and queries ────────────────────────────────────────

pub def Level.zero : Level := level_zero
pub def Level.one : Level := level_succ level_zero
pub def Level.param (name : String) : Level := level_param name

pub def Level.is_zero (l : Level) : Bool :=
    match l {
        level_zero => true,
        _ => false,
    }

/// `some n` when `l` is the numeral `n` (`level_succ^n level_zero`), else
/// `none`. The walk is bounded so a pathological chain cannot spin, and a
/// symbolic head (`param`/`max`/`imax`) stops it immediately.
pub def Level.to_numeral (l : Level) : Option I64 :=
    Level.numeral_go l 0i64

def Level.numeral_go (l : Level) (n : I64) : Option I64 :=
    match l {
        level_zero => Option.some n,
        level_succ inner =>
            if I64.gt n 1000000i64
            then Option.none
            else Level.numeral_go inner (I64.add n 1i64),
        _ => Option.none,
    }

// ─── Structural equality ─────────────────────────────────────────────

/// Structural equality, with no normalization. Callers pass levels
/// through `Level.norm` first; after normalization, tree equality IS level
/// equality.
#[partial]
pub def Level.beq (a b : Level) : Bool :=
    match a {
        level_zero =>
            match b {
                level_zero => true,
                _ => false,
            },
        level_succ la =>
            match b {
                level_succ lb => Level.beq la lb,
                _ => false,
            },
        level_max la1 la2 =>
            match b {
                level_max lb1 lb2 => Level.beq la1 lb1 && Level.beq la2 lb2,
                _ => false,
            },
        level_imax la1 la2 =>
            match b {
                level_imax lb1 lb2 => Level.beq la1 lb1 && Level.beq la2 lb2,
                _ => false,
            },
        level_param na =>
            match b {
                level_param nb => String.beq na nb,
                _ => false,
            },
    }

/// Level equivalence: normalize, then compare structurally. This -- NOT
/// `Level.leq` -- is what `is_def_eq` uses on `Sort`.
pub def Level.is_equiv (a b : Level) : Bool :=
    Level.beq (Level.norm a) (Level.norm b)

/// A canonical total order, used to sort `max` arguments so normalization has
/// a unique result.
///
/// One function with the helpers INLINED, deliberately: `#[partial]` is a
/// promise that the recursion is real, and the style ratchet (`RATCHETED` in
/// `scripts/style_metrics.py`) counts an attributed definition whose body does
/// not name itself. Splitting the rank dispatch and the lexicographic pair
/// comparison into `compare_same_rank`/`lex2` helpers made three attributes of
/// which only one was earned; inlining leaves exactly one, and its body calls
/// itself.
///
/// The rank puts numerals first, then parameters, then `max`, then `imax`.
#[partial]
pub def Level.compare (a b : Level) : Ordering :=
    if I64.lt (Level.rank a) (Level.rank b)
    then ordering_lt
    else if I64.gt (Level.rank a) (Level.rank b)
    then ordering_gt
    else
        match a {
            level_succ la =>
                match b {
                    level_succ lb => Level.compare la lb,
                    _ => ordering_eq,
                },
            level_param na =>
                match b {
                    level_param nb =>
                        if String.beq na nb
                        then ordering_eq
                        else if String.lt na nb
                        then ordering_lt
                        else ordering_gt,
                    _ => ordering_eq,
                },
            level_max la1 la2 =>
                match b {
                    level_max lb1 lb2 =>
                        match Level.compare la1 lb1 {
                            ordering_eq => Level.compare la2 lb2,
                            ordering_lt => ordering_lt,
                            ordering_gt => ordering_gt,
                        },
                    _ => ordering_eq,
                },
            level_imax la1 la2 =>
                match b {
                    level_imax lb1 lb2 =>
                        match Level.compare la1 lb1 {
                            ordering_eq => Level.compare la2 lb2,
                            ordering_lt => ordering_lt,
                            ordering_gt => ordering_gt,
                        },
                    _ => ordering_eq,
                },
            level_zero => ordering_eq,
        }

/// The constructor's rank, for `Level.compare`'s first step.
def Level.rank (l : Level) : I64 :=
    match l {
        level_zero => 0i64,
        level_succ _ => 1i64,
        level_param _ => 2i64,
        level_max _ _ => 3i64,
        level_imax _ _ => 4i64,
    }

// ─── Normalization ───────────────────────────────────────────────────

/// Normalize a level to the canonical form in this module's header.
///
/// `#[partial]` because every arm delegates to a helper that recurses: the
/// termination checker cannot see the recursion through `Level.norm_succ`,
/// `Level.norm_max` and `Level.norm_imax`, all of which call back here.
#[partial]
pub def Level.norm (l : Level) : Level :=
    match l {
        level_zero => level_zero,
        level_succ inner => Level.norm_succ (Level.norm inner),
        level_max a b => Level.norm_max (Level.norm a) (Level.norm b),
        level_imax a b => Level.norm_imax (Level.norm a) (Level.norm b),
        level_param name => level_param name,
    }

/// `succ` over a normalized level, pushing through `max` so a `max` never
/// sits under a `succ`.
def Level.norm_succ (l : Level) : Level :=
    match l {
        level_max a b => Level.norm_max (level_succ a) (level_succ b),
        level_imax a b => level_imax (level_succ a) (Level.norm_succ b),
        _ => level_succ l,
    }

/// `max` over two normalized levels, with the identities Lean's normalizer
/// applies: `max a 0 = a`, `max a a = a`, and `max (succ a) (succ b) =
/// succ (max a b)` -- the last one being what makes `max (n+1) n` collapse to
/// `n+1` rather than staying a two-element `max`.
///
/// The `succ` rule is not cosmetic. Without it `max (0+1) ((0+1)+1)` and
/// `((0+1)+1)` are different normal forms, so two levels that ARE equal compare
/// unequal -- and a level differential against Lean's `Level.isEquiv` reports
/// exactly that pair, twenty times over, before the rule is added.
#[terminating]
def Level.norm_max (a : Level) (b : Level) : Level :=
    match a {
        level_zero => b,
        _ =>
            match b {
                level_zero => a,
                _ =>
                    match Level.absorb_max a b {
                        Option.some r => r,
                        Option.none => Level.norm_max_pair a b,
                    },
            },
    }

/// `max a b` when one side SUBSUMES the other: `max u (max 1 u) = max 1 u`.
///
/// Measured against Lean's own `Level.isEquiv`, not guessed: `max u (max 1 u)`,
/// `max u (max u 1)` and `max u u` are all equivalent to `max 1 u`/`u`. This is
/// what makes `Init`'s declaration 116 check, because the `imax` rule turns `max 1
/// u` into a plain `max` and the result then has `u` nested inside it.
///
/// The general rule is subsumption: a `max` absorbs a member that also appears
/// inside its other branch. Handled here for the two shapes that occur -- a
/// repeated head (`max u u`) and a head appearing in the right branch's `max`
/// (`max u (max 1 u)`). Anything else falls through to the sorted form.
def Level.absorb_max (a : Level) (b : Level) : Option Level :=
    match Level.beq a b {
        true => Option.some a,
        false =>
            match b {
                level_max c d =>
                    match Level.beq a c {
                        true => Option.some b,
                        false =>
                            match Level.beq a d {
                                true => Option.some b,
                                false => Level.absorb_max_direct a b,
                            },
                    },
                _ => Level.absorb_max_direct a b,
            },
    }

/// `max a b` where `b` contains `a` as a non-max member: `a` is redundant.
def Level.absorb_max_direct (a : Level) (b : Level) : Option Level :=
    match b {
        level_max _ _ =>
            match Level.contains_level a b {
                true => Option.some b,
                false => Option.none,
            },
        _ => Level.absorb_numeral a b,
    }

/// Numeral absorption for `max a b`: whichever numeral is larger, if both are numerals.
///
/// `max 1 2 = 2` in one direction and `max 2 1 = 2` in the other, because `max` keeps
/// the larger. The differential corpus caught the first direction the moment the old
/// common-succ FACTORING was removed (Lean does not factor, so removing it was right);
/// the second direction is what `conv_tests::imax_two_of_a_successor` and
/// `imax_three_of_two_successors` pin, and the old factoring had been covering it by
/// accident. Lean's `normalize` agrees with both (`imax 2 1 = 2`, `isEquiv 2` true).
///
/// `none` unless BOTH sides are numerals, so a symbolic comparison is never made true
/// by this path.
def Level.absorb_numeral (a : Level) (b : Level) : Option Level :=
    match Level.numeral_le a b {
        true => Option.some b,
        false =>
            match Level.numeral_le b a {
                true => Option.some a,
                false => Level.absorb_numeral_by_succ a b,
            },
    }

/// A `succ` level swallows any NUMERAL: `max (u+1) 1 = u+1`.
///
/// Sound with symbolic `u` because `succ x` is positive whatever `x` is, so any numeral
/// `n >= 1` is at most it. Lean agrees: `max (u+1) 1` normalizes to `u+1` and is
/// `isEquiv` to it. Only the NUMERAL side is dropped -- when neither side is a numeral
/// this declines, so no comparison between symbolic levels is invented.
def Level.absorb_numeral_by_succ (a : Level) (b : Level) : Option Level :=
    match Level.is_succ a {
        true =>
            match Level.is_numeral b {
                true => Option.some a,
                false => Level.absorb_numeral_by_succ_b a b,
            },
        false => Level.absorb_numeral_by_succ_b a b,
    }

def Level.absorb_numeral_by_succ_b (a : Level) (b : Level) : Option Level :=
    match Level.is_succ b {
        true =>
            match Level.is_numeral a {
                true => Option.some b,
                false => Option.none,
            },
        false => Option.none,
    }

/// Is this level a `succ` (possibly under `max`/`imax`)? Only the syntactic certainty.
def Level.is_succ (l : Level) : Bool :=
    match l {
        level_succ _ => true,
        _ => false,
    }

/// Is this level a numeral with value >= 1?
def Level.is_numeral (l : Level) : Bool :=
    match Level.numeral_value l {
        Option.none => false,
        Option.some n => I64.gt n 0i64,
    }

/// `a <= b` when BOTH are numeral chains (`succ`-towers of `zero`).
///
/// `false` as soon as either side is not a numeral, so this can only ADD absorption
/// where arithmetic justifies it -- it cannot make a symbolic comparison wrongly true.
def Level.numeral_le (a : Level) (b : Level) : Bool :=
    match Level.numeral_value a {
        Option.none => false,
        Option.some na =>
            match Level.numeral_value b {
                Option.none => false,
                Option.some nb => Bool.not (I64.gt na nb),
            },
    }

/// How many `succ`s wrap `zero`, or `none` if this is not a numeral.
#[terminating]
pub def Level.numeral_value (l : Level) : Option I64 :=
    Level.numeral_go l 0i64

#[terminating]
def Level.numeral_go (l : Level) (acc : I64) : Option I64 :=
    match l {
        level_zero => Option.some acc,
        level_succ inner => Level.numeral_go inner (I64.add acc 1i64),
        _ => Option.none,
    }

/// Does `needle` occur anywhere in `l`?
pub def Level.contains_level (needle : Level) (l : Level) : Bool :=
    match l {
        level_zero => Level.beq needle level_zero,
        level_succ inner => if Level.beq needle l then true else Level.contains_level needle inner,
        level_max x y => if Level.beq needle l then true else (if Level.contains_level needle x then true else Level.contains_level needle y),
        level_imax x y => if Level.beq needle l then true else (if Level.contains_level needle x then true else Level.contains_level needle y),
        level_param _ => Level.beq needle l,
    }

/// `max` after absorption has declined.
#[terminating]
/// `max a b` with no identity applicable: flatten, sort, dedup, refold.
///
/// This does NOT factor a common `succ` out (`max (succ a) (succ b) = succ (max a b)`).
/// That identity is mathematically true, and it used to live here, but Lean's
/// `Level.normalize` does NOT apply it and the two normal forms then disagree. Measured
/// against Lean, which is what decides:
///
///     max (u+2) (u_1+1)   Lean: max (u+2) (u_1+1)   (factoring would give max (u+1) u_1 + 1)
///     max (u+1) (u+2)     Lean: u+2                (absorption, handled by `absorb_max`)
///
/// So the factoring made `imax (u+2) (u_1+1)` render as `max (u+1) u_1 + 1` -- the same
/// universe, written in a form Lean never produces -- and `Level.is_equiv`, which is
/// `beq` on normal forms, then rejected a declaration Lean accepts. That was `Init`'s
/// declaration 1181 (`Lean.Grind.Semiring.noConfusionType.withCtorType`), whose declared
/// type Lean reports verbatim as `Sort.{max (succ (succ u)) (succ u_1)}`.
///
/// Absorption still collapses the cases that must collapse, because `absorb_max` runs
/// BEFORE this and sees `max (succ u) (succ (succ u))` as `succ u` contained in
/// `succ (succ u)`.
def Level.norm_max_pair (a : Level) (b : Level) : Level :=
    Level.max_by_rank a b

/// The fallback when no identity applies: both sides FLATTENED into one sorted,
/// duplicate-free list and re-folded.
///
/// Flattening is the associativity of `max`, and without it `max (max 1 u) v` and
/// `max u (max 1 v)` -- the same level, since `max` is associative, commutative and
/// idempotent -- came out as two different normal forms. Measured against Lean's own
/// `Level.isEquiv`, which says they are equivalent, while we answered "not equal";
/// that is what rejected `Init`'s `DecidableRel` with `expected Sort max max (0 + 1)
/// u v = Sort max u max (0 + 1) v`.
///
/// A self-consistent normalizer cannot detect this, which is why the answer has to
/// come from Lean: the generated differential corpus happened not to contain the
/// shape (both sides nested with DIFFERENT members), so 2000 cases passed while this
/// pair still disagreed.
def Level.max_by_rank (a : Level) (b : Level) : Level :=
    Level.rebuild_max (Level.drop_subsumed
        (Level.insert_all (Level.flatten_max a) (Level.flatten_max b)))

/// Remove every member that another member subsumes: `max (u+2) (max (u+1) (u_1+1))` is
/// `max (u+2) (u_1+1)` because `u+1` is reachable inside `u+2`.
///
/// Lean does this after flattening, and `isEquiv` says the two forms above ARE equal
/// (`a.normalize = b.normalize = max (u+2) (u_1+1)`), so a kernel whose normal form keeps
/// the redundant member rejects `Init`'s declaration 1181 with
/// `expected Sort max ((u+1)+1) (u_1+1) = Sort max ((u+1)+1) max (u+1) (u_1+1)`.
///
/// Subsumption is `Level.contains_level` -- membership in the `max`/`imax`/`succ` tree --
/// NOT a numeric comparison, so a symbolic member is only dropped when it literally
/// occurs inside another, which is the one case that is certainly safe.
#[terminating]
def Level.drop_subsumed (members : List Level) : List Level :=
    Level.drop_subsumed_against members members

/// Drop every member that some OTHER member of `all` subsumes.
///
/// `against` is the whole member list, not just the tail: after sorting, `u+1` sorts
/// AFTER `u+2`, so checking only the tail missed `u+2` and `max (u+2) (max (u+1) (u_1+1))`
/// stayed unreduced. Measured -- the arena kept rejecting declaration 1181 with the
/// redundant member still present while the harness reported agreement, because the
/// harness pair used a different member order.
#[terminating]
def Level.drop_subsumed_against (members : List Level) (all : List Level) : List Level :=
    match members {
        List.empty => List.empty,
        List.cons m rest =>
            match Level.member_subsumed_elsewhere m all rest {
                true => Level.drop_subsumed_against rest all,
                false => List.cons m (Level.drop_subsumed_against rest all),
            },
    }

/// Is `m` contained in any member of `all` other than the occurrence `skip`?
#[terminating]
def Level.member_subsumed_elsewhere (m : Level) (all : List Level) (skip : List Level) : Bool :=
    match all {
        List.empty => false,
        List.cons o rest =>
            match Level.contains_level m o {
                true =>
                    // `o` may BE `m`; skip exactly one such occurrence so a member does
                    // not subsume itself.
                    match Level.beq m o {
                        true => Level.member_subsumed_skip_one m rest,
                        false => true,
                    },
                false => Level.member_subsumed_elsewhere m rest skip,
            },
    }

/// Is `m` contained in a LATER member, ignoring the first occurrence of `m` itself.
#[terminating]
def Level.member_subsumed_skip_one (m : Level) (all : List Level) : Bool :=
    match all {
        List.empty => false,
        List.cons o rest =>
            match Level.contains_level m o {
                true =>
                    match Level.beq m o {
                        true => Level.member_subsumed_skip_one m rest,
                        false => true,
                    },
                false => Level.member_subsumed_skip_one m rest,
            },
    }

/// Is `m` contained in some other member?
#[terminating]
def Level.member_subsumed (m : Level) (others : List Level) : Bool :=
    match others {
        List.empty => false,
        List.cons o rest =>
            match Level.contains_level m o {
                true => true,
                false => Level.member_subsumed m rest,
            },
    }

/// The members of a `max` tree, as a list. A non-`max` level is its own member.
#[terminating]
def Level.flatten_max (l : Level) : List Level :=
    match l {
        level_max x y =>
            Level.append_levels (Level.flatten_max x) (Level.flatten_max y),
        _ => List.cons l List.empty,
    }

/// Append two member lists.
#[terminating]
def Level.append_levels (xs : List Level) (ys : List Level) : List Level :=
    match xs {
        List.empty => ys,
        List.cons x rest => List.cons x (Level.append_levels rest ys),
    }

/// Insert every member of `ys` into the sorted, duplicate-free `xs`.
#[terminating]
def Level.insert_all (xs : List Level) (ys : List Level) : List Level :=
    match ys {
        List.empty => xs,
        List.cons y rest => Level.insert_all (Level.insert_sorted y xs) rest,
    }

/// `imax l1 l2`: `0` when `l2` is `0`, else `max l1 l2` with the identities
/// `imax 0 l = l` and `imax l l = l` applied.
///
/// When neither identity applies the result stays an `imax` over the NORMALIZED
/// components. It must NOT become a plain `max`: `imax u 0` is `0` while
/// `max u 0` is `u`, so rewriting the former to the latter erases the case split
/// and makes two levels that differ compare EQUAL -- the unsound direction. An
/// earlier version did exactly that. A level differential against Lean's own
/// `Level.isEquiv` found it: `max u (imax u 0)` and `u` were reported equal when
/// Lean says they are not, and the same missing identity made `max u u + 1` and
/// `u + 1` disagree.
///
/// The arguments are already normalized -- every caller (`Level.norm`, the
/// `max`/`imax` substitution rules) normalizes before calling -- so this does not
/// recurse into `Level.norm`; doing so is not structurally provable and buys
/// nothing.
def Level.norm_imax (a : Level) (b : Level) : Level :=
    match b {
        level_zero => level_zero,
        _ =>
            match a {
                level_zero => b,
                _ =>
                    if Level.beq a b
                    then a
                    else Level.norm_imax_nonzero a b,
            },
    }

/// `imax a b` where `b` is known not to be `level_zero`.
///
/// The one rule that matters and was missing: when `b` is `max 1 c` (or any
/// `max` whose left branch is a positive numeral) it can never be `0`, so
/// `imax a b` is a PLAIN `max a b`. Lean agrees -- `Level.isEquiv (imax u (max 1
/// u)) (max 1 u)` is true, and measured, not guessed; two of this normalizer's
/// earlier `imax` rules were wrong in the direction that makes unequal levels
/// compare EQUAL, so every rule here is checked against Lean's own `isEquiv`.
///
/// Without it `Init`'s declaration 116 is rejected with `expected Sort (max 1 u) =
/// Sort (imax u (max 1 u))` -- two universes that differ only by an `imax` that
/// provably cannot hit zero.
def Level.norm_imax_nonzero (a : Level) (b : Level) : Level :=
    match Level.is_positive b {
        true => Level.norm_max a b,
        false => Level.imax_by_rank a b,
    }

/// Can this level provably never be `level_zero`?
///
/// Only the shapes that are syntactically certain: a `succ`, and a `max` with a
/// positive left branch (a `max` is positive when EITHER side is). Parametric
/// levels are NOT positive -- `u` may be `0`.
pub def Level.is_positive (l : Level) : Bool :=
    match l {
        level_zero => false,
        level_succ _ => true,
        level_max a b => if Level.is_positive a then true else Level.is_positive b,
        level_imax a b => if Level.is_positive b then true else Level.is_positive a,
        level_param _ => false,
    }

/// `imax` when the nullary identities (`imax _ 0 = 0`, `imax 0 _ = _`) and
/// `imax a a = a` do not apply.
///
/// Every rule here is MEASURED from Lean's `Level.normalize`, not assumed:
///
///     imax (succ 0) b              -> normalize b      (imax 1 b = b)
///     imax 2 (succ 0)              -> 2
///     imax 3 (succ (succ 0))       -> 3
///     imax u (succ v)              -> (max u (succ v))
///     imax 2 (succ (succ 0))       -> UNCHANGED        (a > 1, b not a succ)
///
/// So the second rule is `imax a (succ b) = max a (succ b)` -- a plain `max`,
/// with NO `succ` pushed outside. The "textbook" `imax a (succ b) = succ (max a b)`
/// is wrong, and wrong in the UNSOUND direction: it lowers the result by one
/// `succ`, and the level differential reported the consequence as "lean says no,
/// we say yes". Likewise `imax (succ a) b = max a b` holds only for `a = 0`; for
/// `a > 1` with a non-`succ` `b`, Lean leaves the `imax` alone.
///
/// `b` arrives already normalized (every caller normalizes first), so the `a = 1`
/// arm can return it unchanged.
def Level.imax_by_rank (a : Level) (b : Level) : Level :=
    match a {
        level_succ x =>
            match x {
                level_zero => b,
                _ => Level.imax_right a b,
            },
        _ => Level.imax_right a b,
    }

/// The `a >= 2` half: a `max` when `b` is a successor, else the `imax` stands.
def Level.imax_right (a : Level) (b : Level) : Level :=
    match b {
        level_succ _ => Level.norm_max a b,
        _ => level_imax a b,
    }

/// Insert `x` into a sorted list, keeping one copy when it is already there.
///
/// Two constraints shape this function, and the spelling is the only one that
/// satisfies both:
///
///   * `List` has NO `Copy` instance, so the affine rule counts every
///     occurrence of `xs`. Naming `xs` again inside an arm (to append a
///     suffix, or to return it unchanged) is a second use and a diagnostic --
///     so each arm REBUILDS from the pattern's own binders instead.
///   * Every recursive call is on `rest`, an immediate subterm, so the
///     termination checker needs no annotation and the walk is ordinary
///     structural recursion.
///
/// `ordering_eq` keeps ONE copy (`x`), which is what makes the result
/// duplicate-free without a separate membership pass.
pub def Level.insert_sorted (x : Level) (xs : List Level) : List Level :=
    match xs {
        List.empty => List.cons x List.empty,
        List.cons y rest =>
            match Level.compare x y {
                ordering_lt => List.cons x (List.cons y rest),
                ordering_gt => List.cons y (Level.insert_sorted x rest),
                ordering_eq => List.cons x rest,
            },
    }

/// Fold a sorted list back into the right-nested `max` shape the rest of this
/// file uses.
///
/// The one-element case is a nested `match` rather than a `List.cons x
/// List.empty` pattern: Monad rejects a constructor pattern nested inside
/// another (`plans/implementations/nested-match-patterns.md`), and matching
/// the already-bound `rest` is the supported spelling. Recursion is on `rest`,
/// so no `#[partial]` is needed.
def Level.rebuild_max (xs : List Level) : Level :=
    match xs {
        List.empty => level_zero,
        List.cons first rest =>
            match rest {
                List.empty => first,
                _ => level_max first (Level.rebuild_max rest),
            },
    }

// ─── Instantiation ───────────────────────────────────────────────────

/// Replace a level's PARAMETERS by the supplied levels.
///
/// `params[i]` is replaced by `levels[i]`. A parameter with no supplied level
/// (a count mismatch, which the codec's declaration check reports) stays as it
/// is rather than becoming `zero`: a missing universe must not silently become
/// the impredicative one.
#[partial]
pub def Level.subst_params (params : List Name) (levels : List Level) (l : Level) : Level :=
    match l {
        level_zero => level_zero,
        level_succ inner => level_succ (Level.subst_params params levels inner),
        level_max a b =>
            Level.norm_max
                (Level.subst_params params levels a)
                (Level.subst_params params levels b),
        level_imax a b =>
            Level.norm_imax
                (Level.subst_params params levels a)
                (Level.subst_params params levels b),
        level_param name =>
            match Level.lookup_subst params levels 0i64 name {
                Option.some found => found,
                Option.none => level_param name,
            },
    }

/// Find `name` in `params` and return the level at the same position.
#[terminating]
def Level.lookup_subst (params : List Name) (levels : List Level) (i : I64) (name : String) : Option Level :=
    Level.lookup_subst_go params levels levels i name

/// The walk. `params` is consumed by the recursion alone: the found case returns
/// from `levels`, not from `params`, so no branch needs the list twice -- which
/// is what keeps this free of a `Clone` on a `List Name`, where `Clone` has no
/// instance.
#[terminating]
def Level.lookup_subst_go (params : List Name) (levels : List Level) (levels2 : List Level) (i : I64) (name : String) :
    Option Level :=
    match List.get i params {
        Option.none => Option.none,
        Option.some p =>
            match Name.beq_str name p {
                true => List.get i levels,
                false => Level.lookup_subst_go params levels2 levels2 (I64.add i 1i64) name,
            },
    }

/// A level from a bare atom: `0` is `zero`, all digits is that numeral, and
/// anything else is a universe PARAMETER. Total on any non-empty atom, because
/// a parameter name is an arbitrary string.
pub def Level.from_atom (t : String) : Option Level :=
    match String.get t 0i64 {
        Option.none => Option.none,
        Option.some _ =>
            match Level.parse_digits t 0i64 0i64 {
                Option.some n => Option.some (Level.of_numeral n),
                Option.none => Option.some (level_param t),
            },
    }

/// The numeral `n` as `succ^n zero`. Bounded so a pathological atom cannot
/// build an enormous level.
pub def Level.of_numeral (n : I64) : Level :=
    Level.of_numeral_go n level_zero

#[terminating]
def Level.of_numeral_go (n : I64) (acc : Level) : Level :=
    match I64.gt n 0i64 {
        true => Level.of_numeral_go (I64.sub n 1i64) (level_succ acc),
        false => acc,
    }

/// All the digits of `t` from `i`, or `none` if any byte is not a digit. A
/// parameter name like `u` fails here, which is how `from_atom` tells them
/// apart.
#[terminating]
def Level.parse_digits (t : String) (i : I64) (acc : I64) : Option I64 :=
    match String.get t i {
        Option.none => Option.some acc,
        Option.some b =>
            let d : I64 := I64.sub (U8.to_i64 b) 48i64 in
            match I64.lt d 0i64 {
                true => Option.none,
                false =>
                    match I64.gt d 9i64 {
                        true => Option.none,
                        false => Level.parse_digits t (I64.add i 1i64) (I64.add (I64.mul acc 10i64) d),
                    },
            },
    }

/// `imax u v`, normalized -- the sort of a `Π`. Public because `infer`'s
/// `forall` rule is its only caller, and a `Π` over a `Prop` codomain is a
/// `Prop` whatever its domain's universe (`imax 0 v` is `v`, not `max 0 v`).
pub def Level.norm_imax_pub (u : Level) (v : Level) : Level :=
    Level.norm_imax (Level.norm u) (Level.norm v)

// ─── Cumulativity ────────────────────────────────────────────────────

/// `u ≤ v` in the cumulative hierarchy. SOUND-ONLY: `false` means "not
/// provable here", never "provably not ≤".
///
/// The rules are Lean's: equality, `zero ≤ anything`, `succ u ≤ succ v` iff
/// `u ≤ v` (and a `max`/`imax` on the right is satisfied by ONE component),
/// `max u1 u2 ≤ v` iff both are, and a parameter is only ≤ itself.
///
/// `max u v ≤ w` needs BOTH components because either may be the larger one;
/// `succ u ≤ max v1 v2` needs only one because `max` is the larger of the two.
#[partial]
pub def Level.leq (a b : Level) : Bool :=
    match Level.beq a b {
        true => true,
        false =>
            match a {
                level_zero => true,
                level_succ a1 => Level.leq_succ a1 b,
                level_max a1 a2 => Level.leq a1 b && Level.leq a2 b,
                level_imax a1 a2 => Level.leq a1 b && Level.leq a2 b,
                level_param _ => false,
            },
    }

/// `succ a1 ≤ b`: strip a matching `succ`, or satisfy one `max`/`imax`
/// component. `#[partial]` because the recursion is NOT structural: it runs
/// through `Level.leq` and back into itself via `succ a1`, which the checker
/// cannot model. The `max`/`imax` arms recurse on `b`'s components directly,
/// so the attribute names a real self-call.
#[partial]
def Level.leq_succ (a1 : Level) (b : Level) : Bool :=
    match b {
        level_succ b1 => Level.leq a1 b1,
        level_max b1 b2 =>
            Level.leq_succ a1 b1 || Level.leq_succ a1 b2,
        level_imax b1 b2 =>
            Level.leq_succ a1 b1 || Level.leq_succ a1 b2,
        level_zero => false,
        level_param _ => false,
    }

// ─── Rendering ───────────────────────────────────────────────────────

/// Render a level in Lean's notation: `0`, `u`, `(u + 1)`, `max u v`,
/// `imax u v`. Unnormalized levels render as they are, which is what a
/// diagnostic wants.
///
/// `#[partial]`: the recursion is on the level's SUBTERMS `a` and `b` reached
/// through `level_max`/`level_imax`, which the checker cannot see as
/// structural.
#[partial]
pub def Level.to_string (l : Level) : String :=
    match l {
        level_zero => "0",
        level_succ inner => String.concat "(" (String.concat (Level.to_string inner) " + 1)"),
        level_max a b =>
            String.concat "max " (String.concat (Level.to_string a) (String.concat " " (Level.to_string b))),
        level_imax a b =>
            String.concat "imax " (String.concat (Level.to_string a) (String.concat " " (Level.to_string b))),
        level_param name => name,
    }
