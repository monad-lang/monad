/// Is a type `Copy`? — the gate that decides whether a binder may be
/// used more than once.
///
/// Milestone 2 of the affine-by-default experiment
/// (*Design B: Viability
/// Experiment*). Under Design B every binder is affine by default and
/// **`Copy A` resolving — or an erased type value — is the only route to
/// ω**, so this one predicate is what stands between a program and a
/// use-after-move. It is deliberately small and deliberately paranoid.
///
/// ## Real instances, not a table
///
/// The verdict comes from resolving a genuine `Copy` instance
/// (`init/src/copy.mo`) through the scope's own instance registry, so a
/// user type can opt in with `instance Copy T { ... }` and the gate is
/// extensible rather than closed.
///
/// This module deliberately does NOT import `init::copy`. Importing it
/// here looks like it should put the instances in scope and does not:
/// they reach a scope only via the elaborated dependency closure of
/// whatever is being checked, and `lang/src/lib.mo` re-exports a small
/// surface that never reaches this file. Measured, not assumed — see
/// `bench/src/affine_target.mo`, which records the experiment that
/// established it.
///
/// A concern was raised and checked before this was built: the corpus
/// documents a "first-registered-instance-wins" fragility in instance
/// resolution. That is real, but it is the **evaluator's**
/// `resolve_class_method_instance` — a different path.
/// `find_matching_instance` (`lang/src/scope.mo`) does match on the
/// carrier, preferring fully-concrete instances and falling back to
/// wildcards. It is sound to build on. What it does *not* do is notice
/// when two instances both match, which is why this module counts
/// matches itself rather than taking the first.
///
/// ## Two rules that make it safe
///
/// **Fail closed.** Anything this cannot resolve confidently — an
/// unknown head, a bare type variable, a hole, a function type —
/// registers as NOT Copy. The asymmetry is the whole point: a missed
/// `Copy` costs one redundant release at run time, while a wrongly
/// granted `Copy` is a double free. Every uncertain case must fall on
/// the cheap side. A sort is the one deliberate exception: `Prop`,
/// `Type` and `Sort u` values are erased at run time, so `is_copy`
/// grants them ω without an instance (`is_erased_sort_type`).
///
/// **Ambiguity is an answer, not a coin flip.** Two concrete instances
/// matching the same carrier is reported as `cv_ambiguous`, never
/// silently resolved to whichever the scan reached first. `mk`-style
/// collisions are endemic here — `lang/src/typecheck/usage.mo`'s own
/// attribution had to fail closed on exactly this — and a wrong pick in
/// *this* predicate frees memory that is still live.
use lib::types {
    CubicalPrim, DebugName, Identifier, Instance, ModulePath, NamePath, Scope,
    SortLevel, Term, Visibility,
    binder_anon, cubical_prim_eq, id_member, term_peel,
}
use lib::scope {
    instance_args_match_carrier, instance_is_fully_concrete, instance_wildcard_names,
    scope_data_empty, scope_globals, scope_instance_candidates_in, term_is_wildcard,
}

/// The gate's verdict. Three outcomes, not two, because "I could not
/// tell" and "no" need to be distinguishable by the caller even though
/// both deny ω.
pub type CopyVerdict {
    /// A single instance matched: the binder may be used freely.
    cv_copy,
    /// No instance matched. Affine.
    cv_not_copy,
    /// Two or more concrete instances matched the same carrier.
    /// Affine, and worth reporting — it means the program has a real
    /// instance collision that some other resolution path is currently
    /// deciding arbitrarily.
    cv_ambiguous,
}

pub def copy_verdict_grants_omega (v : CopyVerdict) : Bool :=
    match v {
        CopyVerdict.cv_copy => true,
        CopyVerdict.cv_not_copy => false,
        CopyVerdict.cv_ambiguous => false,
    }

/// The class this module resolves. A `NamePath` of one segment, matching
/// how every other constructor/class lookup in the checker builds one.
def copy_class_name : NamePath := NamePath.mk (List.cons (Identifier.id "Copy") List.empty)

/// Is `typ` a sort value — `Prop`, `Type n` or `Sort u` — after peeling
/// `ctx`? Such a value is erased at run time, so sharing one is free. An
/// applied or aliased sort is not recognised and falls through (fail
/// closed): neither is syntactically a sort.
def is_erased_sort_type (typ : Term) : Bool :=
    match term_peel typ {
        Term.sort _ => true,
        _ => false,
    }

/// Is `typ` freely duplicable: an erased sort value, or a type with a
/// `Copy` instance in `scope`?
///
/// `copy_verdict` stays instance-resolution only; the erased-sort rule
/// lives here so every caller of the gate agrees on it.
pub def is_copy (scope : Scope) (typ : Term) : Bool :=
    is_erased_sort_type typ || copy_verdict_grants_omega (copy_verdict scope typ)

/// The full verdict, for callers that want to distinguish "no" from
/// "could not tell".
pub def copy_verdict (scope : Scope) (typ : Term) : CopyVerdict :=
    let carrier : Term := carrier_of typ in
    if not (carrier_is_resolvable carrier) then CopyVerdict.cv_not_copy
    else
        let candidates : List Instance := scope_instance_candidates_in scope copy_class_name in
        let concrete : List Instance := keep_admissible candidates in
        let matches : I64 := count_matching concrete carrier in
        if I64.beq matches 1 then CopyVerdict.cv_copy
        else if I64.gt matches 1 then CopyVerdict.cv_ambiguous
        else CopyVerdict.cv_not_copy

/// The head of a type application, peeled of `ctx`.
///
/// `Copy (Pair A B)` is decided by the instance for `Pair`, so the
/// carrier handed to instance matching is the spine head, not the whole
/// applied type. A CONSTRAINED parametric instance
/// (`instance [Copy A] [Copy B] Copy (Pair A B)`) would need to check
/// those constraints against the real type arguments the carrier
/// erased here — that resolution is not implemented, so such an
/// instance keeps falling through to affine. An UNCONSTRAINED one
/// (`instance {A : Type} Copy (Shared A)`) needs no such check — it
/// holds for every `A` — and `instance_unconditionally_copy` below is
/// what admits exactly that shape without pretending to resolve the
/// constrained one.
#[partial]
def carrier_of (t : Term) : Term :=
    match t {
        Term.ctx _loc inner => carrier_of inner,
        Term.app callee _arg => carrier_of callee,
        _ => t,
    }

/// Can this carrier be resolved against an INSTANCE at all?
///
/// A hole, a function type, a universe or a bare de-Bruijn type variable
/// carries no name to match an instance against. Each is a case where
/// the honest answer is "unknown", and unknown means affine. A universe
/// is the one unresolvable carrier `is_copy` still grants ω to — it is
/// erased, so it needs no instance — but this verdict itself stays
/// instance-only.
///
/// `Term.var` with a `named` `DebugName` IS resolvable — that is how an
/// ordinary named type reference arrives here (`I64`, `Term`, `String`).
/// A `var` with no name is not.
def carrier_is_resolvable (t : Term) : Bool :=
    match t {
        Term.var _idx dbg =>
            match dbg {
                DebugName.named _id => true,
                DebugName.unnamed => false,
            },
        Term.con _c => true,
        Term.ntv _n => true,
        // A function type is never Copy under Design B, and a hole or a
        // universe names nothing. All affine.
        Term.pi _b _arg _ret => false,
        Term.lam _b _typ _body => false,
        Term.hole => false,
        Term.sort _level => false,
        Term.lit _v => false,
        Term.quote_ _inner => false,
        Term.var_macro _idx _dbg => false,
        Term.app _callee _arg => false,
        Term.ctx _loc _inner => false,
        // The interval (arity 0) IS a nameable carrier, like any other
        // concrete type reference -- mirrors `is_uninformative_carrier`'s
        // identical cubical arm (lang/typecheck/infer.mo). Any other
        // cubical shape (`i0`, `i1`, `ineg i`, ...) is a dimension TERM,
        // never a type, so it falls to `false`.
        Term.cubical c =>
            match c {
                { prim := p, args := as } => cubical_prim_eq p CubicalPrim.interval && List.is_empty as,
            },
        // A dependent match/if's RESULT is an ordinary runtime value, never
        // itself a type -- same as `app`/`lam`/`lit` above.
        Term.elim _e => false,
        // A projection's result is a FIELD value, never itself a type --
        // same as `app`/`lam`/`lit` above.
        Term.proj _ctor _idx _inner => false,
    }

/// Kept for `instance_admissible` below to fall back on — every
/// literally concrete instance is still admitted exactly as before.
#[partial]
def keep_admissible (instances : List Instance) : List Instance :=
    keep_admissible_go instances List.empty

#[partial]
def keep_admissible_go (instances : List Instance) (acc : List Instance) : List Instance :=
    match instances {
        List.empty => acc,
        List.cons ins rest =>
            if instance_admissible ins then keep_admissible_go rest (List.cons ins acc)
            else keep_admissible_go rest acc,
    }

/// Is this instance safe to match against a carrier WITHOUT resolving
/// any obligation this module cannot discharge?
///
/// `instance_is_fully_concrete` (`lang/scope.mo`) is the right filter
/// for the class-method dispatch it was built to protect — calling
/// `Show.show` through a wildcard-headed instance needs the REAL type
/// argument to pick field-wise behaviour, so an unresolved wildcard
/// there is a genuine gap. `Copy` can be different: a builtin instance
/// like `instance {A : Type} Copy (Shared A)` is true for every `A`
/// without ever inspecting it — the body duplicates the `Shared`
/// marker, not the value underneath — so there is no missing
/// information to fail closed over, and excluding it (what
/// `instance_is_fully_concrete` alone would do) denies `Copy` to
/// something that genuinely has it.
///
/// So an instance is admitted here under either of two conditions:
///
/// - it is fully concrete (unchanged from before), or
/// - it carries **no class constraints** — a `[Copy A]` clause is a
///   real recursive obligation this module does not resolve, so an
///   instance with one is excluded exactly as it was — **and** its
///   carrier's own applied HEAD is not itself one of its wildcards.
///   That second clause is what stops an accidental blanket
///   `instance {A : Type} Copy A` (head IS the wildcard) from granting
///   ω to every type in the language; only a wildcard NESTED inside a
///   concrete head (`Shared`'s own `A`) is admitted.
def instance_admissible (ins : Instance) : Bool :=
    instance_is_fully_concrete ins || instance_unconditionally_copy ins

def instance_unconditionally_copy (ins : Instance) : Bool :=
    match ins {
        Instance.mk _name _cls constraints args _vis implicit_params _defs =>
            List.is_empty constraints
                && not (List.is_empty implicit_params)
                && carrier_head_is_concrete (instance_wildcard_names ins) args,
    }

/// `args` is the class's own parameter list, instantiated at this
/// instance — one element for `class Copy A`. Its outermost applied
/// head must name a real type constructor, not a wildcard; see
/// `instance_unconditionally_copy`'s doc comment for why.
def carrier_head_is_concrete (wildcards : List Identifier) (args : List Term) : Bool :=
    match args {
        List.cons a _rest => not (term_is_wildcard wildcards (spine_head a)),
        List.empty => false,
    }

/// Like `carrier_of`, minus the `Copy`-specific resolvability question —
/// just the structural "peel `ctx`, walk to the outermost applied
/// head" that both this module's carrier AND an instance's own
/// declared arg need.
#[partial]
def spine_head (t : Term) : Term :=
    match term_peel t {
        Term.app f _a => spine_head f,
        _ => t,
    }

/// How many DISTINCT instances of `instances` match `carrier`.
///
/// Counts rather than short-circuits on the first hit, which is the
/// whole difference from `find_matching_instance`: one match grants ω,
/// two must not.
///
/// **Duplicates by name count once.** A module that defines an instance
/// and is also reachable through the ambient hub can register the same
/// instance twice -- measured on `init/src/copy.mo`, where all ten
/// builtin instances came back `cv_ambiguous` and the affine rule then
/// flagged every `copy` method body. Two registrations of one `instance`
/// declaration share its name; two NAMED instances for one carrier do
/// not, and still report `cv_ambiguous`.
///
/// Known limitation: an unnamed instance carries the `"_"` sentinel
/// (`lang/parser.mo`), so two distinct ANONYMOUS instances for one
/// carrier are merged by this key too. That is a permission-level merge,
/// not a dispatch choice -- both are `Copy` instances, so "may share" is
/// still the right answer -- but it suppresses the ambiguity report that
/// dispatch is picking one arbitrarily. A structural fingerprint over
/// the instance's args and method defs (or an upstream fix to the double
/// registration) would restore it; recorded in
/// `plans/type-system/quantitative-types.md`.
#[partial]
def count_matching (instances : List Instance) (carrier : Term) : I64 :=
    count_matching_go instances carrier List.empty 0

#[partial]
def count_matching_go (instances : List Instance) (carrier : Term) (seen : List Identifier) (acc : I64) : I64 :=
    match instances {
        List.empty => acc,
        List.cons ins rest =>
            match ins {
                Instance.mk name _cls _constraints _args _vis _implicit _defs =>
                    if instance_args_match_carrier ins carrier
                    then
                        if id_member name seen
                        then count_matching_go rest carrier seen acc
                        else count_matching_go rest carrier (List.cons name seen) (acc + 1)
                    else count_matching_go rest carrier seen acc,
            },
    }

// ─── Tests ─────────────────────────────────────────────────────────
//
// These cover the fail-closed rules, which are the part that must not
// regress: every one of them is a case where saying "Copy" would free
// live memory. Resolution against a real populated scope is exercised
// by `bench/src/affine_report.mo`, which runs this over the whole
// corpus and prints what it decided.

def named_type (nm : String) : Term := Term.var (0 - 1) (DebugName.named (Identifier.id nm))

#[test]
def test_a_named_type_is_resolvable : Bool :=
    carrier_is_resolvable (named_type "I64")

#[test]
def test_a_hole_is_not_resolvable : Bool :=
    not (carrier_is_resolvable Term.hole)

#[test]
def test_a_function_type_is_never_copy : Bool :=
    // Design B: function/Pi types are never Copy.
    not (carrier_is_resolvable (Term.pi binder_anon (named_type "I64") (named_type "I64")))

#[test]
def test_an_unnamed_variable_is_not_resolvable : Bool :=
    // No name to match an instance against, so the answer is unknown,
    // and unknown is affine.
    not (carrier_is_resolvable (Term.var 0 DebugName.unnamed))

#[test]
def test_carrier_peels_the_application_spine : Bool :=
    // `Pair A B` is decided by the instance for `Pair`.
    let applied : Term := Term.app (Term.app (named_type "Pair") (named_type "A")) (named_type "B") in
    carrier_is_resolvable (carrier_of applied)

#[test]
def test_carrier_peels_ctx : Bool :=
    carrier_is_resolvable (carrier_of (Term.ctx (Location.mk 0 1 1) (named_type "I64")))

def erased_sort (level : I64) : Term := Term.sort (SortLevel.concrete level)

#[test]
def test_prop_is_an_erased_sort : Bool :=
    is_erased_sort_type (erased_sort 0)

#[test]
def test_type_is_an_erased_sort : Bool :=
    is_erased_sort_type (erased_sort 1)

#[test]
def test_sort_one_is_an_erased_sort : Bool :=
    is_erased_sort_type (erased_sort 2)

#[test]
def test_a_ctx_wrapped_sort_is_an_erased_sort : Bool :=
    is_erased_sort_type (Term.ctx (Location.mk 0 1 1) (erased_sort 1))

#[test]
def test_an_applied_sort_is_not_an_erased_sort : Bool :=
    // Peeling `app` would call `(sort 1) x` a sort; it is not one.
    not (is_erased_sort_type (Term.app (erased_sort 1) (named_type "A")))

/// An empty scope, so `is_copy`'s sort arm is the only thing that can
/// answer Copy.
def copy_probe_scope : Scope :=
    { module_id := ModulePath.mk (List.cons (Identifier.id "probe") List.empty),
        scope := scope_data_empty,
        parent := Option.none,
        elaboration_pass := false }

#[test]
def test_a_sort_is_copy_without_an_instance : Bool :=
    is_copy copy_probe_scope (erased_sort 1)

#[test]
def test_the_verdict_stays_instance_only_for_sorts : Bool :=
    // `is_copy` composes the rule; `copy_verdict` must not absorb it.
    match copy_verdict copy_probe_scope (erased_sort 1) {
        CopyVerdict.cv_not_copy => true,
        _ => false,
    }

#[test]
def test_count_matching_of_nothing_is_zero : Bool :=
    I64.beq (count_matching List.empty (named_type "I64")) 0

#[test]
def test_ambiguous_denies_omega : Bool :=
    // The rule that matters most: two matches must not grant sharing.
    not (copy_verdict_grants_omega CopyVerdict.cv_ambiguous)

#[test]
def test_not_copy_denies_omega : Bool :=
    not (copy_verdict_grants_omega CopyVerdict.cv_not_copy)

#[test]
def test_copy_grants_omega : Bool :=
    copy_verdict_grants_omega CopyVerdict.cv_copy

/// A hand-built `instance Copy <carrier>` for the matching tests.
def a_copy_instance (nm : String) (carrier : Term) : Instance :=
    Instance.mk (Identifier.id nm) copy_class_name List.empty
        (List.cons carrier List.empty) Visibility.package_private List.empty List.empty

#[test]
def test_the_same_instance_registered_twice_counts_once : Bool :=
    // The ambient hub can make a module's own instance reachable twice.
    // That is not a collision, and counting it as one denies Copy to the
    // very module that declares it -- measured on `init/src/copy.mo`.
    let i : Instance := a_copy_instance "Copy_I64" (named_type "I64") in
    I64.beq (count_matching [i, i] (named_type "I64")) 1

#[test]
def test_two_distinct_instances_still_count_twice : Bool :=
    // The dedupe is by NAME. Two genuinely different instances for one
    // carrier remain ambiguous, exactly as before.
    let a : Instance := a_copy_instance "Copy_A" (named_type "I64") in
    let b : Instance := a_copy_instance "Copy_B" (named_type "I64") in
    I64.beq (count_matching [a, b] (named_type "I64")) 2
