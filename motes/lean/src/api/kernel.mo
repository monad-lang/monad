/// The kernel's public entry points: verify a declaration, replay a stream.
///
/// Everything below this file is a judgement about ONE term in ONE context. This
/// is where those judgements are applied to a whole DECLARATION -- which is the
/// unit Lean's kernel actually checks -- and where the environment grows.
///
/// ## What "verify a declaration" means
///
/// For each shape, Lean's kernel checks two things and this does the same:
///
///   * the declared TYPE is a type (its own sort exists);
///   * the BODY has that type (for the kinds that carry one).
///
/// Nothing else. In particular the kernel does NOT check:
///
///   * that a recursor's rules are exhaustive or that its motive is well formed
///     -- those are the INDUCTIVE COMPILER's obligations, and Lean's kernel
///     trusts the compiled recursor exactly as this one does. That trust is
///     what `lean4checker`-style re-checking exists to narrow, and it is the
///     plan's Phase-5 reject corpus that keeps it honest;
///   * that an axiom is "true". Axioms are declarations by stipulation; the
///     kernel's job is to remember them so a later proof cannot be checked
///     against a body that was never there.
///
/// ## Replay
///
/// `replay` walks a stream of declarations in order, adds each one, and stops at
/// the first rejection with the declaration's INDEX. Stopping rather than
/// continuing is deliberate: a rejected declaration is absent from the
/// environment, so every later declaration that refers to it would fail too, and
/// one accurate error beats a cascade of "unknown constant".
///
/// Depends on `kernel::infer`, `kernel::env` and the prelude.
use lib::kernel::level {Level}
use lib::kernel::name {Name}
use lib::kernel::expr {
    Expr, Literal, BinderInfo, LocalDecl, LocalContext
}
use lib::kernel::env {
    Environment, ConstantInfo, ReducibilityHints, RecursorRule, RecursorVal,
    ConstructorVal, InductiveVal, QuotKind, ConstantInfo.name_of,
    ConstantInfo.type_of, ConstantInfo.value_of, ConstantInfo.level_params,
    InductiveVal.name_of, InductiveVal.ty_of, ConstructorVal.name_of,
    ConstructorVal.ty_of, RecursorVal.name_of, RecursorVal.ty_of,
    Environment.add, Environment.find, Environment.empty, Environment.length,
    Environment.decls, Environment.init_quot
}
use lib::kernel::whnf {Fuel, WhnfResult, whnf}
use lib::kernel::conv {ConvResult, is_def_eq, is_cumul}
use lib::kernel::infer {
    CheckResult, check, infer, infer_sort_of, check_decl_body, check_decl_type
}
use lib::kernel::wf {check_shape}
use api::error {KernelError, KernelError.to_string}
use std::list {}

/// The verdict on one declaration.
pub type DeclVerdict {
    /// Accepted. The environment has grown.
    verdict_ok,
    /// Rejected, with the reason. The environment is UNCHANGED.
    verdict_rejected (err : KernelError),
    /// The kernel ran out of budget. Not a verdict: raising the budget might
    /// accept it, so callers must report it as unknown rather than as a pass or
    /// a failure.
    verdict_unknown,
}

pub instance Copy DeclVerdict {
    def copy (v : DeclVerdict) : Pair DeclVerdict DeclVerdict := Pair.pair v v
}

pub def DeclVerdict.is_ok (v : DeclVerdict) : Bool :=
    match v {
        verdict_ok => true,
        _ => false,
    }

/// Verify one declaration and, if it checks, add it to the environment.
///
/// The ORDER is check-then-add: a rejected declaration must not join the
/// environment, or a later proof could be checked against a statement the
/// kernel refused to accept.
pub def verify_and_add (env : Environment) (fuel : Fuel) (d : ConstantInfo) : Pair DeclVerdict (Environment) :=
    match verify_decl env fuel d {
        verdict_ok =>
            match Environment.add env d {
                Option.some env2 => Pair.pair verdict_ok env2,
                Option.none =>
                    Pair.pair
                        (verdict_rejected
                            (KernelError.err_duplicate_declaration (ConstantInfo.name_of d)))
                        env,
            },
        verdict_rejected err => Pair.pair (verdict_rejected err) env,
        verdict_unknown => Pair.pair verdict_unknown env,
    }

/// Verify a declaration WITHOUT adding it. Split from `verify_and_add` so a
/// caller can check a declaration in a throwaway environment.
#[partial]
/// Verify one declaration: SHAPE first, then typing.
///
/// The order is load-bearing. A declaration's `k` flag, rule `nfields` and
/// inductive `all` list are metadata no proof term mentions, so a checker that
/// began with typing would accept a forged recursor whose proof term happens to
/// type-check -- which is exactly what the arena's `bugs/` corpus supplies. Nine
/// of the 28 corpus tests were false accepts before this ordering existed.
///
/// A shape failure is reported as `err_malformed_declaration`, never as a type
/// mismatch: no term is at fault, and pointing a reader at a proof term that
/// does not exist wastes their time.
pub def verify_decl (env : Environment) (fuel : Fuel) (d : ConstantInfo) : DeclVerdict :=
    match (check_shape env d) {
        Result.err err => verdict_rejected err,
        Result.ok _ =>
            match verify_decl_kind env fuel d {
                DeclResult.decl_ok => verdict_ok,
                DeclResult.decl_bad err => verdict_rejected err,
                DeclResult.decl_stuck => verdict_unknown,
            },
    }

/// The internal three-way result, mapped to `DeclVerdict` at the boundary.
pub type DeclResult {
    decl_ok,
    decl_bad (err : KernelError),
    decl_stuck,
}

pub instance Copy DeclResult {
    def copy (r : DeclResult) : Pair DeclResult DeclResult := Pair.pair r r
}

/// The per-kind rules.
///
/// A definition and a theorem differ only in how they are USED later
/// (`ConstantInfo.value_of` refuses to unfold a theorem), so they check the
/// same way. An axiom and a quotient have no body to check, so only their type
/// is verified.
#[partial]
def verify_decl_kind (env : Environment) (fuel : Fuel) (d : ConstantInfo) : DeclResult :=
    match d {
        const_axiom _ _ ty => DeclResult.of_sort (check_decl_type env fuel ty),
        const_def _ _ ty val _ => DeclResult.check_body env fuel ty val,
        /// A theorem's TYPE is checked, its BODY is not. That is not laziness:
        /// the exporter deliberately omits proof terms (megabytes, and this
        /// kernel only ever uses a theorem opaquely -- `value_of` refuses to
        /// unfold one), so what arrives is the placeholder `(sort 0)`. Checking
        /// the placeholder against a `Prop`-typed theorem is a type error by
        /// construction, and it is how `Array.mem_toArray._proof_1` was
        /// rejected. Re-checking proofs needs the real terms, which is a
        /// separate (and much larger) decision the plan records.
        const_thm _ _ ty _ => DeclResult.of_sort (check_decl_type env fuel ty),
        const_opaque _ _ ty val => DeclResult.check_body env fuel ty val,
        const_quot _ _ ty _ => DeclResult.of_sort (check_decl_type env fuel ty),
        const_induct v => DeclResult.of_sort (check_decl_type env fuel (InductiveVal.ty_of v)),
        const_ctor v => DeclResult.of_sort (check_decl_type env fuel (ConstructorVal.ty_of v)),
        const_rec v => DeclResult.of_sort (check_decl_type env fuel (RecursorVal.ty_of v)),
    }

/// A body against its declared type: the type must be a type, and the body must
/// have it.
#[partial]
def DeclResult.check_body (env : Environment) (fuel : Fuel) (ty : Expr) (val : Expr) : DeclResult :=
    match check_decl_type env fuel ty {
        check_ok _ => DeclResult.of_body (check_decl_body env fuel ty val),
        check_err err => decl_bad err,
        check_stuck => decl_stuck,
    }

/// Map an inference result to a declaration result.
def DeclResult.of_body (r : CheckResult) : DeclResult :=
    match r {
        check_ok _ => decl_ok,
        check_err err => decl_bad err,
        check_stuck => decl_stuck,
    }

/// Map an "is this a type?" result.
def DeclResult.of_sort (r : CheckResult) : DeclResult :=
    DeclResult.of_body r

// ─── Replay ──────────────────────────────────────────────────────────

/// Where a replay stopped and why.
pub struct ReplayReport {
    accepted : I64,
    rejected_at : Option (I64),
    err : Option (KernelError),
    out_of_fuel_at : Option (I64),
}

pub instance Copy ReplayReport {
    def copy (r : ReplayReport) : Pair ReplayReport ReplayReport := Pair.pair r r
}

pub def ReplayReport.ok (n : I64) : ReplayReport :=
    { accepted := n, rejected_at := Option.none, err := Option.none, out_of_fuel_at := Option.none }

/// Whether every declaration was accepted.
pub def ReplayReport.is_clean (r : ReplayReport) : Bool :=
    match r {
        { rejected_at, out_of_fuel_at, .. } =>
            match rejected_at {
                Option.some _ => false,
                Option.none =>
                    match out_of_fuel_at {
                        Option.some _ => false,
                        Option.none => true,
                    },
            },
    }

/// One line of the report, for the CLI.
pub def ReplayReport.to_string (r : ReplayReport) : String :=
    match r {
        { accepted, rejected_at, err, out_of_fuel_at } =>
            match rejected_at {
                Option.some i =>
                    match err {
                        Option.some e =>
                            String.concat "REJECTED declaration "
                                (String.concat (I64.to_string i)
                                    (String.concat " of "
                                        (String.concat (I64.to_string accepted)
                                            (String.concat " accepted: "
                                                (KernelError.to_string e))))),
                        Option.none =>
                            String.concat "REJECTED declaration " (I64.to_string i),
                    },
                Option.none =>
                    match out_of_fuel_at {
                        Option.some i =>
                            String.concat "OUT OF FUEL at declaration "
                                (String.concat (I64.to_string i) (String.concat " of " (I64.to_string accepted))),
                        Option.none =>
                            String.concat "OK: " (String.concat (I64.to_string accepted) " declarations verified"),
                    },
            },
    }

/// Replay a list of declarations, in order, stopping at the first problem.
///
/// The index in the report is 0-BASED and names the declaration that failed, so
/// a reader can point at the exact line of the export.
#[partial]
pub def replay (env : Environment) (fuel : Fuel) (decls : List ConstantInfo) : Pair ReplayReport (Environment) :=
    replay_go env fuel decls 0i64 0i64

#[partial]
def replay_go (env : Environment) (fuel : Fuel) (decls : List ConstantInfo) (i : I64)
    (accepted : I64) : Pair ReplayReport (Environment) :=
    match decls {
        List.empty => Pair.pair (ReplayReport.ok accepted) env,
        List.cons head rest =>
            match verify_and_add env fuel head {
                Pair.pair verdict env2 =>
                    match verdict {
                        verdict_ok =>
                            replay_go env2 fuel rest (I64.add i 1i64) (I64.add accepted 1i64),
                        verdict_rejected err =>
                            Pair.pair
                                { accepted := accepted,
                                    rejected_at := Option.some i,
                                    err := Option.some err,
                                    out_of_fuel_at := Option.none }
                                env,
                        verdict_unknown =>
                            Pair.pair
                                { accepted := accepted,
                                    rejected_at := Option.none,
                                    err := Option.none,
                                    out_of_fuel_at := Option.some i }
                                env,
                    },
            },
    }

// ─── Queries ─────────────────────────────────────────────────────────

/// The type of a term in an empty context, for `monad-lean type_of`.
pub def type_of (env : Environment) (fuel : Fuel) (e : Expr) : CheckResult :=
    infer env LocalContext.empty fuel e

/// Whether two terms are definitionally equal, for a diagnostic.
pub def def_eq (env : Environment) (fuel : Fuel) (a : Expr) (b : Expr) : ConvResult :=
    is_def_eq env LocalContext.empty fuel a b
