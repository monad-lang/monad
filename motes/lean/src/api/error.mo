/// Kernel errors: what went wrong, so the kernel's verdict can be explained.
///
/// A verifying kernel's OUTPUT is its rejections. `Option`/`Bool` would collapse
/// every failure into "no", which makes a disagreement with Lean impossible to
/// act on -- so every rejection carries a `KernelError` naming the rule that
/// failed and the terms involved.
///
/// The constructors are deliberately fine-grained: "type mismatch" with both
/// terms is what a diff against Lean's own message needs, and a single
/// `err_ill_typed` would throw that away.
///
/// Depends on `kernel::expr`, `kernel::name`, `kernel::level` and the prelude.
use lib::kernel::level {Level}
use lib::kernel::name {Name}
use lib::kernel::expr {
    Expr, Literal, BinderInfo, LocalDecl, LocalContext
}
use std::list {}

pub type KernelError {
    /// A de Bruijn index beyond the context's length. The exporter and the
    /// kernel disagree about the binders in scope, which is a real bug in one
    /// of them.
    err_unbound_variable (idx : I64) (ctx_len : I64),
    /// `const` naming a declaration that is not in the environment.
    err_unknown_constant (nm : Name),
    /// A `const` whose level COUNT disagrees with its declaration's universe
    /// parameters.
    err_universe_count (nm : Name) (expected : I64) (got : I64),
    /// Something used where a TYPE was required (a binder domain, a `Sort`
    /// position).
    err_not_a_type (e : Expr),
    /// Something applied where a FUNCTION was required.
    err_not_a_function (e : Expr),
    /// An application's argument did not check against the domain. Carries the
    /// ARGUMENT and the function position, so a report names the failing node.
    err_bad_argument (func : Expr) (arg : Expr) (inner : KernelError),
    /// A term checked against a type it does not have.
    err_type_mismatch (actual : Expr) (expected : Expr),
    /// A lambda's declared domain disagrees with the expected `Π`'s domain.
    err_domain_mismatch (declared : Expr) (expected : Expr),
    /// A projection on something that is not a constructor application of the
    /// named structure.
    err_bad_projection (struct_name : Name) (idx : I64) (scrutinee_ty : Expr),
    /// A recursor whose major premise is not a constructor -- reported only
    /// when a declaration is being CHECKED, never during reduction (a stuck
    /// recursor is legal as a partial application).
    err_recursor_stuck (nm : Name),
    /// The kernel's fuel budget ran out. NOT an ill-typed term: a verdict
    /// cannot be given at this budget.
    err_out_of_fuel,
    /// A declaration arrived twice under the same name.
    err_duplicate_declaration (nm : Name),
    /// The environment does not exist (nothing replayed yet) but a
    /// declaration needs it.
    err_empty_environment,
    /// The declaration's METADATA is self-inconsistent: a constructor naming a
    /// parent that does not list it, a recursor whose rules do not match its
    /// parent's constructors, a `k` flag on a type that cannot support it, a
    /// universe parameter used but not declared.
    ///
    /// Distinct from `err_type_mismatch` on purpose. No TERM is involved: the
    /// claim is about the shape of the declaration itself, and reporting it as a
    /// typing failure would send a reader looking for a bad proof term that does
    /// not exist.
    err_malformed_declaration (what : String),
}

pub instance Copy KernelError {
    def copy (e : KernelError) : Pair KernelError KernelError := Pair.pair e e
}

/// One-line rendering. The full pretty-printer for terms arrives with the
/// codec (`codec/sexpr.mo`), so this names terms by STRUCTURE rather than
/// pretending to render them perfectly.
#[partial]
pub def KernelError.to_string (err : KernelError) : String :=
    match err {
        err_unbound_variable idx ctx_len =>
            String.concat "unbound de Bruijn index "
                (String.concat (I64.to_string idx)
                    (String.concat " (context has " (String.concat (I64.to_string ctx_len) " binders)"))),
        err_unknown_constant nm =>
            String.concat "unknown constant " (Name.to_string nm),
        err_universe_count nm expected got =>
            String.concat "universe count mismatch for "
                (String.concat (Name.to_string nm)
                    (String.concat ": declaration has "
                        (String.concat (I64.to_string expected)
                            (String.concat " levels, use site has " (I64.to_string got))))),
        err_not_a_type e =>
            String.concat "not a type: " (KernelError.term_summary e),
        err_not_a_function e =>
            String.concat "not a function: " (KernelError.term_summary e),
        err_bad_argument func arg inner =>
            String.concat "bad argument "
                (String.concat (KernelError.term_summary arg)
                    (String.concat " to "
                        (String.concat (KernelError.term_summary func)
                            (String.concat ": " (KernelError.to_string inner))))),
        err_type_mismatch actual expected =>
            String.concat "type mismatch: expected "
                (String.concat (KernelError.term_summary expected)
                    (String.concat " = " (KernelError.term_summary actual))),
        err_domain_mismatch declared expected =>
            String.concat "lambda domain mismatch: declared "
                (String.concat (KernelError.term_summary declared)
                    (String.concat ", expected " (KernelError.term_summary expected))),
        err_bad_projection nm idx sc_ty =>
            String.concat "bad projection ."
                (String.concat (I64.to_string idx)
                    (String.concat " on "
                        (String.concat (Name.to_string nm)
                            (String.concat ": " (KernelError.term_summary sc_ty))))),
        err_recursor_stuck nm =>
            String.concat "recursor stuck: " (Name.to_string nm),
        err_out_of_fuel => "out of fuel (no verdict; raise the budget)",
        err_duplicate_declaration nm =>
            String.concat "duplicate declaration " (Name.to_string nm),
        err_empty_environment => "empty environment",
        err_malformed_declaration what =>
            String.concat "malformed declaration: " what,
    }

/// A structural description of a term, to a fixed DEPTH.
///
/// One level is not enough to diagnose a real rejection: `expected Pi : const Nat
/// . const PProd applied to 2` says what the mismatch is but not WHICH subterm,
/// and a term like `Nat.below motive (Nat.succ n)` appears three times inside
/// `Nat.brecOn`'s body. So this renders four levels and then elides.
///
/// Not a pretty-printer, and deliberately not: a printer that pretended to be
/// exact would be the thing that drifts from the term it claims to show, and the
/// binder names it would print carry no meaning (de Bruijn indices do).
#[partial]
def KernelError.term_summary (e : Expr) : String :=
    KernelError.render 16i64 e

/// A constant WITH its universe levels: `Nat.rec.{u}`.
///
/// The levels are not decoration. Two occurrences of the same constant at
/// different levels are the same NAME and different TERMS, and `decide_const`
/// treats them as unequal -- so a mismatch between `Nat.rec.{u}` and
/// `Nat.rec.{max 1 u + 1}` reads as "the same constant twice" if the levels are
/// hidden. It cost several rounds of investigation in the Lean arena before the
/// renderer printed them.
///
/// The list is rendered only when non-empty: a monomorphic constant printing
/// `Nat.{}` would be noise in every message.
def KernelError.render_levels (nm : Name) (ls : List Level) : String :=
    match ls {
        List.empty => Name.to_string nm,
        List.cons _ _ =>
            String.concat (Name.to_string nm)
                (String.concat ".{" (String.concat (KernelError.render_levels_go ls) "}")),
    }

/// The level list, comma-separated.
def KernelError.render_levels_go (ls : List Level) : String :=
    match ls {
        List.empty => "",
        List.cons l rest =>
            match rest {
                List.empty => Level.to_string l,
                _ => String.concat (Level.to_string l)
                        (String.concat "," (KernelError.render_levels_go rest)),
            },
    }

/// An application's first three arguments, space-separated, at one level less
/// depth -- then ` ...` if more remain.
///
/// The COUNT alone is what this used to print, and it is why a rejection could
/// not be acted on: `(Nat.rec 2 args)` names the node but not which of its two
/// arguments disagreed.
///
/// THREE, not two. Two was the first attempt and it is worse than useless: every
/// interesting Lean application has at least three arguments (`Nat.rec`'s
/// argument/type/instance tail, a recursor's motive and minors, `F_1 (succ n)
/// n_ih`), so a two-argument render shows a partial application and invites the
/// reader to believe the rest is absent. It cost an hour of reasoning about
/// `(x2 (Nat.succ x1))` as though `F_1` were unapplied when the term was
/// `(x2 (Nat.succ x1)) x0`.
///
/// Not more than three, because rendering a whole spine explodes: a subterm
/// recurs across several arguments, so the rendered tree is far larger than the
/// term.
///
/// The `...` is attached to the LIST. Appending it after two rendered arguments
/// whatever their number made `(Nat.below m x ...)` look like it took three or
/// more when it takes two, and a diagnostic that misreports the term is worse
/// than a terse one.
def KernelError.render_first_args (depth : I64) (args : List Expr) : String :=
    match args {
        List.empty => "",
        List.cons a0 rest0 =>
            match rest0 {
                List.empty => String.concat " " (KernelError.render depth a0),
                List.cons a1 rest1 =>
                    match rest1 {
                        List.empty =>
                            String.concat " "
                                (String.concat (KernelError.render depth a0)
                                    (String.concat " " (KernelError.render depth a1))),
                        List.cons a2 rest2 =>
                            match rest2 {
                                List.empty =>
                                    String.concat " "
                                        (String.concat (KernelError.render depth a0)
                                            (String.concat " "
                                                (String.concat (KernelError.render depth a1)
                                                    (String.concat " " (KernelError.render depth a2))))),
                                List.cons _ _ =>
                                    String.concat " "
                                        (String.concat (KernelError.render depth a0)
                                            (String.concat " "
                                                (String.concat (KernelError.render depth a1)
                                                    (String.concat " "
                                                        (String.concat (KernelError.render depth a2)
                                                            (KernelError.render_more_args depth rest2)))))),
                            },
                    },
            },
    }

/// Arguments 4 and 5 of a spine, then `...`.
///
/// Three was not enough: a recursor's spine is `params, motive, minors..., major`,
/// so `List.rec`'s major premise -- the term that decides whether iota can FIRE at
/// all -- is the FIFTH argument and was always the `...`. A rejection then reads
/// `(List.rec.{l} x6 (lam : ...) PUnit.{...} ...)` where the interesting
/// disagreement is precisely in the elided tail, and every diagnosis starts by
/// guessing that part back. Five covers every recursor in `Init`'s prelude.
def KernelError.render_more_args (depth : I64) (args : List Expr) : String :=
    match args {
        List.empty => "",
        List.cons a rest =>
            match rest {
                List.empty => String.concat " " (KernelError.render depth a),
                List.cons b rest2 =>
                    match rest2 {
                        List.empty =>
                            String.concat " "
                                (String.concat (KernelError.render depth a)
                                    (String.concat " " (KernelError.render depth b))),
                        List.cons _ _ =>
                            String.concat " "
                                (String.concat (KernelError.render depth a)
                                    (String.concat " "
                                        (String.concat (KernelError.render depth b) " ..."))),
                    },
            },
    }

/// `depth` levels of structure, then `...`.
#[partial]
def KernelError.render (depth : I64) (e : Expr) : String :=
    match I64.gt depth 0i64 {
        false => "...",
        true =>
            match e {
                expr_var i => String.concat "x" (I64.to_string i),
                expr_sort u => String.concat "Sort " (Level.to_string u),
                expr_const nm ls => KernelError.render_levels nm ls,
                expr_app _ _ =>
                    String.concat "("
                        (String.concat (KernelError.render (I64.sub depth 1i64) (Expr.get_app_fn e))
                            (String.concat (KernelError.render_first_args
                                (I64.sub depth 1i64) (Expr.get_app_args e))
                                ")")),
                expr_lam _ _ ty body =>
                    String.concat "(lam : "
                        (String.concat (KernelError.render (I64.sub depth 1i64) ty)
                            (String.concat " . "
                                (String.concat (KernelError.render (I64.sub depth 1i64) body)
                                    ")"))),
                expr_forall _ _ ty body =>
                    String.concat "(Pi : "
                        (String.concat (KernelError.render (I64.sub depth 1i64) ty)
                            (String.concat " . "
                                (String.concat (KernelError.render (I64.sub depth 1i64) body)
                                    ")"))),
                expr_let _ ty _ body =>
                    String.concat "(let : "
                        (String.concat (KernelError.render (I64.sub depth 1i64) ty)
                            (String.concat " . "
                                (String.concat (KernelError.render (I64.sub depth 1i64) body)
                                    ")"))),
                expr_lit l =>
                    match l {
                        literal_nat d => String.concat "nat " d,
                        literal_str _ => "string",
                    },
                expr_proj nm i sc =>
                    String.concat "(proj "
                        (String.concat (Name.to_string nm)
                            (String.concat "."
                                (String.concat (I64.to_string i)
                                    (String.concat " "
                                        (String.concat (KernelError.render (I64.sub depth 1i64) sc)
                                            ")"))))),
            },
    }
