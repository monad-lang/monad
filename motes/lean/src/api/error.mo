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
    /// An application's argument did not check against the domain.
    err_bad_argument (inner : KernelError),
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
        err_bad_argument inner =>
            String.concat "bad argument: " (KernelError.to_string inner),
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

/// A structural description of a term, with ONE LEVEL of structure: the head
/// and, for a `Π`, its domain. A bare `(forall)` on both sides of a mismatch
/// says nothing actionable -- `expected (forall) = (forall)` is what a user saw
/// while chasing `Eq.refl` -- so the summary renders the parts that differ.
///
/// Not a pretty-printer, and deliberately not: a printer that pretended to be
/// exact would be the thing that drifts from the term it claims to show.
#[partial]
def KernelError.term_summary (e : Expr) : String :=
    match e {
        expr_var i => String.concat "var " (I64.to_string i),
        expr_sort u => String.concat "Sort " (Level.to_string u),
        expr_const nm _ => String.concat "const " (Name.to_string nm),
        expr_app _ _ =>
            String.concat "("
                (String.concat (KernelError.term_summary (Expr.get_app_fn e))
                    (String.concat " applied to "
                        (String.concat (I64.to_string (Expr.get_app_num_args e)) ")"))),
        expr_lam _ _ ty body =>
            String.concat "lambda : "
                (String.concat (KernelError.term_summary ty)
                    (String.concat " . " (KernelError.term_summary body))),
        expr_forall _ _ ty body =>
            String.concat "Pi : "
                (String.concat (KernelError.term_summary ty)
                    (String.concat " . " (KernelError.term_summary body))),
        expr_let _ ty _ body =>
            String.concat "let : "
                (String.concat (KernelError.term_summary ty)
                    (String.concat " . " (KernelError.term_summary body))),
        expr_lit l =>
            match l {
                literal_nat d => String.concat "nat literal " d,
                literal_str _ => "string literal",
            },
        expr_proj nm i _ =>
            String.concat "projection ."
                (String.concat (I64.to_string i) (String.concat " of " (Name.to_string nm))),
    }
