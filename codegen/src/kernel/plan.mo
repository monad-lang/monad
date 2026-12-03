/// Every `#[kernel]` in a program, carried from its def to the `.mlir` text
/// and C ABI the build needs: the one composition of `detect.mo`, `mono.mo`,
/// `shape.mo`, `scalar.mo` and `host.mo`.
///
/// Pure. `monad kernels` prints a plan; the build compiles each ready plan's
/// `text` through MLIR and hands the ABI to `compile_db_module_with_kernels`.
/// A plan that is not ready is not an error: its def compiles as an ordinary
/// function, and its diagnostics say why it did not become a kernel.
use lang::types {Term}
use lang::checked {Checked.Decl, Checked.Def}
use lib::decls {def_name_str}
use lib::kernel::detect {KernelDiagnostic, check_kernel, extract_kernels}
use lib::kernel::host {KernelAbi, KernelModule, describe, kernel_abi, render_kernel}
use lib::kernel::mono {
    KernelCallSite, KernelExtract, call_sites_of, extract_kernel, int_literal_of, kernel_params,
}
use lib::kernel::shape {
    KernelShape, ParamShape, dim_positions_from_shapes, noalias_flags_of, param_shapes_of,
    shape_diagnostic, shape_of_kernel,
}
use lib::kernel::structured {structured_text}
use std::list {List.any}

/// One kernel, planned.
pub struct KernelPlan {
    /// The kernel's symbol (`def_symbol_name`).
    name : String,
    shape : KernelShape,
    abi : KernelAbi,
    /// The extracted body and its walks. Kept whole (not just `body`) because
    /// the GPU mapping re-emits the same extract against a different loop
    /// mapping, and re-deriving it in the CLI could disagree with the plan.
    extract : KernelExtract,
    /// The SCALAR `.mlir` text; `""` unless `diagnostics` is empty.
    ///
    /// Kept scalar even when `structured_text` is present: the `mlir-runner`
    /// probe, the GPU arm and `monad kernels -v` all build from this text and
    /// its rank-1 memrefs. Substituting the rank-2 structured module there
    /// would emit a caller whose memref rank disagrees with the kernel's.
    text : String,
    /// The structured (tiled `linalg.matmul`) text, when the body is the
    /// recognised `Tensor.matmul_kernel` call and the scalar plan is ready.
    /// `None` falls back to `text`; a present-but-unlowerable text falls back
    /// too (see `build.mo`) and says so.
    structured_text : Option String,
    /// Everything that keeps this def from compiling as a kernel, from every
    /// stage, in stage order.
    diagnostics : List KernelDiagnostic,
}

/// Can the build compile this plan through MLIR?
pub def KernelPlan.ready (p : KernelPlan) : Bool := List.is_empty p.diagnostics

/// The text the build compiles: structured when available, scalar otherwise.
pub def KernelPlan.build_text (p : KernelPlan) : String := match p {
    { text, structured_text, .. } => match structured_text {
        Option.some s => s,
        Option.none => text,
    },
}

/// The verbose `kernel:` label: the symbol, tagged when the linalg path is
/// the one the build will try. `scripts/check-mlir-linalg.sh` asserts this
/// marker, so a silent scalar fallback cannot make the benchmark compare
/// the naive kernel with itself.
pub def KernelPlan.build_label (p : KernelPlan) : String := match p {
    { name, structured_text, .. } => match structured_text {
        Option.some _ => String.concat name " [structured]",
        Option.none => name,
    },
}

/// The `monad kernels` line: the MLIR signature and C ABI, then the verdict.
#[partial]
pub def KernelPlan.describe (p : KernelPlan) : String := match p {
    { shape, structured_text, diagnostics, .. } =>
        let marker : String := match structured_text {
            Option.some _ => "  [structured]",
            Option.none => "",
        } in
        if List.is_empty diagnostics
        then String.concat (String.concat (describe shape) marker) "  ok"
        else String.concat (describe shape) "  not a kernel:",
}

/// A plan per `#[kernel]` def in `decl_list`, in declaration order.
#[partial]
pub def plan_kernels (decl_list : List Checked.Decl) : List KernelPlan :=
    List.map (fn (k : Checked.Def) => plan_kernel decl_list k) (extract_kernels decl_list)

/// One kernel's plan. Dims come from its call sites: every site must pass
/// the same literal at each dim position, which is what makes the memref
/// shape static.
#[partial]
pub def plan_kernel (decl_list : List Checked.Decl) (k : Checked.Def) : KernelPlan :=
    let name : String := def_name_str k in
    let sites : List KernelCallSite := call_sites_of decl_list [name] in
    let unfilled : List ParamShape := param_shapes_of (kernel_params k) (noalias_flags_of k) in
    let positions : List I64 := dim_positions_from_shapes unfilled in
    let dims : List I64 := first_site_dims sites positions in
    let extract : KernelExtract := extract_kernel k decl_list sites positions in
    let shape : KernelShape := shape_of_kernel k dims in
    let module_ : KernelModule := render_kernel shape extract in
    let diags : List KernelDiagnostic :=
        List.append (check_kernel k)
            (List.append (dim_agreement_diags name sites positions dims) module_.diagnostics) in
    // Structured is an OPTIMISATION of a valid kernel, not a rescue path: a
    // plan that already has diagnostics keeps the ordinary-body fallback and
    // its messages, so `monad kernels` never says "structured" about a
    // kernel the subset rejected.
    let structured : Option String :=
        if List.is_empty diags then structured_text k shape else Option.none in
    { name := name, shape := shape, abi := kernel_abi shape, extract := extract,
        text := if List.is_empty diags then module_.text else "",
        structured_text := structured,
        diagnostics := diags }

/// The literal dims of the first call site, one per dim position. A site
/// with a non-literal dim yields nothing for it; `mono.mo` already reports
/// that as a `dim` diagnostic.
#[partial]
def first_site_dims (sites : List KernelCallSite) (positions : List I64) : List I64 := match sites {
    List.empty => List.empty,
    List.cons s _ => literal_args_at s.args positions,
}

#[partial]
def literal_args_at (args : List Term) (positions : List I64) : List I64 := match positions {
    List.empty => List.empty,
    List.cons i rest => match List.get i args {
        Option.some a => match int_literal_of a {
            Option.some v => List.cons v (literal_args_at args rest),
            Option.none => literal_args_at args rest,
        },
        Option.none => literal_args_at args rest,
    },
}

/// One kernel compiles to one function, so every call site must agree on
/// its dims; a site that disagrees with the first needs its own kernel.
#[partial]
def dim_agreement_diags (name : String) (sites : List KernelCallSite) (positions : List I64) (dims : List I64) : List KernelDiagnostic :=
    if List.any (fn (s : KernelCallSite) => Bool.not (same_dims (literal_args_at s.args positions) dims)) sites
    then [shape_diagnostic name "call sites pass different dimensions; one kernel has one static shape"]
    else List.empty

#[partial]
def same_dims (a : List I64) (b : List I64) : Bool := match a {
    List.empty => List.is_empty b,
    List.cons x xs => match b {
        List.empty => false,
        List.cons y ys => I64.beq x y && same_dims xs ys,
    },
}
