/// `#[kernel]` discovery and the kernel-subset checker.
///
/// ## What this module is for
///
/// `#[kernel]` is a *promise about a function's body*: it says the body is
/// inside a small, closed, first-order, allocation-free subset that the MLIR
/// backend (`codegen/src/kernel/`, `plans/bootstrapping/mlir-codegen.md`
/// Phase 2) can lower to `scf`/`arith`/`memref` and run on a CPU or a GPU.
/// This module is what makes that promise checkable, and it is the only thing
/// that makes it a promise at all.
///
/// ## Why the annotation is inert without this file
///
/// Attributes in Monad are an *open* set: `lang/src/` has no attribute
/// vocabulary, no validation, and no `kernel` string anywhere. A
/// `#[kernel] def f ...` therefore parses and compiles as an ordinary def
/// today, and the interpreter runs its body. That is a convenience -- it is
/// exactly what gives this plan its reference-body oracle, for free, from the
/// first minute -- but it also means the annotation currently *guarantees
/// nothing*: a kernel that performs IO, recurses, or is polymorphic is
/// accepted in silence. The rules below are what turn the annotation into a
/// rule, and the negative tests beside them are what keep the rules firing.
///
/// ## The subset, and which half this file owns
///
/// The plan's six rules split cleanly into two kinds, and saying so is worth
/// more than pretending they are uniform:
///
/// | Rule | Decidable from | Where |
/// |---|---|---|
/// | No `IO`/`Cmd` in the body | the def alone | **here** |
/// | No closures; all calls direct | the def alone | **here** |
/// | No `Forall` binders, empty constraints | the def alone | **here** |
/// | No recursion a trip count can be read off (a counted index walk only) | the def alone | **here**, with `loop.mo` |
/// | No GC allocation (`List`, boxed ADT construction) | the def alone | **here** |
/// | Dimensions literal at the call site | the CALL SITE | `mono.mo` (`dim` tag) -- NOT here |
///
/// The last row is the honest one: a kernel's trip count is a property of how
/// it was *called*, so no walk over its own body can decide it. The extractor
/// folds the literal at the call site (`mono.mo`), and `shape.mo` turns the
/// folded value into a `memref` dimension. Claiming this rule here would be
/// claiming a check that cannot fire.
///
/// ## Shape
///
/// `KernelDiagnostic` rather than a `TypeError`: these are *codegen* rules,
/// they live in `codegen/`, and the messages the plan specifies are phrased
/// about the kernel (`kernel 'foo' performs IO at ...`), not about types. A
/// `CodegenError` would be the wrong channel too -- that type is per-compile
/// and failure-branded, while a kernel produces a *list* of per-rule findings
/// that the `monad kernels` subcommand prints together.
///
/// ## Traversal discipline
///
/// Every walk here is hand-rolled over an explicit `value_children` rather than
/// routed through `term_map_children`, for two reasons: that function REBUILDS
/// (a listing walk wants the children, not a copy of the term with them
/// replaced), and a rule that runs per kernel should not pay for a rebuild.
/// `value_children` is also the one place that has to grow when `Term` gains a
/// variant -- the same maintenance point `free_names.mo` and `emit.mo` have.

use lang::types {
    Decl, Def, Literal, Term, binder_is_explicit, term_peel,
}
use lib::decls {def_attrs, def_body_term, def_name_str, def_param_chain_body, extract_defs}
use lang::checked {
    CheckedDecl, checked_decls_of_decls, checked_defs_to_defs,
}
use lib::attrs {find_attr_args}
use lib::free_names {collect_referenced_names}
use lib::kernel::loop {
    counted_walk_of_def, head_name, is_bind_name, is_erased_constructor, last_two, operands_of,
    value_children,
}
use lib::symbols {def_symbol_name}
use std::list {List.filter}

/// One reason a `#[kernel]` def is outside the subset.
///
/// A record rather than a rendered string, so a caller can group, count or
/// filter findings without re-parsing text -- `monad kernels` prints them, and
/// the Phase 2 extractor will refuse to emit for any kernel that has one.
/// `rule` is the stable identifier (tests and the CLI match on it), `detail`
/// names the offending thing, and `render` is what a user reads.
pub struct KernelDiagnostic {
    /// The kernel's own name, as written.
    kernel : String,
    /// A stable rule tag: `io` | `closure` | `polymorphic` | `recursive` |
    /// `alloc` | `dim` | `gpu` (the last two are CALL-SITE/TARGET properties
    /// -- `dim` is reported by `mono.mo` and `gpu` by `scalar.mo`'s grid
    /// mapping; see the module header's rule table).
    rule : String,
    /// The offending construct, or `""` when the rule is about the def as a
    /// whole (polymorphism, recursion).
    detail : String,
}

pub def KernelDiagnostic.of (kernel : String) (rule : String) (detail : String) : KernelDiagnostic :=
    KernelDiagnostic.mk kernel rule detail

/// The one-line message, in the plan's own shapes:
/// `kernel 'foo' performs IO at println`.
pub def KernelDiagnostic.render (d : KernelDiagnostic) : String :=
    String.concat_all ["kernel '", d.kernel, "' ", rule_message d.rule,
        (if String.is_empty d.detail then "" else String.concat (detail_separator d.rule) d.detail)]

/// How a detail is attached to a rule message. `recursive`'s detail is the
/// recogniser's REASON ("the step is not a literal"), which reads as
/// `... write a counted index walk: <reason>`; every other rule's detail names
/// a place or a construct, which reads as `at <detail>`.
def detail_separator (rule : String) : String :=
    if String.beq rule "recursive" || String.beq rule "gpu" then ": " else " at "

/// The half of the message after `kernel 'foo' `. Split out because a test
/// pins the prose, and the rule tag is not the prose.
def rule_message (rule : String) : String :=
    if String.beq rule "io" then "performs IO; kernels must be pure"
    else if String.beq rule "closure" then "captures a value; kernels must be first-order"
    else if String.beq rule "polymorphic" then "is polymorphic; kernels must be monomorphic"
    else if String.beq rule "recursive" then "is recursive; recursion is not a trip count -- write a counted index walk"
    else if String.beq rule "alloc" then "allocates; kernels must be allocation-free"
    else if String.beq rule "dim" then "is called with a non-literal dimension; kernels need static shapes"
    else if String.beq rule "gpu" then "cannot be mapped to a GPU grid"
    else String.concat rule " is not allowed in a kernel"

/// Is this def marked `#[kernel]`?
pub def is_kernel (d : Def) : Bool :=
    match find_attr_args "kernel" (def_attrs d) {
        Option.some _ => true,
        Option.none => false,
    }

/// Every `#[kernel]` def in `decl_list`, in declaration order.
///
/// Keeping discovery here means "what is a kernel" has exactly one answer in
/// the compiler: the extractor, the `monad kernels` subcommand and these
/// rules all read this list.
#[partial]
pub def extract_kernels (decl_list : List Decl) : List Def :=
    // Transitional (A3): `decls.mo` extracts from the checked family now,
    // while this module still takes the legacy list.
    let cds : List CheckedDecl := checked_decls_of_decls decl_list in
    checked_defs_to_defs (List.filter (fn d => is_kernel d) (extract_defs cds))

/// Every diagnostic for every kernel in `decl_list`, in declaration order.
#[partial]
pub def check_kernels (decl_list : List Decl) : List KernelDiagnostic :=
    check_kernels_go (extract_kernels decl_list)

#[partial]
def check_kernels_go (kernels : List Def) : List KernelDiagnostic := match kernels {
    List.empty => List.empty,
    List.cons d rest => List.append (check_kernel d) (check_kernels_go rest),
}

/// Every diagnostic for one kernel, in a fixed rule order -- io, closure,
/// polymorphic, recursive, alloc -- so a golden test over a def that breaks
/// three rules is stable, and so a reader sees the most structural problem
/// first.
///
/// The body read here is `def_param_chain_body`, NOT `def_body_term`, and the
/// difference is a bug this rule set shipped with: a parsed def's term is a
/// parameter LAMBDA CHAIN (`lam_parsed_params` wraps the written body in one
/// `Term.lam` per explicit parameter), so counting lambdas over
/// `def_body_term` counts the kernel's OWN PARAMETERS and reports one
/// `closure` diagnostic per parameter on a kernel containing no lambda at all.
/// `def_param_chain_body` peels exactly the parameter chain -- bounded by
/// `Def.params`, so a lambda that really is the body survives, which is what
/// `test_rule_closure_fires_on_a_lambda` exists to keep.
#[partial]
pub def check_kernel (d : Def) : List KernelDiagnostic :=
    let name : String := def_name_str d in
    let body : Term := def_param_chain_body d in
    List.append (io_diags name body)
        (List.append (closure_diags name body)
            (List.append (polymorphic_diags name d)
                (List.append (recursion_diags name d) (alloc_diags name body))))

// ─── rule 1: no IO ───────────────────────────────────────────────────
//
// A device has no host runtime, so an `IO`/`Cmd` value in a kernel body is
// unreachable by construction. The test is structural: an `IO.mk`, `IO.delay`
// or `Cmd.` reference anywhere in the body. Deliberately a NAME test rather
// than a type test -- an elaborated kernel body has no `IO` phantom to ask
// about, and a kernel is a small, first-order body where a name is precise
// enough to be actionable.

/// Names whose presence in a kernel body means "this performs IO". `IO.mk` and
/// `IO.delay` are the two ways an `IO A` is built; `Cmd` is the second effect
/// type the subset excludes. `IO.bind` is NOT here: a do-block is the subset's
/// sequencing form, the emitter lowers it, and `is_bind_name` is the one place
/// that decides which spellings are binds.
def io_names : List String := [
    "IO.mk", "IO.delay", "Cmd.run", "Cmd.perform",
]

#[partial]
def io_diags (kernel : String) (body : Term) : List KernelDiagnostic :=
    map_names kernel "io" (names_in body io_names)

/// One diagnostic per offending name, tagged with `rule`.
#[partial]
def map_names (kernel : String) (rule : String) (names : List String) : List KernelDiagnostic := match names {
    List.empty => List.empty,
    List.cons n rest =>
        List.cons (KernelDiagnostic.of kernel rule n) (map_names kernel rule rest),
}

// ─── rule 2: no closures ─────────────────────────────────────────────
//
// No function pointers exist in the emitted dialect, and a captured
// environment would need heap for the closure record. A `Term.lam` inside a
// kernel body is therefore rejected: a kernel is first-order. A lambda in a
// sub-expression (`List.map (fn x => ...)`) is caught by the same test, which
// is the intent -- it is exactly the closure the rule is about.

#[partial]
def closure_diags (kernel : String) (body : Term) : List KernelDiagnostic :=
    let n := lambda_count body 0 in
    if I64.beq n 0
    then List.empty
    else single kernel "closure" (String.concat (I64.to_string n) " lambda")

// ─── rule 3: monomorphic ─────────────────────────────────────────────
//
// The checker REJECTS polymorphism rather than specialising it: a general
// monomorphiser is its own plan, and putting one on this plan's critical path
// would double its size. So a kernel whose declared type has a non-explicit
// binder on its outer pi spine (`{A : Type}`, `{u : Universe}`) is refused, as
// is one carrying a class constraint.

#[partial]
def polymorphic_diags (kernel : String) (d : Def) : List KernelDiagnostic :=
    match d {
        Def.mk {name := _n, typ, term := _t, constraints, attrs := _a, vis := _v, ..} =>
            if polymorphic_type typ
            then single kernel "polymorphic" ""
            else if Bool.not (List.is_empty constraints)
            then single kernel "polymorphic"
                (String.concat (I64.to_string (List.length constraints)) " class constraint")
            else List.empty,
    }

def single (kernel : String) (rule : String) (detail : String) : List KernelDiagnostic :=
    List.cons (KernelDiagnostic.of kernel rule detail) List.empty

/// Whether a def type binds a non-explicit binder anywhere on its outer pi
/// spine -- i.e. `{A : Type}` or `{u : Universe}`.
#[partial]
def polymorphic_type (typ : Term) : Bool := match term_peel typ {
    Term.pi b _arg ret => if binder_is_explicit b then polymorphic_type ret else true,
    _ => false,
}

// ─── rule 4: no recursion a trip count can be read off ───────────────
//
// A termination proof is not a trip count (the plan's Decision 5): `scf.for`
// needs a closed-form bound, and `#[terminating]` shows only that a recursion
// halts. Kernels therefore permit exactly ONE recursion shape -- the counted
// index walk (`loop.mo` recognises it, `scalar.mo` lowers it to `scf.for`) --
// and every other self-reference is refused with the recogniser's reason.
//
// A kernel written as a wrapper calling a loop helper has no self-reference at
// all, so this rule is silent; `mono.mo` keeps the helper's body and reports an
// unreadable recursion reachable from the kernel.

#[partial]
def recursion_diags (kernel : String) (d : Def) : List KernelDiagnostic :=
    if Bool.not (self_referencing d)
    then List.empty
    else match counted_walk_of_def d {
        // The ONE permitted shape: a `#[terminating]` index walk whose base,
        // step and bound the emitter can read off the term.
        Result.ok _ => List.empty,
        Result.err e => single kernel "recursive" e.reason,
    }

/// Whether the def's body names the def's own symbol.
///
/// `def_name_str` (an llvm-symbol spelling) on the def side, and
/// `collect_referenced_names` on the body side, are the same name space --
/// exactly the pairing `codegen/src/decls.mo`'s reachability walk uses, and
/// for the same reason.
///
/// The body is `def_param_chain_body` for `check_kernel`'s reason: a
/// `collect_referenced_names` walk is binder-blind, so a lambda's ANNOTATION
/// (`fn (x : Thing) => ...`) contributes names too, and a kernel's own
/// parameter annotations are part of its signature, not its body. Reading the
/// unstripped term here would let a parameter's TYPE name the def itself and
/// report phantom recursion.
#[partial]
def self_referencing (d : Def) : Bool :=
    let own : String := def_name_str d in
    name_present own (collect_referenced_names (def_param_chain_body d) List.empty)

#[partial]
def name_present (name : String) (names : List String) : Bool := match names {
    List.empty => false,
    List.cons n rest => if String.beq n name then true else name_present name rest,
}

// ─── rule 5: no allocation ───────────────────────────────────────────
//
// No collector on a device, so a kernel may not construct a boxed value: no
// `List.cons`, no `Option.some`, no `String.from_list`, no constructor
// application, no struct literal. Two halves, because neither alone is enough:
// a NAME test catches the prelude constructors a kernel would reach for, and a
// STRUCTURAL test catches a `Term.con` / `Literal.struct_lit` the name test
// cannot see (a constructor application's name is `Con`-carried, not a `var`).
//
// `Buf` is the permitted storage and is NOT an allocation: every buffer is
// allocated by the HOST and passed in (the plan's Decision 3, destination
// passing), so a kernel writing through a `Buf` argument constructs nothing.

/// Constructor names that allocate. Not exhaustive over the prelude -- it is
/// the set a kernel would plausibly reach for, and the structural half below
/// catches the rest.
def allocating_names : List String := [
    "List.cons", "Option.some", "String.from_list",
]

#[partial]
def alloc_diags (kernel : String) (body : Term) : List KernelDiagnostic :=
    List.append (map_names kernel "alloc" (names_in body allocating_names))
        (structural_alloc_diags kernel body)

/// The structural half of rule 5: a constructor application or a surviving
/// struct literal anywhere in the body, reported as one finding.
///
/// `Literal.struct_lit` is the annotated form that survives best-effort
/// elaboration; the backends already reject every survivor fail-fast for a
/// different reason, so a kernel is not a special case here, just an earlier
/// report.
#[partial]
def structural_alloc_diags (kernel : String) (body : Term) : List KernelDiagnostic :=
    let n := alloc_count body 0 in
    if I64.beq n 0
    then List.empty
    else single kernel "alloc" (String.concat (I64.to_string n) " construction")

/// How many allocation-shaped nodes a term contains: a `Term.con` (which IS a
/// constructor application in an elaborated term) or an allocating literal.
///
/// The erased constructors are exempt: `Shared.of` builds a kernel's read
/// handle and `Unit.unit` is the pure base's payload, and neither reaches
/// MLIR at all (`loop.is_erased_ctor`). Without the exemption every write
/// loop reports one construction for its `Shared` handle.
#[partial]
def alloc_count (t : Term) (acc : I64) : I64 :=
    match term_peel t {
        Term.con c =>
            if is_erased_constructor c
            then alloc_count_all (value_children t) acc
            else alloc_count_all (value_children t) (acc + 1),
        Term.lit l => if lit_allocates l
            then alloc_count_all (value_children t) (acc + 1)
            else alloc_count_all (value_children t) acc,
        _ => alloc_count_all (value_children t) acc,
    }

#[partial]
def alloc_count_all (children : List Term) (acc : I64) : I64 := match children {
    List.empty => acc,
    List.cons c rest => alloc_count_all rest (alloc_count c acc),
}

/// Whether a literal builds a heap value. Only `struct_lit` does: `if_`/`match_`
/// are walkers whose children carry the answer, and a scalar literal is not a
/// construction.
def lit_allocates (l : Literal) : Bool := match l {
    Literal.struct_lit _fields _tn => true,
    _ => false,
}

/// How many CLOSURE lambdas the term contains -- the closure rule's count, kept
/// a count rather than a Bool because the message names it.
///
/// A lambda at the HEAD of an application spine is not a closure and is not
/// counted: it is the desugared form of `let x := v in rest`, which Monad
/// lowers to the beta-redex `(fn x => rest) v`. That lambda is applied
/// immediately and the reducer (`mono.mo`'s beta step) substitutes it away, so
/// no closure value ever exists -- while a lambda in ARGUMENT position
/// (`map f (fn x => ...)`) is exactly the first-class function value the rule
/// is about, and `detect.mo` cannot know whether the callee is inlinable, so it
/// must refuse it.
///
/// The distinction is POSITION, not reducibility, and that matters: measured
/// against the real front end on 2026-11-15, `def k (n : I64) : I64 := let i
/// := 0 in n` and `def k (a : I64) : I64 := map_i64 (fn (y : I64) => y) a`
/// BOTH reduce to zero lambdas once `extract_kernel` has inlined and
/// beta-reduced them -- so a test on the reduced body cannot tell the local
/// binding from the closure. Only the position can, and it is the honest one:
/// a head lambda never becomes a value by construction, an argument lambda
/// becomes one whenever the callee is not inlined.
#[partial]
def lambda_count (t : Term) (acc : I64) : I64 :=
    match term_peel t {
        Term.app _f _a => lambda_count_app t acc,
        Term.lam _b _typ _body => count_all (value_children t) (acc + 1),
        _ => count_all (value_children t) acc,
    }

/// An application whose HEAD is a lambda is a beta-redex: the lambda is not
/// counted, but its BODY is walked -- the continuation can contain a real
/// closure -- and so is every argument of the spine.
///
/// A BIND's continuation is the same shape one layer over: `Monad_IO_bind m
/// (fn x => rest)` is the desugared do-block, and its lambda is consumed by
/// the bind rather than stored. So the action and the continuation's BODY are
/// walked, and the continuation lambda itself is not counted. Without this,
/// every write kernel would report one `closure` per store.
#[partial]
def lambda_count_app (t : Term) (acc : I64) : I64 :=
    match term_peel (spine_head t) {
        Term.lam _b _typ body => count_all (List.cons body (spine_args t List.empty)) acc,
        _ =>
            if is_bind_name (head_name (spine_head t))
            then lambda_count_bind t acc
            else count_all (value_children t) acc,
    }

/// A bind spine: walk the action and the continuation lambda's body, without
/// counting the continuation lambda. `last_two` finds them even when the head
/// carries a leading dictionary argument.
#[partial]
def lambda_count_bind (t : Term) (acc : I64) : I64 := match last_two (operands_of t) {
    Option.none => count_all (value_children t) acc,
    Option.some p => match p {
        Pair.pair action cont => match term_peel cont {
            Term.lam _b _typ body => count_all (List.cons action (List.cons body List.empty)) acc,
            _ => count_all (value_children t) acc,
        },
    },
}

/// The head of an application spine: the function part with every argument
/// stripped, so `((f a) b)` yields `f`.
#[partial]
def spine_head (t : Term) : Term := match term_peel t {
    Term.app f _a => spine_head f,
    _ => t,
}

/// Every argument of an application spine, in any order (the count does not
/// care).
#[partial]
def spine_args (t : Term) (acc : List Term) : List Term := match term_peel t {
    Term.app f a => spine_args f (List.cons a acc),
    _ => acc,
}

#[partial]
def count_all (children : List Term) (acc : I64) : I64 := match children {
    List.empty => acc,
    List.cons c rest => count_all rest (lambda_count c acc),
}

// ─── shared: name collection over a body ─────────────────────────────

/// Every name in `body` that appears in `wanted`, in body order.
///
/// `collect_referenced_names` is the binder-blind over-approximation
/// `free_names.mo` documents, and that is correct here deliberately: a kernel
/// is rejected for *mentioning* `List.cons`, and a mention shadowed by a local
/// binder is not a false positive worth risking a miss for.
#[partial]
def names_in (body : Term) (wanted : List String) : List String :=
    filter_names (collect_referenced_names body List.empty) wanted

#[partial]
def filter_names (names : List String) (wanted : List String) : List String := match names {
    List.empty => List.empty,
    List.cons n rest =>
        if name_present n wanted
        then List.cons n (filter_names rest wanted)
        else filter_names rest wanted,
}

// ─── the summary `monad kernels` prints ──────────────────────────────

/// One kernel's verdict: its name and its diagnostics.
pub struct KernelVerdict {
    kernel : String,
    diagnostics : List KernelDiagnostic,
}

pub def KernelVerdict.of (d : Def) : KernelVerdict :=
    KernelVerdict.mk (def_name_str d) (check_kernel d)

pub def KernelVerdict.ok (v : KernelVerdict) : Bool := List.is_empty v.diagnostics

/// One line per kernel, newline-terminated: `ok <name>`, or `FAIL <message>`
/// for the FIRST rule that failed.
///
/// The first rule rather than all of them, because this is the summary a
/// script reads; a caller that wants the full list has
/// `KernelVerdict.diagnostics` directly.
#[partial]
pub def render_verdicts (verdicts : List KernelVerdict) : String := match verdicts {
    List.empty => "",
    List.cons v rest => String.concat (render_verdict_head v) (String.concat "\n" (render_verdicts rest)),
}

def render_verdict_head (v : KernelVerdict) : String :=
    if KernelVerdict.ok v
    then String.concat "ok    " v.kernel
    else String.concat "FAIL  " (first_rendered v.diagnostics)

def first_rendered (ds : List KernelDiagnostic) : String := match ds {
    List.empty => "",
    List.cons d _ => KernelDiagnostic.render d,
}
