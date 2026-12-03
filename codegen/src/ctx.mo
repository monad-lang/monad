/// `CodegenCtx` -- the state threaded through term compilation -- and
/// the tables it carries.
///
/// Extracted from `codegen/emit.mo` so that the two consumers of
/// `fresh_temp`/`fresh_label` can be separate modules: without a shared
/// home for the context, `codegen.tco`'s tail-call rewrite and
/// `emit`'s term compiler would each need the other's names and could
/// not be split at all.
///
/// `arities` are keyed by `def_symbol_name`
/// (`codegen.symbols`); `ctor_tags`/`ctor_arities` are keyed in
/// CONSTRUCTOR space, which is a different namespace -- see
/// `constructor_tag` in `emit` for the three key shapes it uses.
use llvm::strmap {str_map_empty, str_map_insert, str_map_lookup}
use std::list {}
use lib::ownership {DropBinding, DropPlan, OwnershipTables}
use lib::decls {elim_inductive_find, elim_inductive_table}
use lang::types {
    DebugName, Identifier, Location, ModulePath, NamePath, Term,
    binder_is_explicit, binder_name, term_peel,
}
use lang::checked {
    Checked.Def, Checked.Inductive, Checked.Param, Checked.Struct, Checked.param_many,
    Checked.identifier_of_name_path,
}
use llvm::ir {DbgLoc, LLVMInstruction, LLVMValue}
use lib::symbols {def_symbol_name, extract_base_name, symbol_identifier}
use lang::name_text {unqualify_def_name}
use lang::types {id_eq}
use std::map {HashMap}
use lib::kernel::host {KernelAbi}

pub struct LocalBinding {
    name : Identifier,
    val : LLVMValue,
}

pub struct CodegenCtx {
    locals : List LocalBinding,
    next_temp : I64,
    next_label : I64,
    /// Each top-level def's own known arity (its param count, i.e. the
    /// number of leading `Term.lam`s in its body) keyed by the SAME
    /// `llvm_name` a bare `Term.var` reference to it would compute
    /// (`def_symbol_name` of its module-qualified name) -- built once
    /// per module compile (`build_arity_table`) so `Term.var`'s
    /// value-position case (Phase 0 of the dictionary-passing plan, see
    /// plans/bootstrapping/self-hosted-compiler.md) can tell an arity-0
    /// def (still an eager 0-arg call, unchanged) from an arity>0 def (now
    /// boxed via `alloc_closure` instead of miscompiling as a 0-arg call
    /// to a function that isn't one). A `HashMap` (not a `List`), mirroring
    /// `ctor_tags` -- looked up once per `Term.var` reference across a
    /// whole compile, the same shape that already made `ctor_tags`/
    /// `filter_reachable`'s HashMap conversions decisive wins.
    arities : HashMap String I64,
    ctor_tags : HashMap String I64,
    /// Mirrors `ctor_tags` exactly (same keying, same build site) but
    /// for each user-defined constructor's field count instead of its
    /// tag -- see `constructor_arity`'s own doc comment for why this is
    /// needed.
    ctor_arities : HashMap String I64,
    /// Every declared TYPE's own value-position representation: its
    /// symbol -> the inert sort level a runtime reference to it stands
    /// for (always 0; the value is opaque to every consumer). A type
    /// argument (`idT I64 5`) reaches codegen as an ordinary `Term.var`,
    /// and nothing defines a symbol for `I64` -- without this table the
    /// value-position fallback emitted a call to that undefined symbol.
    /// Keyed like `arities` (`def_symbol_name`), plus the bare alias a
    /// unit-test or unqualified caller carries. A real def of the same
    /// symbol always wins -- see `ctx_lookup_type_level`.
    type_levels : HashMap String I64,
    /// The position in force while compiling a term, set when
    /// `compile_db_term_ir` enters a `Term.ctx` and restored on the way
    /// out. `none` whenever locations are off, and whenever a term
    /// carries none -- a synthesized node, or one under a placement rule
    /// that keeps wrappers away (R1/R2/R3, see `lower_parse.mo`).
    ///
    /// Read at instruction emission, where it becomes a `loc_marker`.
    current_loc : Option DbgLoc,
    /// Maps each `#[extern "c" ...]` def's own `llvm_name` (the same
    /// keying as `arities`) to the distinct LLVM function name of its
    /// ABI-adapting wrapper (`monad_extern_<llvm_name>`). The wrapper
    /// MUST NOT share the def's name: the C symbol the wrapper calls
    /// (the extern's `link_name`, which defaults to the def's own name)
    /// would otherwise collide with the wrapper's own definition. Built
    /// once per module compile (`build_extern_wrapper_table`) and
    /// consulted by every call site that references a top-level def by
    /// name (`resolve_call_name`), so Monad calls reach the wrapper while
    /// the wrapper's inner call reaches the real C symbol.
    extern_wrappers : HashMap String String,
    /// The whole-program ownership verdict, or `none` in the default build.
    /// Every constructor allocation site and drop decision consults this one
    /// table, so the two halves of the analysis cannot disagree (I2).
    ownership : Option OwnershipTables,
    /// The def currently being compiled, when ownership is on. Bind sites
    /// consult it by binder name; `none` inside a lifted lambda (a separate
    /// function, whose binders are not the def's).
    drop_plan : Option DropPlan,
    /// 0 in straight-line code, > 0 inside an if/match/io-bind arm. Only
    /// entry-block-dominating bindings may be dropped at a def exit, so a
    /// branch-scoped bind never gets a drop.
    branch_depth : I64,
    /// Values eligible for a drop at every reachable exit of the current
    /// function, innermost first.
    drops : List DropBinding,
    /// The program's inductives, for compiling a `Term.elim`
    /// (`elim_inductive_table`).
    inductives : HashMap String Checked.Inductive,
    /// Each `#[kernel]` def whose MLIR object the link will supply, keyed
    /// by `def_symbol_name`, with its C ABI. Empty unless the driver
    /// compiled the kernels first (`ctx_with_kernels`); a kernel absent
    /// here compiles as its ordinary body.
    kernels : HashMap String KernelAbi,
}

pub struct CtxStrPair {
    ctx : CodegenCtx,
    str : String,
}

/// `(ctx, instrs, vals)` triple for helpers that must thread the ctx
/// while producing both instructions and a value list -- e.g.
/// `extern_call_args`, which emits each extern wrapper param's ABI
/// bitcast as its own instruction AND returns the call-argument values.
struct CtxInstrsVals {
    ctx : CodegenCtx,
    instrs : List LLVMInstruction,
    vals : List LLVMValue,
}

/// `(ctx, instrs, val)` for a cast CHAIN -- one or two instructions whose
/// last temp is the value to use. The extern ABI casts need this shape:
/// some conversions are two-step (`f32` params: `trunc i64 -> i32` then
/// `bitcast i32 -> float`), and LLVM allows no inline cast in a call
/// argument or a `ret`.
struct CtxInstrsVal {
    ctx : CodegenCtx,
    instrs : List LLVMInstruction,
    val : LLVMValue,
}

/// The LLVM function name a call site should target for a top-level def
/// referenced by `llvm_name` -- the def's own name for ordinary defs,
/// the ABI-adapting wrapper's distinct name (`monad_extern_<llvm_name>`)
/// for `#[extern "c" ...]` defs. Every call site that emits a call/reference
/// to a top-level def by name must go through this, or an extern def's call
/// would target the C symbol directly (wrong ABI) instead of the wrapper
/// that adapts it.
#[partial]
def resolve_call_name (c : CodegenCtx) (llvm_name : String) : String :=
    match str_map_lookup llvm_name c.extern_wrappers {
        Option.some wrapper_name => wrapper_name,
        Option.none => llvm_name,
    }

/// `arities` -- see `CodegenCtx`'s own doc comment. Callers with a real
/// `List Def` in scope should build one via `build_arity_table` instead
/// of passing `empty_arities` (an empty table just means every bare
/// global reference falls back to today's eager-0-arg-call behavior --
/// correct only for genuinely 0-arity defs).
#[partial]
def empty_ctx (arities : HashMap String I64) (ctor_tags : HashMap String I64) (ctor_arities : HashMap String I64) (extern_wrappers : HashMap String String) (type_levels : HashMap String I64) : CodegenCtx :=
    { locals := List.empty, next_temp := 0, next_label := 0, arities := arities, ctor_tags := ctor_tags, ctor_arities := ctor_arities, current_loc := Option.none, extern_wrappers := extern_wrappers, type_levels := type_levels, ownership := Option.none, drop_plan := Option.none, branch_depth := 0, drops := List.empty, inductives := str_map_empty, kernels := str_map_empty }

/// Route each listed kernel to its host stub: calls reach
/// `monad_extern_<name>` (the table extern wrappers use), and
/// `compile_db_def_ir` emits the stub plus the `<name>__ref` body.
#[partial]
def ctx_with_kernels (c : CodegenCtx) (kernels : List (Pair String KernelAbi)) : CodegenCtx := match kernels {
    List.empty => c,
    List.cons entry rest => match entry {
        Pair.pair name abi =>
            ctx_with_kernels
                { c with kernels := str_map_insert name abi c.kernels,
                    extern_wrappers := str_map_insert name (String.concat "monad_extern_" name) c.extern_wrappers }
                rest,
    },
}

/// Turn ownership on for a module compile. The caller
/// (`compile_loaded_modules_to_ir_with_debug`) computes the tables once for
/// the whole program.
#[partial]
def ctx_with_ownership (c : CodegenCtx) (t : OwnershipTables) : CodegenCtx :=
    { c with ownership := Option.some t }

/// Make the program's inductives available to `Term.elim` compilation.
#[partial]
def ctx_with_inductives (c : CodegenCtx) (inds : List Checked.Inductive) : CodegenCtx :=
    { c with inductives := elim_inductive_table inds }

/// The inductive an `Elim` names.
#[partial]
def ctx_find_inductive (c : CodegenCtx) (name : NamePath) : Option Checked.Inductive :=
    elim_inductive_find c.inductives name

/// Bind a local whose value the current def's plan says to drop at exit.
#[partial]
def ctx_bind_local_drop (c : CodegenCtx) (name : Identifier) (val : LLVMValue) (drop_fn : String) : CodegenCtx :=
    let binding : LocalBinding := LocalBinding.mk name val in
    let d : DropBinding := DropBinding.mk name val drop_fn in
    { c with locals := List.cons binding c.locals, drops := List.cons d c.drops }

/// Enter an if/match/io-bind arm: a binding made here is not guaranteed to
/// dominate the function's exits, so it never gets a drop in v1.
#[partial]
def ctx_enter_branch (c : CodegenCtx) : CodegenCtx := { c with branch_depth := c.branch_depth + 1 }

/// Leave a branch, restoring the depth the enclosing expression had.
#[partial]
def ctx_leave_branch (c : CodegenCtx) (depth : I64) : CodegenCtx := { c with branch_depth := depth }

/// Convert a captured source position to the minimal
/// `llvm.ir.DbgLoc` shape `LLVMFunction.dbg_loc` expects.
/// (The v1 name-keyed fallback table this used to serve --
/// `dbg_loc_for`/`dbg_loc_for_unqualified`, keyed by bare source name
/// -- is gone: since stage 6 a function's own location is the
/// `Term.ctx` wrapper on its body, so there is no table to miss.)
#[partial]
def dbg_loc_of_location (loc : Location) : Option DbgLoc := match loc {
    Location.mk _offset line column => Option.some (DbgLoc.mk line column),
}

#[partial]
def fresh_temp (c : CodegenCtx) : CtxStrPair :=
    let name := String.concat "t" (I64.to_string c.next_temp) in
    let c2 : CodegenCtx := { c with next_temp := c.next_temp + 1 } in
    CtxStrPair.mk c2 name

#[partial]
def fresh_label (c : CodegenCtx) (prefix : String) : CtxStrPair :=
    let name := String.concat prefix (String.concat "_" (I64.to_string c.next_label)) in
    let c2 : CodegenCtx := { c with next_label := c.next_label + 1 } in
    CtxStrPair.mk c2 name

#[partial]
def ctx_bind_local (c : CodegenCtx) (name : Identifier) (val : LLVMValue) : CodegenCtx :=
    let binding : LocalBinding := LocalBinding.mk name val in
    { c with locals := List.cons binding c.locals }

#[partial]
def ctx_lookup_local (c : CodegenCtx) (name : Identifier) : Option LLVMValue := lookup_binding c.locals name

/// Looks up `name`'s constructor tag from `c`'s own dynamically-built
/// table (`build_constructor_tag_map`) -- the fallback `is_constructor_
/// var_dyn`/`constructor_tag_dyn` use for anything not in the hardcoded
/// builtin list.
#[partial]
def ctx_lookup_ctor_tag (c : CodegenCtx) (name : String) : Option I64 := str_map_lookup name c.ctor_tags

#[partial]
def ctx_lookup_ctor_arity (c : CodegenCtx) (name : String) : Option I64 := str_map_lookup name c.ctor_arities

/// Rebuilds `c` with an EMPTY `locals` list, preserving `next_temp`/
/// `next_label`/`arities`. Used when entering a freshly-lifted
/// function's own body (`compile_db_lam_ir`) -- the OUTER function's
/// locals must not leak through as stale cross-function SSA references
/// (this is the closure-free-variable-capture fix's actual correctness
/// backbone, not just an optimization: `ctx_bind_local` alone only
/// PREPENDS to whatever locals list it's handed, it never resets one --
/// so without this, a lifted function's ctx still carries every binding
/// visible in its ENCLOSING function, and a free-variable reference
/// inside the lifted body would silently "succeed" via `ctx_lookup_local`
/// against a register — `parm_`/`var_` — that belongs to the outer
/// function and doesn't exist in the lifted one at all, which is
/// exactly the `llc: use of undefined value` bug this whole fix exists
/// for). Only the lambda's own param and its explicitly rebuilt
/// captures (`build_get_env_instrs`) should be visible inside.
#[partial]
def ctx_reset_locals (c : CodegenCtx) : CodegenCtx :=
    { c with locals := List.empty, drops := List.empty, drop_plan := Option.none, branch_depth := 0 }

/// The other half of `ctx_reset_locals`: after compiling a lifted
/// function's own body (`compile_db_lam_ir`) with a reset-and-rebuilt
/// `locals` list (the lambda's own param + its captures ONLY), the ctx
/// handed back to the ENCLOSING function's own ongoing compilation must
/// have its ORIGINAL locals restored -- `outer`'s own `locals`, i.e.
/// whatever was visible right before this lambda was compiled -- while
/// still carrying forward `inner`'s updated `next_temp`/`next_label`
/// counters (so the enclosing function's own subsequent fresh names
/// don't collide with names already used inside the lifted function).
/// Confirmed as a real, distinct bug via a direct repro: without this,
/// a SECOND lifted lambda compiled later in the SAME enclosing
/// function's body (e.g. a do-block's own trailing `pure hole`
/// continuation, itself its own `compile_db_lam_ir` call, compiled
/// right after an EARLIER nested do-block's own lambda already reset
/// the ctx) silently loses every local bound BEFORE that first lambda
/// (a `let n := 5` two statements up) -- its own free-variable capture
/// then finds `n` nowhere in `ctx_lookup_local` at all (not even as a
/// missed-capture bug; the outer LOCAL BINDING itself is gone from the
/// ctx by this point), so `n` gets treated as an unknown GLOBAL name
/// instead and silently miscompiles into a bogus 0-arg call
/// (`call i64 @n()`, `llc: use of undefined value '@n'`).
#[partial]
def ctx_restore_locals (outer : CodegenCtx) (inner : CodegenCtx) : CodegenCtx :=
    { inner with locals := outer.locals, drops := outer.drops, drop_plan := outer.drop_plan, branch_depth := outer.branch_depth }

/// Looks up a global's own known arity by its already-mangled
/// `llvm_name` (see `CodegenCtx.arities`'s doc comment). `Option.none`
/// for any name not in the table -- a name genuinely absent from the
/// compiled module's own def list (shouldn't happen for a real reachable
/// reference) as well as for a module compiled via `empty_ctx
/// empty_arities` (no table built) both fall back safely to the
/// pre-Phase-0 eager-0-arg-call behavior at the one call site that reads
/// this (`compile_db_term_ir`'s `Term.var` value-position case) --
/// correct for 0-arity defs, and no worse than before Phase 0 for
/// anything else. A direct `str_map_lookup` -- this table is built ONCE
/// per module compile and looked up once per `Term.var` reference across
/// the whole compiled program, the same shape `ctor_tags`/
/// `filter_reachable` already measured as a decisive HashMap win over a
/// `List`+linear-scan at this corpus's scale.
#[partial]
def ctx_lookup_arity (c : CodegenCtx) (llvm_name : String) : Option I64 := str_map_lookup llvm_name c.arities

/// The inert sort level a TYPE NAME stands for in runtime value position,
/// or `none`. A real def of the same symbol always wins: the arity table
/// already proves one is defined and callable, which is what keeps a
/// constructor/def that happens to share a spelling with a type from
/// being rewritten. See `CodegenCtx.type_levels`.
///
/// A reference can reach codegen under a DIFFERENT qualification than the
/// declaration: a body written `I64` is qualified to `prelude::I64` by the
/// checker's own spelling, while the inductive declares under its module
/// path. So an exact miss falls back to the bare name (`I64`), which the
/// table also carries. Every entry is level 0, so a same-bare-name
/// collision across modules cannot change the value.
#[partial]
def ctx_lookup_type_level (c : CodegenCtx) (llvm_name : String) : Option I64 :=
    match ctx_lookup_arity c llvm_name {
        Option.some _ => Option.none,
        Option.none =>
            match str_map_lookup llvm_name c.type_levels {
                Option.some level => Option.some level,
                Option.none => str_map_lookup (extract_base_name (unqualify_def_name llvm_name)) c.type_levels,
            },
    }

/// Builds the arity table `empty_ctx` needs from a module's own `List
/// Def`, keyed by the exact same `llvm_name` `compile_db_def_ir` gives
/// each def's own compiled LLVM function (`def_symbol_name` of its
/// module-qualified name) -- callers (`compile_db_decls_ir`/
/// `compile_db_module`) always have the full `List Def` in scope before
/// compiling any of them, so this runs once per module compile, not per
/// reference.
#[partial]
def build_arity_table (defs : List Checked.Def) : HashMap String I64 := build_arity_table_go defs str_map_empty

#[partial]
def build_arity_table_go (defs : List Checked.Def) (acc : HashMap String I64) : HashMap String I64 := match defs {
    List.empty => acc,
    List.cons d rest =>
        match d {
            Checked.Def.mk {name, typ, term := term_, constraints, attrs, vis := _vis, ..} =>
                let llvm_name := def_symbol_name name in
                let arity := List.length (collect_db_params term_) in
                build_arity_table_go rest (str_map_insert llvm_name arity acc),
        },
}

/// Builds `type_levels` from the module's own declared types -- every
/// `Inductive` and every `Struct`, keyed by the SAME `llvm_name` a
/// value-position `Term.var` computes (`def_symbol_name` of the
/// qualified name), plus the bare alias an unqualified reference
/// carries. Every value is 0: a type name used as a value is inert, and
/// no consumer reads its level. Built once per module compile, beside
/// `build_arity_table`.
#[partial]
def build_type_level_table (inds : List Checked.Inductive) (structs : List Checked.Struct) : HashMap String I64 :=
    build_type_level_table_structs structs (build_type_level_table_go inds str_map_empty)

#[partial]
def build_type_level_table_go (inds : List Checked.Inductive) (acc : HashMap String I64) : HashMap String I64 := match inds {
    List.empty => acc,
    List.cons ind rest =>
        match ind {
            Checked.Inductive.mk name _params _typ _ctors _attrs _vis =>
                build_type_level_table_go rest (insert_type_level (def_symbol_name name) acc),
        },
}

#[partial]
def build_type_level_table_structs (structs : List Checked.Struct) (acc : HashMap String I64) : HashMap String I64 := match structs {
    List.empty => acc,
    List.cons s rest =>
        match s {
            Checked.Struct.mk name _fields _attrs _vis =>
                build_type_level_table_structs rest (insert_type_level (symbol_identifier (Checked.identifier_of_name_path name)) acc),
        },
}

/// One type's two keys: its qualified symbol and the bare spelling an
/// unqualified reference (or a unit-test fixture) carries.
#[partial]
def insert_type_level (symbol : String) (acc : HashMap String I64) : HashMap String I64 :=
    let bare := extract_base_name (unqualify_def_name symbol) in
    str_map_insert bare 0 (str_map_insert symbol 0 acc)

/// (The v1 def-name -> `Location` table built here -- `build_debug_locs`
/// -- is gone: since stage 6 a function's own location is the `Term.ctx`
/// wrapper on its body, which every located def carries by construction,
/// so there is no table to build and no second file read to feed it.)

#[partial]
def lookup_binding (bindings : List LocalBinding) (name : Identifier) : Option LLVMValue := match bindings {
    List.empty => Option.none,
    List.cons b rest =>
        match b {
            { name := lname, val := lval } =>
                if id_eq lname name
                then Option.some lval
                else lookup_binding rest name,
        },
}

/// Collect lambda params from a de Bruijn Term body.
/// Strips `Term.lam` prefixes and quantifier prefixes, and returns a Param
/// for each `lam`.
// Peels. This walk derives a compiled function's PARAMETER COUNT by
// counting `Term.lam`s, so a location wrapper interposed between two lams
// truncates the list and emits a function with the wrong arity -- which
// `llc` accepts and the linker does not. Placement rule R2 says a wrapper
// never lands here; this peels anyway, because one call is cheap and the
// failure is not.
#[partial]
def collect_db_params (term_ : Term) : List Checked.Param := match term_peel term_ {
    Term.lam dbg typ body =>
        let name : Identifier := match binder_name dbg {
            DebugName.named id => id,
            DebugName.unnamed => Identifier.id "x",
        } in
        let param_ := Checked.param_many name typ in
        List.cons param_ (collect_db_params body),
    // A quantifier is stripped exactly as the old `Term.forall` arm
    // stripped it; an EXPLICIT binder is not, matching the old catch-all.
    // That distinction is the point: this walk derives a compiled function's
    // PARAMETER COUNT from `Term.lam`s, so an arrow counted as one would
    // emit a function with the wrong arity.
    Term.pi b _dom body =>
        if binder_is_explicit b then List.empty else collect_db_params body,
    _ => List.empty,
}
