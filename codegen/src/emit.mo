use std::path {Path}
use llvm::strmap {str_map_empty, str_map_insert, str_map_lookup}
use std::bench {Bench.now, Bench.report_since}
// `str_map_*` below is a `std.map` `HashMap String V`, so this module
// names `HashMap` like any other import. It used to be an empty import,
// to stay clear of a suspected instance/dictionary-resolution bug in
// naming `std.map`'s exports — see `lang/scope.mo`'s comment on the same
// line, and std/map_tests.mo's note for why the suspicion is gone.
use std::map {HashMap}
use std::list {List.any, List.contains_by, List.dedup_by, List.intercalate}
use lang::mote {Mote.toolchain_root}
use lang::types {
    AttrArg, Attribute, Binder, Con, DebugName, Decl, Def, Elim, Identifier,
    Inductive, Literal, LocalScope, Location, MatchCase, ModulePath, Multiplicity,
    NamePath, Native, Param, Scope, ScopeData, Struct, StructField,
    StructLitField, Term, TypeConstraint, UseFilter, UseItem, Visibility,
    binder_is_explicit, binder_name, binder_named, char_to_string, concrete, empty_attrs,
    group, i64, id_eq,
    ident, param_many, sentinel, show_identifier, show_module_path, show_name_path, term_peel,
    Cubical, face_eq0, face_eq1, hcomp, i0, i1, ijoin, imeet, ineg, interval,
    is_one, it_is_one, pathp, transp, glue, glue_elim, glue_intro, system,
}
use llvm::ir {
    DbgLoc, LLVMBasicBlock, LLVMDeclaration, LLVMFunction, LLVMGlobal,
    LLVMInstruction, LLVMModule, LLVMType, LLVMValue, NativeOp, ParamPair,
    PhiPair, emit_module, llvm_symbol_ref, llvm_value_type, show_llvm_type
}
use runtime::natives {runtime_native_functions}
use lib::validate {
    build_defined_symbol_set, collect_call_targets, missing_call_targets,
    strip_db_lams, validate_export_defs, validate_no_colliding_def_symbols,
    report_elab_stats, validate_no_surface_forms,
    validate_elims_well_formed,
    validate_no_monad_externs, validate_no_unwired_natives,
    validate_native_declaration_scope,
    validate_native_target_availability, validate_has_main,
}
use lib::ctors {
    bare_ctor_tag, build_constructor_arity_map,
    build_constructor_arity_map_with_structs, build_constructor_tag_map,
    builtin_ctor_arities, builtin_ctor_tags, constructor_arity, constructor_tag,
    ctor_composite_key, is_constructor_var,
}
use lib::natives {
    NativeWrapKind, lookup_native, lookup_native_any,
    native_op_table, native_runtime_fn_name, runtime_declarations,
    runtime_declarations_for, runtime_declarations_for_with_ownership,
}
use llvm::target {TargetKind, CrateType, pointer_bits_of}
use lib::decls {
    build_def_name_map, def_name_str, export_names,
    elim_inductives, export_pairs, export_roots, extract_classes, extract_defs, extract_inductives,
    extract_structs, filter_reachable_decls, reachable_defs_from,
}
use lib::tco {apply_self_tco}
use lib::static_dispatch {maybe_fold_static_dicts}
use lib::inline_embed {maybe_embed_inline}
use lib::qualify {qualified_def_name_str, qualify_modules}
use lib::free_names {collect_referenced_names, free_names_of_term}
use lang::typecheck::traverse {term_map_children}
use lang::elim_lower {ElimArm, bool_branches, elim_arms}
use lib::ctx {
    CodegenCtx, CtxInstrsVal, CtxInstrsVals, CtxStrPair, LocalBinding,
    build_arity_table, build_type_level_table, collect_db_params, ctx_bind_local,
    ctx_bind_local_drop, ctx_enter_branch, ctx_leave_branch, ctx_with_ownership,
    ctx_lookup_arity, ctx_lookup_ctor_arity, ctx_lookup_ctor_tag, ctx_lookup_local,
    ctx_lookup_type_level, ctx_reset_locals, ctx_restore_locals, dbg_loc_of_location,
    ctx_find_inductive, ctx_with_inductives, ctx_with_kernels, empty_ctx, fresh_label, fresh_temp, lookup_binding,
    resolve_call_name
}
use lib::kernel::build {CompiledKernel, default_kernel_build_options, compile_kernels}
use lib::kernel::host {KernelAbi, KernelAbiParam}
use lib::kernel::plan {KernelPlan, plan_kernels}
use lib::kernel::mono {id_text}
use lib::ownership {
    DropBinding, DropPlan, OwnershipMode, OwnershipTables, alloc_fn_for_ctor,
    bare_name_string, classify_program, drop_fn_for_type, drop_plan_empty, drop_plan_for,
    insert_drops_before_rets, ownership_mode_of_env, ownership_mode_on,
    ownership_tables_empty,
    plan_def,
}
use lib::symbols {
    bare_modpath, def_symbol_name, ends_with_main, extract_base_name,
    bare_npath, mangle_identifiers, name_path_to_str, module_path_to_str,
    ref_symbol_name,
    replace_dots_with_underscores, symbol_identifier,
}
use lang::name_text {unqualify_def_name}
use lib::attrs {find_attr_args, find_named_arg}
// The cdylib contract emitter (`plans/implementations/abi-contract.md` Phase 4).
// Imported by its BRACE items, never as `contract_emit.contract_of` at a use
// site: this tree does not resolve qualified term references (`AGENTS.md`).
use lib::contract_emit {
    ExportReturn, add_contract_export, contract_of, export_returns,
}
// The two pieces of the contract algebra this file itself names: the type the
// helper returns, and the renderer whose output is the text the artifact embeds.
use contract::contract {Contract, Contract.render}
use lang::elaborate {names_of_decls}
use lib::errors {CodegenError}
use lang::checked {
    Checked.Class, Checked.Decl, Checked.Def, Checked.Inductive, Checked.InductConstructor,
    Checked.Param, Checked.Struct, Checked.StructField, Checked.Table, Checked.decls_of_decls,
    Checked.inductive_to_inductive, Checked.table_of_decls, Checked.validate_table,
}
use lib::util {
    dedup_idents, dedup_idents_go, drop_last_instr,
    ident_in_list, join_semicolon_msgs
}
use lang::module {
    BestEffortElab, LoadedModules, ModuleInfo, PreparedDecls, bench_step, best_effort_decls,
    best_effort_errors, best_effort_failed, checked_decl_display_name,
    elaborate_def_typs, elaborate_module_decls_best_effort,
    elaborate_module_decls_reporting, get_loaded_all, get_loaded_main,
    module_decl_groups_unfiltered, prepare_decl_groups,
    resolve_open_aliases_in_modules
}
use lang::scope {
    alias_map_empty, alias_map_insert, alias_map_lookup,
    collect_open_aliases, modpath_eq,
    scope_find_inductive, resolve_open_alias_decls,
    strip_all_leading_binders, validate_no_unresolved_class_calls,
}
// Shared with the type checker's own struct-literal path
// (`type_check_struct_lit`): reusing its head-name/param-order helpers
// here keeps this pass's resolution identical to the checker's rather
// than a parallel reimplementation that can drift. No module-graph
// cost: `lang.module` (already imported above) already pulls
// `lang.typecheck.infer`, and nothing in `lang.typecheck.*` imports
// codegen, so this adds no cycle.
use lang::typecheck::infer {type_head_name, struct_lit_build_args, struct_lit_con_name}
// The do-bind head's spelling convention, shared with the usage analysis
// rather than restated here (`spine_head_name` peels `Term.ctx` and the
// application spine).
use lang::typecheck::usage {spine_head_name}
// `--verbose` stage-start trace + the red "FAILED at stage" lines
// (`lang/log` -- helpers gate on `verbose` themselves; the fail lines
// are ungated, printing in both modes as they did before).
use std::log {fail_line, stage}
use parsec::core {Text}

open IO {println, get_env}
open LLVMType {i1_, i8_, i32_, i64_, f32_, f64_, ptr, void}
open LLVMValue {
    add, alloc_closure, alloc_constructor, bitcast, bool_, call, gep, global_,
    icmp_eq, icmp_ne, icmp_sgt, icmp_slt, int32_, int_, inttoptr, load, mul, native_op,
    parm_, phi, ptrtoint, sdiv, sext, sub, trunc, typed, var_, void_val, zext,
}

pub type CompileResult {
    ok (ctx : CodegenCtx) (instrs : List LLVMInstruction) (val : LLVMValue) (blocks : List LLVMBasicBlock) (funcs : List LLVMFunction) (globals : List LLVMGlobal),
}

#[partial]
def empty_arities : HashMap String I64 := str_map_empty

/// The `entry` text `alloc_closure` needs (see `LLVMValue.alloc_closure`'s
/// own IR emission, `llvm/src/ir.mo`) to box a bare reference to
/// `llvm_name` as a callable value: every top-level def in this backend
/// is compiled with the uniform `(i64, i64, ..., i64) -> i64` signature
/// (`build_llvm_params_db`/`LLVMFunction.mk`), so this is a `ptrtoint` of
/// that function's own address to an i64 word -- e.g. for `arity=2`:
/// `"ptrtoint (i64 (i64, i64)* @foo to i64)"`.
///
/// Deliberately NOT a `bitcast ... to i8*`: a wasm function pointer is a
/// table index, not a linear-memory address, and LLVM lowers that bitcast
/// to a trapping `bitcast_invalid` stub. The integer word is also what the
/// runtime's closure ABI stores (see `alloc_closure`'s `i64 entry`).
#[partial]
def global_fn_ptr_text (llvm_name : String) (arity : I64) : String :=
    let fn_ty := LLVMType.fn_ (repeat_type LLVMType.i64_ arity) LLVMType.i64_ in
    String.concat "ptrtoint (" (String.concat (show_llvm_type fn_ty)
        (String.concat "* " (String.concat (llvm_symbol_ref llvm_name) " to i64)")))

#[partial]
def repeat_type (ty : LLVMType) (n : I64) : List LLVMType :=
    if I64.beq n 0 then List.empty else List.cons ty (repeat_type ty (n - 1))

/// A tiny forwarding function boxed INSTEAD of `real_name`'s own entry
/// point, whenever a top-level def (arity>0) is referenced as a
/// first-class VALUE (`Term.var`'s arity>0 branch, `compile_db_term_ir`,
/// above). `apply_closureN` (`runtime.c`) now uniformly passes its own
/// closure pointer as `entry`'s first arg to every closure it invokes
/// (needed for a REAL lifted lambda to read its own captures, see
/// `compile_db_lam_ir`) -- but `real_name`'s own compiled signature
/// (`(p0..p{arity-1}) -> i64`, no leading self param) is ALSO the exact
/// signature every ordinary DIRECT call to it elsewhere in the program
/// uses, so it cannot itself grow a leading self param without breaking
/// those calls. This shim absorbs the mismatch: same uniform (self,
/// p1..p_arity) signature `apply_closureN` expects, ignores self,
/// forwards its real params through to `real_name` unchanged. `real_name`
/// itself is completely untouched.
///
/// A shim is a pure, deterministic function of `(real_name, arity)`, so
/// every boxing call site for the same def produces a byte-identical
/// shim -- `dedup_funcs_by_name` (below) collapses the duplicates once
/// the whole module's functions are assembled, rather than tracking
/// "have I already emitted a shim for X" through `CodegenCtx` (which
/// would touch every one of the dozens of call sites that construct/
/// pattern-match it).
#[partial]
def build_closure_shim_func (shim_name : String) (real_name : String) (arity : I64) : LLVMFunction :=
    let self_pair := ParamPair.mk "p0" LLVMType.i64_ in
    let real_params := build_llvm_params_from_db_shifted arity 1 in
    let params := List.cons self_pair real_params in
    let fwd_args := shim_fwd_args arity 1 in
    let call_val := LLVMValue.call real_name LLVMType.i64_ fwd_args false in
    let call_instr := LLVMInstruction.assign "r" call_val in
    let ret_instr := LLVMInstruction.ret (LLVMValue.var_ "r") in
    let entry_block := LLVMBasicBlock.mk "entry" (List.cons call_instr (List.cons ret_instr List.empty)) in
    LLVMFunction.mk shim_name params LLVMType.i64_ (List.cons entry_block List.empty) Option.none

#[partial]
def build_llvm_params_from_db_shifted (n : I64) (start_idx : I64) : List ParamPair :=
    if I64.beq n 0 then List.empty
    else List.cons (ParamPair.mk (String.concat "p" (I64.to_string start_idx)) LLVMType.i64_)
        (build_llvm_params_from_db_shifted (n - 1) (start_idx + 1))

#[partial]
def shim_fwd_args (n : I64) (start_idx : I64) : List LLVMValue :=
    if I64.beq n 0 then List.empty
    else List.cons (LLVMValue.parm_ start_idx) (shim_fwd_args (n - 1) (start_idx + 1))

/// A forwarding shim for an arity>0 CONSTRUCTOR referenced as a bare
/// VALUE (`compile_db_term_ir`'s `Term.var` case, e.g. `List.map
/// Identifier.id ids`) rather than immediately, fully applied. Mirrors
/// `build_closure_shim_func` just above (the ordinary-def case) exactly
/// in shape -- same uniform (self, p1..p_arity) signature `apply_
/// closureN` expects -- but instead of forwarding to another function's
/// call, allocates a genuine tagged Constructor and sets each of its
/// `arity` fields from the shim's own forwarded args.
#[partial]
def build_constructor_closure_shim_func (shim_name : String) (tag : I64) (arity : I64) (alloc_fn : String) : LLVMFunction :=
    let self_pair := ParamPair.mk "p0" LLVMType.i64_ in
    let real_params := build_llvm_params_from_db_shifted arity 1 in
    let params := List.cons self_pair real_params in
    let alloc_val := LLVMValue.call alloc_fn LLVMType.i64_
        (List.cons (LLVMValue.int_ tag) (List.cons (LLVMValue.int_ arity) List.empty)) false in
    let alloc_instr := LLVMInstruction.assign "obj" alloc_val in
    let set_instrs := build_ctor_shim_set_fields arity 1 in
    let ret_instr := LLVMInstruction.ret (LLVMValue.var_ "obj") in
    let entry_instrs := List.cons alloc_instr (List.append set_instrs (List.cons ret_instr List.empty)) in
    let entry_block := LLVMBasicBlock.mk "entry" entry_instrs in
    LLVMFunction.mk shim_name params LLVMType.i64_ (List.cons entry_block List.empty) Option.none

/// `monad_set_field(obj, i-1, p_i)` for i in [1, n] -- fixed temp names
/// ("s1", "s2", ...) are safe here without `CodegenCtx`/`fresh_temp`
/// threading, same reasoning as `build_shim_env_gets`'s own doc comment
/// (a shim body is always one flat sequence, never nested/reentrant).
#[partial]
def build_ctor_shim_set_fields (n : I64) (idx : I64) : List LLVMInstruction :=
    if I64.gt idx n then List.empty
    else
        let set_temp := String.concat "s" (I64.to_string idx) in
        let set_call := LLVMValue.call "monad_set_field" LLVMType.i64_
            (List.cons (LLVMValue.var_ "obj") (List.cons (LLVMValue.int_ (idx - 1)) (List.cons (LLVMValue.parm_ idx) List.empty))) false in
        let set_instr := LLVMInstruction.assign set_temp set_call in
        List.cons set_instr (build_ctor_shim_set_fields n (idx + 1))

/// See `combine_direct_call_arity_checked`'s own under-application
/// branch for the bug this fixes: boxes a genuine closure for a direct
/// top-level function call site that supplied FEWER args than the
/// callee's real declared arity, instead of emitting an arity-mismatched
/// direct call. `real_arity - supplied` is always `> 0` here (the caller
/// only reaches this on `supplied < real_arity`).
#[partial]
def combine_partial_apply (ctx_a : CodegenCtx) (name : String) (arg_vals : List LLVMValue) (real_arity : I64) (combined : List LLVMInstruction) (blocks : List LLVMBasicBlock) (funcs : List LLVMFunction) (globals : List LLVMGlobal) (last_val : LLVMValue) : CompileResult :=
    let supplied := List.length arg_vals in
    let remaining := real_arity - supplied in
    match fresh_temp ctx_a {
        CtxStrPair.mk ctx1 temp =>
            let shim_name := String.concat name (String.concat "_partial_shim_" (I64.to_string supplied)) in
            let shim_func := build_partial_apply_shim_func shim_name name supplied remaining in
            let entry_text := global_fn_ptr_text shim_name (remaining + 1) in
            let box_val := LLVMValue.alloc_closure entry_text remaining arg_vals in
            let box_instr := LLVMInstruction.assign temp box_val in
            match build_set_env_instrs (LLVMValue.var_ temp) arg_vals 0 ctx1 {
                { ctx := ctx2, instrs := set_instrs } =>
                    match compose_seq ({ instrs := combined, blocks := blocks, val := last_val }) ({ instrs := List.append (List.cons box_instr List.empty) set_instrs, blocks := List.empty, val := (LLVMValue.var_ temp) }) {
                        { instrs := new_instrs, blocks := new_blocks, val := _ } =>
                            CompileResult.ok ctx2 new_instrs (LLVMValue.var_ temp) new_blocks (List.cons shim_func funcs) globals,
                    },
            },
    }

/// A forwarding shim for a PARTIALLY-applied top-level def. Mirrors
/// `build_closure_shim_func` (the ZERO-supplied-args case) above,
/// generalized: `captured_count` values already supplied at the call
/// site are read back via `monad_closure_get_env` (populated separately
/// by `combine_partial_apply`'s own `build_set_env_instrs` call); the
/// shim's own params (`p1..p{remaining_arity}`, past the uniform leading
/// `self` `apply_closureN` always supplies) carry whatever args are
/// still missing. Forwards `real_name`'s full argument list -- captured
/// values first, then the newly-supplied ones -- in the same order the
/// original curried application would have.
#[partial]
def build_partial_apply_shim_func (shim_name : String) (real_name : String) (captured_count : I64) (remaining_arity : I64) : LLVMFunction :=
    let self_pair := ParamPair.mk "p0" LLVMType.i64_ in
    let real_params := build_llvm_params_from_db_shifted remaining_arity 1 in
    let params := List.cons self_pair real_params in
    let env_gets := build_shim_env_gets captured_count in
    let new_arg_vals := shim_fwd_args remaining_arity 1 in
    let fwd_args := List.append env_gets.vals new_arg_vals in
    let call_val := LLVMValue.call real_name LLVMType.i64_ fwd_args false in
    let call_instr := LLVMInstruction.assign "r" call_val in
    let ret_instr := LLVMInstruction.ret (LLVMValue.var_ "r") in
    let entry_instrs := List.append env_gets.instrs (List.cons call_instr (List.cons ret_instr List.empty)) in
    let entry_block := LLVMBasicBlock.mk "entry" entry_instrs in
    LLVMFunction.mk shim_name params LLVMType.i64_ (List.cons entry_block List.empty) Option.none

pub struct ShimEnvGets {
    instrs : List LLVMInstruction,
    vals : List LLVMValue,
}

/// `monad_closure_get_env(p0, i)` for i in [0, n) -- reads a partial-
/// application shim's own captured args back out, in the order
/// `combine_partial_apply` populates them via `build_set_env_instrs`.
/// Fixed temp names ("e0", "e1", ...) are safe here without
/// `CodegenCtx`/`fresh_temp` threading -- a shim body is always one flat
/// sequence, never nested/reentrant (same reasoning as `build_closure_
/// shim_func`'s own fixed `"r"` return temp).
#[partial]
def build_shim_env_gets (n : I64) : ShimEnvGets := build_shim_env_gets_go n 0

#[partial]
def build_shim_env_gets_go (n : I64) (idx : I64) : ShimEnvGets :=
    if I64.beq idx n
    then { instrs := List.empty, vals := List.empty }
    else
        let temp := String.concat "e" (I64.to_string idx) in
        let get_call := LLVMValue.call "monad_closure_get_env" LLVMType.i64_
            (List.cons (LLVMValue.parm_ 0) (List.cons (LLVMValue.int_ idx) List.empty)) false in
        let get_instr := LLVMInstruction.assign temp get_call in
        match build_shim_env_gets_go n (idx + 1) {
            { instrs := rest_instrs, vals := rest_vals } =>
                { instrs := List.cons get_instr rest_instrs, vals := List.cons (LLVMValue.var_ temp) rest_vals },
        }

/// Same 3-tier lookup shape as `constructor_tag` (hardcoded builtin
/// table, full name then base name, then `c`'s own dynamically-built
/// table) but for a consumer that ALSO knows the constructor's field
/// count -- which is every alloc/dispatch site:
///
///   - match dispatch: the case's own positional binder count
///     (`build_match_chain` -- a well-typed arm binds one binder per
///     declared field),
///   - saturated allocation: the constructor application's own
///     compiled-argument count (`compile_con_ir`),
///   - the constructor wrappers: their declared param count
///     (`compile_db_inductive_constructors`).
///
/// The ctx tier keys `ctor_tags` by the COMPOSITE bare#arity key, so
/// two different types sharing a bare constructor name at DIFFERING
/// arities answer with different tags: a match arm for `Wide.mk a b c`
/// compares against Wide's own tag, a Slim value (same bare name, one
/// field) carries a different one, and the arm can never accept -- let
/// alone `monad_get_field` past -- a Slim allocation. That differing-
/// arity collision class is what cost the v29 rung-3 ladder rung
/// (283 constructors sharing one `mk` tag at seven arities; a
/// value-position reference sized its allocation from the last
/// claimant's arity and a neighbouring object's memory came back where
/// a `List` spine pointer belonged).
///
/// The final bare-name tier only exists for a bare name claimed at one
/// single arity (real tag) -- a name claimed at several arities carries
/// the -1 sentinel there, answered as 0 by `bare_ctor_tag`. Struct
/// `mk`s never enter the map at all (structs stay `Decl.struct_d`,
/// `extract_inductives` only matches `inductive_d`), so they take the
/// 0 fallback at BOTH alloc and dispatch -- consistently, exactly as
/// before.
#[partial]
def constructor_tag_at (c : CodegenCtx) (name : String) (arity : I64) : I64 :=
    let base_name := extract_base_name name in
    // Even the FULL-name tier needs the arity guard: `Con.mk`'s own
    // `name` field is the constructor's BARE name (`compile_con_ir`
    // passes it directly), so a user `Wide.ok` arrives here as plain
    // "ok" and matched the builtin outright -- before any of the tiers
    // below could see it. That is how the wrapper function and the
    // allocation site ended up disagreeing (tag 37 vs tag 10) for the
    // same constructor.
    match str_map_lookup name builtin_ctor_tags {
        Option.some tag => if builtin_arity_matches name arity then tag else constructor_tag_at_nonbuiltin c base_name arity,
        Option.none =>
            // The BARE-name builtin tier is consulted only after the
            // composite key, and only for a matching arity. A user type
            // may declare a constructor sharing a builtin's bare name --
            // `codegen/emit.mo`'s own `CompileResult.ok` carries SIX
            // fields against builtin `Result.ok`'s one -- and answering
            // the builtin's tag there hands two incompatible layouts the
            // same tag, exactly the corruption the composite key exists
            // to prevent (this one cost a v30 rung: a `CompileResult`
            // allocated with 6 fields, read back as a 1-field
            // `Result.ok`, put a raw unboxed `1` where an `Identifier`'s
            // `char*` belonged -> SIGSEGV in `__strcmp_avx2` via
            // `Similar_Identifier_similar` <- `term_matches_carrier`).
            // The FULL-name tier above stays first and is unaffected:
            // "Result.ok" names the builtin unambiguously.
            match ctx_lookup_ctor_tag c (ctor_composite_key base_name arity) {
                Option.some tag => tag,
                Option.none =>
                    match str_map_lookup base_name builtin_ctor_tags {
                        Option.some tag =>
                            // Only when the builtin really has this
                            // arity; otherwise it is a different
                            // constructor that merely shares the name.
                            if builtin_arity_matches base_name arity then tag else bare_ctor_tag c base_name,
                        Option.none => bare_ctor_tag c base_name,
                    },
            },
    }

/// `constructor_tag_at`'s tiers with the builtin tables skipped -- what a
/// name that LOOKS builtin but has the wrong arity should consult
/// instead. Separate function only because the guard above needs it
/// before the tier chain below is reached.
#[partial]
def constructor_tag_at_nonbuiltin (c : CodegenCtx) (base_name : String) (arity : I64) : I64 :=
    match ctx_lookup_ctor_tag c (ctor_composite_key base_name arity) {
        Option.some tag => tag,
        Option.none => bare_ctor_tag c base_name,
    }

/// Whether `base_name` names a BUILTIN constructor that really declares
/// `arity` fields -- the guard that keeps `constructor_tag_at`'s
/// bare-name builtin tier from claiming a same-named user constructor of
/// a different shape. An unknown name answers `false`, so it falls
/// through to the ctx table rather than silently borrowing a builtin tag.
#[partial]
def builtin_arity_matches (base_name : String) (arity : I64) : Bool :=
    match str_map_lookup base_name builtin_ctor_arities {
        Option.some a => I64.beq a arity,
        Option.none => false,
    }

/// Stage 11.4: same tiers as `constructor_tag_at`, but when the
/// caller's `MatchCase`/`Con` already carries its RESOLVED owner
/// (`typ_name`, set once the checker has identified the real
/// inductive), the owner-qualified key ("Wide.ok") is tried before the
/// composite bare#arity key. Unlike bare#arity, an owner-qualified key
/// also distinguishes two DIFFERENT types sharing both the same bare
/// name AND the same arity (`type A { mk (x : I64) }`,
/// `type B { mk (x : I64) }`) -- a collision class bare#arity alone can
/// never tell apart, since both claim the identical composite key.
/// `typ_name` is `Option.none` for a `MatchCase` built by hand outside
/// the checker (codegen test fixtures that feed raw `Term`s directly) --
/// those fall straight through to `constructor_tag_at`'s own behavior,
/// unchanged.
#[partial]
def constructor_tag_owned (c : CodegenCtx) (name : String) (typ_name : Option NamePath) (arity : I64) : I64 :=
    let base_name := extract_base_name name in
    match str_map_lookup name builtin_ctor_tags {
        Option.some tag => if builtin_arity_matches name arity then tag else constructor_tag_owned_nonbuiltin c base_name typ_name arity,
        Option.none =>
            match constructor_tag_owned_key c base_name typ_name arity {
                Option.some tag => tag,
                Option.none =>
                    match str_map_lookup base_name builtin_ctor_tags {
                        Option.some tag => if builtin_arity_matches base_name arity then tag else bare_ctor_tag c base_name,
                        Option.none => bare_ctor_tag c base_name,
                    },
            },
    }

/// The owner-qualified tier, tried before the composite bare#arity key
/// -- `Option.none` here (no `typ_name`, or the ctx table happens not
/// to carry that exact qualified alias) means "fall back to the
/// composite key exactly as `constructor_tag_at` already does".
#[partial]
def constructor_tag_owned_key (c : CodegenCtx) (base_name : String) (typ_name : Option NamePath) (arity : I64) : Option I64 :=
    match typ_name {
        Option.some path =>
            match ctx_lookup_ctor_tag c (String.concat (name_path_to_str path) (String.concat "." base_name)) {
                Option.some tag => Option.some tag,
                Option.none => ctx_lookup_ctor_tag c (ctor_composite_key base_name arity),
            },
        Option.none => ctx_lookup_ctor_tag c (ctor_composite_key base_name arity),
    }

/// `constructor_tag_owned`'s tiers with the builtin tables skipped --
/// mirrors `constructor_tag_at_nonbuiltin`, with the same owner-
/// qualified preference `constructor_tag_owned` itself tries first.
#[partial]
def constructor_tag_owned_nonbuiltin (c : CodegenCtx) (base_name : String) (typ_name : Option NamePath) (arity : I64) : I64 :=
    match constructor_tag_owned_key c base_name typ_name arity {
        Option.some tag => tag,
        Option.none => bare_ctor_tag c base_name,
    }

/// The LLVM value of an arithmetic or comparison `NativeOp`; `Option.none`
/// for the ops that have no inline form and are a runtime call instead
/// (`emit_native_call2_instr`).
#[partial]
def compile_native_val (op : NativeOp) (lhs : LLVMValue) (rhs : LLVMValue) : Option LLVMValue :=
    match op {
        NativeOp.op_add => Option.some (LLVMValue.add lhs rhs),
        NativeOp.op_sub => Option.some (LLVMValue.sub lhs rhs),
        NativeOp.op_mul => Option.some (LLVMValue.mul lhs rhs),
        NativeOp.op_sdiv => Option.some (LLVMValue.sdiv lhs rhs),
        NativeOp.op_eq => Option.some (LLVMValue.icmp_eq lhs rhs),
        NativeOp.op_ne => Option.some (LLVMValue.icmp_ne lhs rhs),
        NativeOp.op_lt => Option.some (LLVMValue.icmp_slt lhs rhs),
        NativeOp.op_gt => Option.some (LLVMValue.icmp_sgt lhs rhs),
        NativeOp.op_file_exists => Option.none,
        NativeOp.op_is_dir => Option.none,
        NativeOp.op_string_hash => Option.none,
        NativeOp.op_i64_to_string => Option.none,
    }

#[partial]
def i64_ne (a : I64) (b : I64) : Bool := not (a == b)

/// `compile_native_val` over two literal operands, folded at compile time.
#[partial]
def fold_native_const (op : NativeOp) (n1 : I64) (n2 : I64) : Option LLVMValue :=
    match op {
        NativeOp.op_add => Option.some (LLVMValue.int_ (n1 + n2)),
        NativeOp.op_sub => Option.some (LLVMValue.int_ (n1 - n2)),
        NativeOp.op_mul => Option.some (LLVMValue.int_ (n1 * n2)),
        NativeOp.op_sdiv => Option.some (LLVMValue.int_ (n1 / n2)),
        NativeOp.op_eq => Option.some (LLVMValue.bool_ (n1 == n2)),
        NativeOp.op_ne => Option.some (LLVMValue.bool_ (i64_ne n1 n2)),
        NativeOp.op_lt => Option.some (LLVMValue.bool_ (n1 < n2)),
        NativeOp.op_gt => Option.some (LLVMValue.bool_ (n1 > n2)),
        NativeOp.op_file_exists => Option.none,
        NativeOp.op_is_dir => Option.none,
        NativeOp.op_string_hash => Option.none,
        NativeOp.op_i64_to_string => Option.none,
    }

/// Total over every `Literal` variant, but the two struct arms are
/// DELIBERATE fail-fast backstops, not codegen: an annotated struct
/// literal is rewritten to a real `Term.con` twice over before here
/// (`desugar_struct_lits_decls` in this file, then the type checker's
/// own `type_check_struct_lit` on any def elaboration succeeds on),
/// and `validate_no_surface_forms` rejects any survivor on
/// the main pipeline BEFORE codegen. Reaching these arms therefore
/// means a caller that skips the gate (a direct `compile_db_module`
/// user) -- and the previous behavior, emitting `void_val`, silently
/// miscompiled (see `validate_no_surface_forms`'s own doc
/// comment for the bootstrap rung that cost).
def compile_lit_ir (c : CodegenCtx) (lit_ : Literal) : CompileResult := match lit_ {
    Literal.num n suffix => CompileResult.ok c List.empty (LLVMValue.int_ n) List.empty List.empty List.empty,
    // A float literal compiles as the double's BIT PATTERN in an ordinary
    // i64 constant -- the same shape every other number has here, and the
    // reason no `LLVMValue` float variant is needed (there is none, and
    // nothing wants one: the F64 natives in runtime.c read these bits
    // back with a memcpy). The literal carries its source TEXT, not a
    // value, so the text has to be parsed into a double at COMPILE time
    // by `F64.bits_of_string` -- a native call made while this compiler
    // itself runs, whose result is folded into the emitted constant.
    // `suffix` is deliberately unused: an `F32` literal has no separate
    // representation here (F32 is unwired, `codegen/natives.mo`).
    Literal.flt text suffix => CompileResult.ok c List.empty (LLVMValue.int_ (F64.bits_of_string text)) List.empty List.empty List.empty,
    // `Char` and `String` have structurally IDENTICAL declared shapes
    // (`init/prelude.mo`: both are `of_bytes (List U8)`), and a
    // `Literal.char` carries exactly one codepoint's UTF-8 bytes -- so a
    // char literal compiles as those bytes, via the `String` arm below.
    // This is a representation CHOICE, not a placeholder: nothing can
    // observe it today (`Char` has no operations and no `BEq` anywhere,
    // AGENTS.md item 29). It does diverge from the Rust host, whose
    // `string_get_char` native yields a SCALAR `Value::Lit(IrLit::Char)`
    // rather than an `of_bytes` constructor -- a pre-existing split that
    // item 29 already documents, and that any future `Char` operation
    // has to settle for BOTH runtimes at once.
    Literal.char ch => compile_str_lit_ir c (char_to_string ch),
    Literal.str s => compile_str_lit_ir c s,
    // The checker produces `Term.elim` for every `match`/`if`, and `Term.con`
    // for every struct literal/update. A surface form reaching here survived
    // both it and `validate_no_surface_forms`, so fail fast on a named
    // symbol rather than silently compiling a placeholder.
    Literal.if_ _cond _then_ _else_ => crash_surface_form_reached_codegen c,
    Literal.match_ _scrutinee _cases => crash_surface_form_reached_codegen c,
    Literal.struct_lit _fields _type_name => crash_surface_form_reached_codegen c,
    Literal.struct_update _base _fields => crash_surface_form_reached_codegen c,
}

/// The `String`-constant half of `compile_lit_ir`, split out so the
/// `Literal.char` arm can reuse it without a self-call the termination
/// checker can't see through (`char` is not a structural subterm of
/// `str`).
def compile_str_lit_ir (c : CodegenCtx) (s : String) : CompileResult :=
    match fresh_label c "str" {
        CtxStrPair.mk ctx1 name =>
            // Add 1 to byte length for the null terminator \00 appended in the LLVM IR
            let byte_len := String.length s + 1 in
            let global := LLVMGlobal.mk name s byte_len true in
            match fresh_temp ctx1 {
                CtxStrPair.mk ctx2 temp =>
                    // Normalize to i64 immediately, matching every
                    // COMPUTED String's own representation
                    // (`String.concat`/`monad_string_eq`/... are all
                    // i64-typed). Without this, a bare literal used
                    // directly as a `phi`/match-merge branch value
                    // (e.g. `if b then String.concat " " x else ""`)
                    // keeps its raw `ptr i8_` type while the OTHER
                    // branch is `i64`, and `llc` rejects the
                    // resulting phi outright ("global variable
                    // reference must have pointer type") -- `phi` is
                    // the one construct here with zero tolerance for
                    // this; ordinary calls already type each argument
                    // independently (`show_llvm_value_typed`) and
                    // tolerate it via `llc`'s own lenient callee-
                    // pointer-bitcast handling, so this is the only
                    // site that actually needs the cast. See
                    // plans/implementations/2026-08-28-string-value-
                    // representation-unification.md.
                    let cast_val := LLVMValue.ptrtoint (LLVMValue.global_ name) (ptr i8_) i64_ in
                    let cast_instr := LLVMInstruction.assign temp cast_val in
                    CompileResult.ok ctx2 (List.cons cast_instr List.empty) (LLVMValue.var_ temp) List.empty List.empty (List.cons global List.empty),
            },
    }

/// Fail-fast backstop for `compile_lit_ir`'s four surface arms: reachable
/// only when a `match`/`if`/struct literal survived the checker's lowering
/// and every validate gate (i.e. a direct `compile_db_module` caller that
/// skips `validate_no_surface_forms`). The
/// `CompileResult` has no error constructor to thread through the term
/// compiler (retrofitting one means an arm at every `CompileResult.ok`
/// site), and a silent `void_val` placeholder is exactly the miscompile
/// class `validate_no_surface_forms` exists to fail fast on, so
/// the value is `codegen_backstop`'s undeclared call: the module is
/// rejected with a symbol naming this hole.
#[partial]
def crash_surface_form_reached_codegen (c : CodegenCtx) : CompileResult :=
    codegen_backstop c "monad_backstop_surface_form_reached_codegen"

/// A fail-fast backstop's value: a call to `symbol`, which nothing declares,
/// so the module is rejected by the call-target gate (or `llc`) with the
/// symbol naming the cause, instead of silently compiling a placeholder.
#[partial]
def codegen_backstop (c : CodegenCtx) (symbol : String) : CompileResult :=
    CompileResult.ok c List.empty (LLVMValue.call symbol LLVMType.i64_ List.empty false) List.empty List.empty List.empty

/// One arm of a compiled match: the constructor it tests, the names its
/// fields bind, its body, and the constructor's resolved owner when known.
/// Every arm comes from an `Elim` minor; source `MatchCase`s never reach
/// codegen.
pub struct CaseArm {
    name : Identifier,
    args : List Identifier,
    body : Term,
    owner : Option NamePath,
}

#[partial]
def case_arms_of_elim (arms : List ElimArm) : List CaseArm :=
    match arms {
        List.empty => List.empty,
        List.cons a rest =>
            let arm : CaseArm := { name := a.ctor, args := a.binders, body := a.body, owner := Option.some a.owner } in
            List.cons arm (case_arms_of_elim rest),
    }

/// A `Term.elim`: one arm per constructor, or an `if` for `Bool`. The
/// elaborated-decl gate (`validate_elims_well_formed`) has already rejected
/// an unknown inductive or a misaligned minor, so a failure here is the
/// direct-`compile_db_module` case `crash_elim_reached_codegen` names.
#[partial]
def compile_elim_ir (c : CodegenCtx) (e : Elim) : CompileResult :=
    match ctx_find_inductive c e.inductive {
        Option.none => crash_elim_reached_codegen c,
        Option.some checked_ind =>
            // `elim_lower`'s arm API still speaks the legacy `Inductive`;
            // delete this bridge when it moves (S5.7).
            let ind : Inductive := Checked.inductive_to_inductive checked_ind in
            match elim_arms ind e {
                Result.err _ => crash_elim_reached_codegen c,
                Result.ok arms =>
                    match bool_branches ind arms {
                        Option.some branches =>
                            match branches {
                                Pair.pair then_ else_ => compile_db_if_ir c e.scrutinee then_ else_,
                            },
                        Option.none => compile_case_arms_ir c e.scrutinee (case_arms_of_elim arms),
                    },
            },
    }

#[partial]
def compile_case_arms_ir (c : CodegenCtx) (scrutinee : Term) (cases : List CaseArm) : CompileResult :=
    match cases {
        List.empty =>
            // No cases - return void
            CompileResult.ok c List.empty LLVMValue.void_val List.empty List.empty List.empty,
        List.cons _ _ =>
            match compile_db_term_ir c scrutinee {
                CompileResult.ok ctx_s instrs_s val_s blocks_s funcs_s globals_s =>
                    match fresh_temp ctx_s {
                        CtxStrPair.mk ctx_tag tag_temp =>
                            let tag_call := LLVMValue.call "monad_get_tag" LLVMType.i64_ (List.cons val_s List.empty) false in
                            let tag_instr := LLVMInstruction.assign tag_temp tag_call in
                            let tag_val := LLVMValue.var_ tag_temp in
                            match fresh_label ctx_tag "check" {
                                CtxStrPair.mk ctx_check first_check_label =>
                                    match fresh_label ctx_check "merge" {
                                        CtxStrPair.mk ctx_merge merge_label =>
                                            // `match (if p then a else b) { ... }`-shaped code: the
                                            // SCRUTINEE itself branching means `instrs_s` already ends
                                            // in a terminator -- splice via `compose_seq` instead of
                                            // blindly appending (see its own doc comment above
                                            // `ends_with_terminator`).
                                            let tag_and_jump := List.cons tag_instr (List.cons (LLVMInstruction.jump first_check_label) List.empty) in
                                            match compose_seq ({ instrs := instrs_s, blocks := blocks_s, val := val_s }) ({ instrs := tag_and_jump, blocks := List.empty, val := tag_val }) {
                                                { instrs := entry_instrs, blocks := blocks_s_spliced, val := _ } =>
                                                    match build_match_chain ctx_merge tag_val val_s cases merge_label first_check_label {
                                                        { ctx := ctx_chain, blocks := chain_blocks, funcs := chain_funcs, globals := chain_globals, phis := phi_pairs } =>
                                                            match fresh_temp ctx_chain {
                                                                CtxStrPair.mk ctx_final phi_temp =>
                                                                    let phi_instr := LLVMInstruction.assign phi_temp (LLVMValue.phi phi_pairs) in
                                                                    let ret_instr := LLVMInstruction.ret (LLVMValue.var_ phi_temp) in
                                                                    let merge_block := LLVMBasicBlock.mk merge_label (List.cons phi_instr (List.cons ret_instr List.empty)) in
                                                                    // `merge_block` LAST, after `chain_blocks` --
                                                                    // its own `phi` operands are the case bodies' values,
                                                                    // each defined inside a `chain_blocks` block, so
                                                                    // emitting the merge first makes every one of them a
                                                                    // forward reference. LLVM tolerates a forward
                                                                    // reference only when the use site's stated type
                                                                    // matches the definition's; a `phi i64` fed by a case
                                                                    // block whose value is a raw `icmp`-produced `i1` is
                                                                    // exactly where that tolerance runs out:
                                                                    // `llc: instruction forward referenced with type
                                                                    // 'i64'` pointing at the `icmp` itself. MEASURED,
                                                                    // `lang/src/parser/position.mo`: `merge_4`'s
                                                                    // `phi i64 [%t29, %merge_8]` preceded `merge_8`,
                                                                    // which is where `%t29 = icmp eq i64 %t28, 2` lives.
                                                                    // The `br label %merge_label` edges from the chain are
                                                                    // LABEL references, which LLVM has no trouble with in
                                                                    // either direction -- only the values needed ordering.
                                                                    let all_blocks := append_blocks blocks_s_spliced (append_blocks chain_blocks (List.cons merge_block List.empty)) in
                                                                    let all_funcs := List.append funcs_s chain_funcs in
                                                                    let all_globals := List.append globals_s chain_globals in
                                                                    CompileResult.ok ctx_final entry_instrs (LLVMValue.var_ phi_temp) all_blocks all_funcs all_globals,
                                                            },
                                                    },
                                            },
                                    },
                            },
                    },
            },
    }

pub struct MatchChainResult {
    ctx : CodegenCtx,
    blocks : List LLVMBasicBlock,
    funcs : List LLVMFunction,
    globals : List LLVMGlobal,
    phis : List PhiPair,
}

/// Recursively builds the check/case block chain for every case in
/// order. `check_label` is the label already allocated for THIS case's
/// tag comparison (or, for the last case, its own block directly -- no
/// comparison needed there).
#[partial]
def build_match_chain (c : CodegenCtx) (tag_val : LLVMValue) (scrutinee_val : LLVMValue) (cases : List CaseArm) (merge_label : String) (check_label : String) : MatchChainResult :=
    match cases {
        List.empty =>
            { ctx := c, blocks := List.empty, funcs := List.empty, globals := List.empty, phis := List.empty },
        List.cons this_case rest =>
            match rest {
                List.empty =>
                    // Last (and possibly only) case -- unconditional,
                    // check_label IS this case's own block.
                    build_match_case_block c scrutinee_val this_case check_label merge_label,
                List.cons _ _ =>
                    match fresh_label c "case" {
                        CtxStrPair.mk ctx1 case_label =>
                            match fresh_label ctx1 "check" {
                                CtxStrPair.mk ctx2 next_check_label =>
                                    match fresh_temp ctx2 {
                                        CtxStrPair.mk ctx3 cmp_temp =>
                                            match this_case {
                                                { name, args, owner := typ_name, .. } =>
                                                    // Owner-qualified when the checker resolved
                                                    // it (stage 11.4); composite bare#arity
                                                    // fallback otherwise -- see
                                                    // `constructor_tag_owned`.
                                                    let tag_of_case := constructor_tag_owned ctx3 (symbol_identifier name) typ_name (List.length args) in
                                                    let cmp_instr := LLVMInstruction.assign cmp_temp (LLVMValue.icmp_eq tag_val (LLVMValue.int_ tag_of_case)) in
                                                    let branch_instr := LLVMInstruction.branch (LLVMValue.var_ cmp_temp) case_label next_check_label in
                                                    let check_block := LLVMBasicBlock.mk check_label (List.cons cmp_instr (List.cons branch_instr List.empty)) in
                                                    match build_match_case_block ctx3 scrutinee_val this_case case_label merge_label {
                                                        { ctx := ctx4, blocks := case_blocks, funcs := case_funcs, globals := case_globals, phis := case_phis } =>
                                                            match build_match_chain ctx4 tag_val scrutinee_val rest merge_label next_check_label {
                                                                { ctx := ctx5, blocks := rest_blocks, funcs := rest_funcs, globals := rest_globals, phis := rest_phis } =>
                                                                    {
                                                                        ctx := ctx5,
                                                                        blocks := List.cons check_block (append_blocks case_blocks rest_blocks),
                                                                        funcs := List.append case_funcs rest_funcs,
                                                                        globals := List.append case_globals rest_globals,
                                                                        phis := List.append case_phis rest_phis,
                                                                    },
                                                            },
                                                    },
                                            },
                                    },
                            },
                    },
            },
    }

pub struct FieldBindResult {
    ctx : CodegenCtx,
    instrs : List LLVMInstruction,
}

/// Binds every name in a case's pattern args, in order, to a
/// @monad_get_field call on the scrutinee -- e.g. `cons a tail` binds
/// `a` to field 0, `tail` to field 1, matching the order fields were
/// passed to the constructor at allocation time (compile_con_ir's
/// compile_ntv_args processes constructor args in the same order).
#[partial]
def bind_match_fields (c : CodegenCtx) (scrutinee_val : LLVMValue) (args : List Identifier) (idx : I64) : FieldBindResult :=
    match args {
        List.empty => { ctx := c, instrs := List.empty },
        List.cons name rest =>
            match fresh_temp c {
                CtxStrPair.mk ctx1 temp =>
                    let field_call := LLVMValue.call "monad_get_field" LLVMType.i64_ (List.cons scrutinee_val (List.cons (LLVMValue.int_ idx) List.empty)) false in
                    let field_instr := LLVMInstruction.assign temp field_call in
                    let ctx2 := ctx_bind_local ctx1 name (LLVMValue.var_ temp) in
                    match bind_match_fields ctx2 scrutinee_val rest (idx + 1) {
                        { ctx := ctx3, instrs := rest_instrs } =>
                            { ctx := ctx3, instrs := List.cons field_instr rest_instrs },
                    },
            },
    }

pub struct RetargetResult {
    blocks : List LLVMBasicBlock,
    label : String,
}

/// Finds the block among `blocks` ending in `ret <target_val>` and
/// rewrites it to `br label <merge_label>` instead, returning that
/// block's own label alongside the rewritten list -- the terminal-
/// block-rewriting half of `splice_into_terminal_block` (which only
/// ever REPLACES that `ret` with more instructions plus a new `ret`,
/// never with a plain `br`), needed by `build_match_case_block` below.
#[partial]
def retarget_terminal_ret (blocks : List LLVMBasicBlock) (target_val : LLVMValue) (merge_label : String) : Option RetargetResult :=
    match blocks {
        List.empty => Option.none,
        List.cons b rest =>
            match b {
                LLVMBasicBlock.mk label instrs =>
                    if block_ends_with_ret_of instrs target_val
                    then
                        let without_ret := drop_last_instr instrs in
                        let new_instrs := List.append without_ret (List.cons (LLVMInstruction.jump merge_label) List.empty) in
                        // Annotated local, never an inline literal in
                        // constructor-argument position -- see
                        // `load_module_with_info` (lang/module.mo) for
                        // the SIGSEGV this exact shape produced through
                        // this backend, and AGENTS.md's "known pitfall".
                        let retargeted : RetargetResult := { blocks := List.cons (LLVMBasicBlock.mk label new_instrs) rest, label := label } in
                        Option.some retargeted
                    else
                        match retarget_terminal_ret rest target_val merge_label {
                            Option.some result =>
                                let bubbled : RetargetResult := { blocks := List.cons b result.blocks, label := result.label } in
                                Option.some bubbled,
                            Option.none => Option.none,
                        },
            },
    }

/// Compiles a single case's body (after binding its fields) into its own
/// block. If the body's own instructions already end in a terminator
/// (e.g. the body is itself a nested if/match, or a general call whose
/// own args needed one, as `resolve_class_method`'s `Option.some ins =>
/// resolve_class_method_d4 ins.cls ...` does), that DOESN'T mean this
/// case never reaches the match's own merge block -- it means the
/// body's own deepest nested block currently `ret`s `bmr.val` directly
/// (correct only when THIS match is the enclosing function's own final
/// answer, exactly `compose_seq`'s own documented convention one level
/// up) and must be RETARGETED to `br label merge_label` instead, via
/// `retarget_terminal_ret`. An earlier version of this function instead
/// contributed NO phi entry at all whenever a case body was already
/// terminated, on the theory that it "never actually reaches the
/// match's merge block" -- confirmed wrong live via the full `lang/
/// main.mo` self-compile: malformed PHI nodes at `llc`'s own IR-
/// verification stage (a case whose value silently never reached the
/// merge, the same "wrong, early answer" failure mode `compose_seq`'s
/// own doc comment describes for a different call site, here never
/// migrated at all since this shape long predates `compose_seq`).
#[partial]
def build_match_case_block (c : CodegenCtx) (scrutinee_val : LLVMValue) (case_ : CaseArm) (case_label : String) (merge_label : String) : MatchChainResult :=
    match case_ {
        { args, body, .. } =>
            match bind_match_fields c scrutinee_val args 0 {
                { ctx := c1, instrs := field_instrs } =>
                    match compile_db_term_ir (ctx_enter_branch c1) body {
                        CompileResult.ok ctx_r instrs_r val_r_raw blocks_r funcs_r globals_r =>
                            let raw_instrs := List.append field_instrs instrs_r in
                            let already_terminated := ends_with_terminator raw_instrs in
                            let bmr_raw := materialize_branch_val ctx_r body raw_instrs val_r_raw in
                            // Pop this arm's own pattern bindings before
                            // handing the ctx to the NEXT arm: `bind_
                            // match_fields` pushed one local per pattern
                            // variable, and `ctx_restore_locals` puts
                            // `c`'s own locals back while keeping the
                            // arm's updated fresh-name counters (exactly
                            // what it already does for a lifted lambda's
                            // body -- see its own doc comment). Without
                            // this, a later arm that references a name
                            // an EARLIER arm happened to bind (a field
                            // access like `result.label` binds `label`,
                            // colliding with the enclosing def's own
                            // `label` parameter) resolves to the earlier
                            // arm's temp instead of its own -- and that
                            // temp is defined in a block this arm isn't
                            // dominated by, so `llc` rejects the whole
                            // module ("Instruction does not dominate all
                            // uses!"). Confirmed live: this was the
                            // `cli/src/main.mo` self-compile's own failure
                            // in `resolve_branch_merge_info`, whose
                            // `Option.none` arm built its result from
                            // the `Option.some` arm's `result.label`/
                            // `result.blocks` temps rather than its own
                            // `label`/`blocks` parameters.
                            let bmr := { bmr_raw with ctx := ctx_restore_locals c bmr_raw.ctx } in
                            // Box an already-terminated arm body's own
                            // terminal `ret` BEFORE retargeting it -- see
                            // `materialize_terminal_ret`'s own doc comment.
                            // Skipped by `materialize_branch_val` above
                            // (its "already terminated" guard), yet this
                            // arm's value still becomes a `phi` operand in
                            // `merge_label`, and `phi i64` does not tolerate
                            // the raw `icmp`-produced `i1`. MEASURED,
                            // `lang/src/parser/position.mo`: `Option.some loc
                            // => I64.beq loc.line 2` -- `loc.line` branches,
                            // so the comparison's `icmp` was spliced into
                            // that block and re-closed `ret i64 %tN` on it.
                            // `tm.val` is therefore the BOXED value, and it
                            // is what both the retarget search below and the
                            // `PhiPair` must use.
                            let tm := materialize_terminal_ret already_terminated bmr.ctx body bmr.val blocks_r in
                            let case_block := build_branch_block case_label merge_label bmr.instrs in
                            if already_terminated
                            then
                                match retarget_terminal_ret tm.blocks tm.val merge_label {
                                    Option.some result =>
                                        { ctx := tm.ctx, blocks := List.cons case_block result.blocks, funcs := funcs_r, globals := globals_r, phis := List.cons (PhiPair.mk tm.val result.label) List.empty },
                                    // Shouldn't happen -- `splice_into_
                                    // terminal_block`'s own invariant
                                    // (a branching term's last block is
                                    // always closed with `ret <its own
                                    // val>`) applies here too. Fall back
                                    // to the prior (no-phi) behavior
                                    // rather than crash if it's ever
                                    // violated by something not yet
                                    // accounted for.
                                    Option.none =>
                                        { ctx := tm.ctx, blocks := List.cons case_block tm.blocks, funcs := funcs_r, globals := globals_r, phis := List.empty },
                                }
                            else
                                { ctx := bmr.ctx, blocks := List.cons case_block blocks_r, funcs := funcs_r, globals := globals_r, phis := List.cons (PhiPair.mk bmr.val case_label) List.empty },
                    },
            },
    }

/// `blocks`/`funcs`/`globals` used to be silently DISCARDED entirely
/// by `compile_ntv_args` (every caller received only `ctx`/`instrs`/
/// `vals`) -- meaning any native-call or constructor argument that
/// itself compiled to extra blocks (an `if`/`match`) lost them
/// completely: whatever `br`/`jump` targets its own entry `instrs`
/// referenced would be undefined in the final module. Now threaded
/// through properly, same as every other multi-arg accumulator in this
/// file.
///
/// `last_val` (the LAST arg's own compiled value, i.e. `compile_ntv_
/// args_go`'s own running `acc_val` after the final arg) was ALSO
/// silently discarded until now -- needed by callers (`compile_con_ir`/
/// `compile_ntv_ir`) to use `compose_seq` themselves when combining
/// THESE args' own `instrs`/`blocks` with the wrap-up code that
/// actually builds the call/constructor, exactly the same "prior_val"
/// requirement `wrap_raw_io_value_native_result` already documents.
/// Without it, a constructor/native call whose LAST argument was itself
/// branching (an `if`/`match`) had its OWN alloc/set-field/call
/// instructions appended as dead code after that argument's own branch
/// instead of spliced into its merge block -- confirmed live via the
/// full `cli/src/main.mo` self-compile as malformed PHI nodes at `llc`'s
/// own IR-verification stage (`lang/typecheck/meta_reflect.mo`'s
/// `reify_e_bool`: `Term.var sentinel (DebugName.named (Identifier.id
/// (if b then "true" else "false")))` -- `Identifier.id`'s own `alloc_
/// constructor`/`monad_set_field` calls landed after the `if`'s branch,
/// unreachable, while the `if`'s own merge block's placeholder `ret`
/// became the constructor's wrong, early "value").
pub struct NtvArgs {
    ctx : CodegenCtx,
    instrs : List LLVMInstruction,
    vals : List LLVMValue,
    blocks : List LLVMBasicBlock,
    funcs : List LLVMFunction,
    globals : List LLVMGlobal,
    last_val : LLVMValue,
}

/// Sequences each arg's own compiled fragment via `compose_seq_acc`
/// (see its own extended doc comment) instead
/// of blindly concatenating `instrs` -- a branching argument (an
/// `if`/`match` passed to a native call or constructor) used to have
/// every FOLLOWING arg's instructions silently become unreachable dead
/// code after its own branch, the exact same class of bug this whole
/// fix addresses everywhere else.
/// `acc_val` is the running "last-known value" `compose_seq` needs to
/// find the right terminal block to splice into on the NEXT arg, if
/// `acc_instrs` ends in a terminator because THIS arg turned out to be
/// branching -- irrelevant (never consulted) whenever `acc_instrs`
/// doesn't end in a terminator, i.e. `LLVMValue.void_val` is a safe
/// placeholder for the first call.
#[partial]
def compile_ntv_args_go (c : CodegenCtx) (args : List (Option Term)) (acc_instrs : List LLVMInstruction) (acc_blocks : List LLVMBasicBlock) (acc_funcs : List LLVMFunction) (acc_globals : List LLVMGlobal) (acc_vals : List LLVMValue) (acc_val : LLVMValue) : NtvArgs :=
    match args {
        List.cons opt_ rest =>
            match opt_ {
                Option.some term_ =>
                    match compile_db_term_ir c term_ {
                        CompileResult.ok ctx_t instrs val_raw blocks_t funcs_t globals_t =>
                            // See `materialize_void`'s own doc comment
                            // -- a native-call argument can't legally
                            // be `void` either.
                            match materialize_void ctx_t val_raw {
                                { ctx := ctx_tm, instrs := void_instrs, val := val_v } =>
                                    match materialize_native_bool_arg ctx_tm term_ val_v {
                                        { ctx := ctx_tb, instrs := bool_instrs, val := val } =>
                                            // The materialization instrs go in via
                                            // `compose_seq_acc`, NOT the blind
                                            // `List.append` this used to be -- see
                                            // `try_compile_let_beta_db`'s own doc comment
                                            // for the measured repro (a native
                                            // comparison whose OPERANDS need not be pure,
                                            // so the fragment can already end in a
                                            // terminator, with the boxing landing after it
                                            // as unreachable dead code that also leaves the
                                            // merge block's `ret` closed on a raw `icmp`).
                                            // Same bug class, same fix; a pure
                                            // `List.append void_instrs bool_instrs` (the
                                            // overwhelmingly common case) makes this a
                                            // strict no-op returning the fragment
                                            // unchanged. `compose_seq_acc`, not
                                            // `compose_seq`: a PURE arg
                                            // (literal/bare reference -- `triple_is_pure`)
                                            // must leave the accumulator untouched so
                                            // `acc_val` keeps identifying the block
                                            // execution is actually in (its own value
                                            // still reaches `acc_vals` below regardless).
                                            match compose_seq_acc ({ instrs := instrs, blocks := blocks_t, val := val_raw }) ({ instrs := (List.append void_instrs bool_instrs), blocks := List.empty, val := val }) {
                                                { instrs := instrs_m, blocks := blocks_m, val := val_m } =>
                                                    match compose_seq_acc ({ instrs := acc_instrs, blocks := acc_blocks, val := acc_val }) ({ instrs := instrs_m, blocks := blocks_m, val := val_m }) {
                                                        { instrs := new_instrs, blocks := new_blocks, val := new_val } =>
                                                            compile_ntv_args_go ctx_tb rest
                                                                new_instrs new_blocks
                                                                (List.append acc_funcs funcs_t)
                                                                (List.append acc_globals globals_t)
                                                                (List.cons val acc_vals)
                                                                new_val,
                                                    },
                                            },
                                    },
                            },
                    },
                Option.none =>
                    compile_ntv_args_go c rest acc_instrs acc_blocks acc_funcs acc_globals acc_vals acc_val,
            },
        List.empty =>
            { ctx := c, instrs := acc_instrs, vals := List.reverse acc_vals, blocks := acc_blocks, funcs := acc_funcs, globals := acc_globals, last_val := acc_val },
    }

#[partial]
def compile_ntv_args (c : CodegenCtx) (args : List (Option Term)) (acc_instrs : List LLVMInstruction) (acc_vals : List LLVMValue) : NtvArgs :=
    compile_ntv_args_go c args acc_instrs List.empty List.empty List.empty acc_vals LLVMValue.void_val

pub struct MaterializedVal {
    ctx : CodegenCtx,
    instrs : List LLVMInstruction,
    val : LLVMValue,
}

/// Substitutes a genuine heap-allocated Unit value for `LLVMValue.void_val`
/// wherever one is about to be used as a function-call ARGUMENT -- a real
/// call-argument position never accepts LLVM's own `void` type (only a
/// function's own RETURN type may be `void`). Mirrors the identical
/// `void_val -> alloc_constructor 0 List.empty` substitution
/// `compile_db_def_ir_body` already does for the analogous return-value
/// case (below) -- `Term.hole` (do-notation's own implicit trailing
/// `Monad.pure hole`, `desugar_do`, `lang/types.mo`) is the most common
/// source: it compiles to a bare `void_val` placeholder (there's no real
/// value to construct), and that placeholder used to flow straight into
/// `Monad.pure`'s own call argument list unchanged
/// (`compile_spine_args_go`/`compile_ntv_args_go`), producing invalid
/// LLVM (`call i64 @Monad_IO_pure(void void)`, confirmed via a real
/// `bootstrap compile cli/src/main.mo monad` failure) whenever a do-block's
/// LAST statement was a bare expression (not `return`/`let`) -- e.g.
/// `if verbose then do { ...; println (...) } else return unit` as its
/// own do-block's final statement, exactly the shape
/// `compile_loaded_modules_to_ir` (above) uses pervasively.
///
/// Safe to unconditionally append `mv_instrs` straight after whatever
/// instructions produced `v` (no `compose_seq`-style terminator-splicing
/// needed): every real call site that produces `LLVMValue.void_val`
/// (`Literal.struct_lit`/`struct_update`, `DebugName.unnamed`,
/// `Term.pi`/`Term.sort`/`Term.hole`) pairs it with
/// `List.empty` -- there's never a pending terminator to splice around
/// when `v` is actually `void_val`.
#[partial]
def materialize_void (c : CodegenCtx) (v : LLVMValue) : MaterializedVal := match v {
    LLVMValue.void_val =>
        match fresh_temp c {
            CtxStrPair.mk ctx1 temp =>
                let unit_val := LLVMValue.alloc_constructor 0 List.empty in
                let assign := LLVMInstruction.assign temp unit_val in
                { ctx := ctx1, instrs := (List.cons assign List.empty), val := (LLVMValue.var_ temp) },
        },
    _ => { ctx := c, instrs := List.empty, val := v },
}

/// A native boolean-comparison term (`I64.lt`/`.gt`/`.eq`/`.ne`, whatever
/// `term_is_native_bool_op` recognizes) compiles, via `emit_arith_instr`,
/// to a raw `icmp`-produced `i1` materialized into a `var_` temp --
/// deliberately left UNBOXED there so `ensure_i1_cond`'s "is this
/// condition already a genuine i1" fast path (keyed off this SAME
/// `term_is_native_bool_op` check on the SOURCE TERM, not the compiled
/// value -- this backend tracks no real per-register type, `llvm_value_
/// type (var_ x)` is hardcoded `i64_` regardless of what the register
/// actually holds) can use it directly as a branch condition with no
/// unboxing round-trip. That's correct for an `if`'s own condition, but
/// wrong the moment the SAME comparison is used as an ORDINARY VALUE --
/// a function-call argument, a constructor field, ... -- nothing
/// downstream can tell "this `var_` is secretly `i1`" apart from a
/// genuine `i64`, so the raw i1 register ends up passed to a callee
/// call verbatim, declared `i64` in the call's own text. Confirmed as a
/// real gap via `bootstrap compile cli/src/main.mo monad`'s own self-compile
/// (`lang/parser/diagnostic.mo`'s `line_end_after_go`, `not (a < b)`):
/// `call i64 @Bool_not(i64 %tN)` where `%tN` was actually declared `i1`
/// -- `llc: '%tN' defined with type 'i1' but expected 'i64'`.
///
/// Fixed by boxing into a genuine heap-allocated, tagged Bool object
/// whenever the ARGUMENT TERM (not the compiled value -- same
/// term-shape-based approach `ensure_i1_cond` already relies on) is a
/// native comparison: `zext` the raw `i1` to `i64` first (arithmetic on
/// it, like `NativeWrapKind.bool_result`'s existing `2 - raw` mapping
/// below, needs a real i64 operand -- `show_arith`'s `sub` rendering
/// hardcodes `i64` for both operands, and a genuinely `i1`-declared
/// register there would repeat this exact same mismatch one level down),
/// then map 1/0 -> Bool.true/false's own tags (1/2) the same way.
#[partial]
def materialize_native_bool_arg (c : CodegenCtx) (t : Term) (v : LLVMValue) : MaterializedVal :=
    box_raw_i1_if c (term_is_native_bool_op t) v

/// The boxing itself, under a decision the caller has already made --
/// `materialize_native_bool_arg` decides from the TERM, and
/// `materialize_terminal_ret` from the emitted value (`terminal_ret_is_raw_i1`).
#[partial]
def box_raw_i1_if (c : CodegenCtx) (needs_boxing : Bool) (v : LLVMValue) : MaterializedVal :=
    if needs_boxing
    then
        match fresh_temp c {
            CtxStrPair.mk ctx1 zext_temp =>
                match fresh_temp ctx1 {
                    CtxStrPair.mk ctx2 tag_temp =>
                        match fresh_temp ctx2 {
                            CtxStrPair.mk ctx3 con_temp =>
                                let zext_instr := LLVMInstruction.assign zext_temp (LLVMValue.zext v LLVMType.i1_ LLVMType.i64_) in
                                let tag_val := LLVMValue.sub (LLVMValue.int_ 2) (LLVMValue.var_ zext_temp) in
                                let tag_instr := LLVMInstruction.assign tag_temp tag_val in
                                let con_val := LLVMValue.call "alloc_constructor" LLVMType.i64_ (List.cons (LLVMValue.var_ tag_temp) (List.cons (LLVMValue.int_ 0) List.empty)) false in
                                let con_instr := LLVMInstruction.assign con_temp con_val in
                                { ctx := ctx3, instrs := (List.cons zext_instr (List.cons tag_instr (List.cons con_instr List.empty))), val := (LLVMValue.var_ con_temp) },
                        },
                },
        }
    else { ctx := c, instrs := List.empty, val := v }

pub struct BranchMaterializeResult {
    ctx : CodegenCtx,
    instrs : List LLVMInstruction,
    val : LLVMValue,
}

/// A `then`/`else` branch (`build_db_if_blocks`) or `match` case body
/// (`build_match_case_block`) whose value is about to become a `phi`
/// operand needs the SAME materialization call-argument positions
/// already get (`materialize_void`/`materialize_native_bool_arg` above)
/// -- a phi is just as intolerant of a raw `void_val` or a secretly-`i1`
/// native-comparison result as a call argument is, and this codebase's
/// own PhiPair construction (`build_merge_result`/`build_match_case_
/// block`) used `then_val`/`else_val`/`val_r` completely unmaterialized
/// until this fix. Confirmed as a real gap via `bootstrap compile
/// cli/src/main.mo monad`'s own self-compile (`line_col_scan_direct`,
/// `lang/parser/diagnostic.mo`): an `if`'s `then` branch compiling to a
/// bare `void_val` (a `Term.hole`-shaped body) merged against the `else`
/// branch's real `i64` result -- `llc: void type only allowed for
/// function results`, the exact same class of error the string-literal-
/// vs-computed-string phi fix addressed, just for `void` instead of a
/// pointer.
///
/// Skips materialization entirely when `raw_instrs` already ends in a
/// terminator (the branch is itself a nested if/match that returns
/// directly and never reaches the enclosing merge block at all --
/// `build_match_case_block`'s own prior doc comment already documents
/// this shape for match arms; the same reasoning applies to `if`
/// branches) -- `raw_val` is irrelevant there (no phi entry is
/// contributed for it either way), and appending instructions after an
/// already-real terminator would itself be the "dead code after
/// terminator" bug class this file's `compose_seq` exists to avoid
/// elsewhere.
#[partial]
def materialize_branch_val (c : CodegenCtx) (term_ : Term) (raw_instrs : List LLVMInstruction) (raw_val : LLVMValue) : BranchMaterializeResult :=
    if ends_with_terminator raw_instrs
    then { ctx := c, instrs := raw_instrs, val := raw_val }
    else
        match materialize_void c raw_val {
            { ctx := c1, instrs := void_instrs, val := val_v } =>
                match materialize_native_bool_arg c1 term_ val_v {
                    { ctx := c2, instrs := bool_instrs, val := val } =>
                        { ctx := c2, instrs := List.append raw_instrs (List.append void_instrs bool_instrs), val := val },
                },
        }

#[partial]
def compile_ntv_ir (c : CodegenCtx) (native : Native) : CompileResult :=
    match native {
        Native.mk name num_args args =>
            let name_str := symbol_identifier name in
            let llvm_name := extract_base_name name_str in
            let fn_name := String.concat "monad_" llvm_name in
            match compile_ntv_args c args List.empty List.empty {
                { ctx := ctx_args, instrs := all_instrs, vals := all_vals, blocks := all_blocks, funcs := all_funcs, globals := all_globals, last_val := args_last_val } =>
                    match fresh_temp ctx_args {
                        CtxStrPair.mk ctx_t temp =>
                            let call_val := LLVMValue.call fn_name LLVMType.i64_ all_vals false in
                            let assign_instr := LLVMInstruction.assign temp call_val in
                            // Args' own instrs must run BEFORE the call
                            // that consumes their values, not after --
                            // `List.cons assign_instr all_instrs`
                            // (prepending) used to put the call FIRST,
                            // silently using not-yet-computed argument
                            // registers whenever an arg actually needed
                            // real instructions to compute (anything
                            // beyond a bare literal/local-var reference
                            // -- confirmed as the source of the
                            // `call i64 @monad_print_str(void void)`
                            // corruption seen while chasing the
                            // separate let/if-argument bug this file's
                            // `compose_seq` now also fixes).
                            //
                            // `compose_seq` (not a blind append) -- see
                            // `NtvArgs.last_val`'s own doc comment: if
                            // the LAST arg was itself branching,
                            // `all_instrs` already ends in a real
                            // terminator, and this call's own assign
                            // instr must be spliced into that arg's own
                            // merge block, not appended after its branch.
                            match compose_seq ({ instrs := all_instrs, blocks := all_blocks, val := args_last_val }) ({ instrs := (List.cons assign_instr List.empty), blocks := List.empty, val := (LLVMValue.var_ temp) }) {
                                { instrs := final_instrs, blocks := final_blocks, val := final_val } =>
                                    CompileResult.ok ctx_t final_instrs final_val final_blocks all_funcs all_globals,
                            },
                    },
            },
    }

#[partial]
def compile_con_ir (c : CodegenCtx) (con : Con) : CompileResult :=
    match con {
        Con.mk name typ_name num_args args =>
            match compile_ntv_args c args List.empty List.empty {
                { ctx := ctx_args, instrs := all_instrs, vals := all_vals, blocks := all_blocks, funcs := all_funcs, globals := all_globals, last_val := args_last_val } =>
                    match fresh_temp ctx_args {
                        CtxStrPair.mk ctx_t temp =>
                            // Call the @alloc_constructor runtime function
                            // alloc_constructor takes (tag, field_count) and allocates space for fields
                            // The tag is owner-qualified from `typ_name` (stage
                            // 11.4) when the ctx table carries that alias,
                            // composite bare#arity otherwise -- see
                            // `constructor_tag_owned`.
                            let tag_val := constructor_tag_owned c (symbol_identifier name) (Option.some typ_name) (List.length all_vals) in
                            let alloc_fn := ctor_alloc_fn c name (Option.some typ_name) (List.length all_vals) in
                            let alloc_val : LLVMValue :=
                                if String.beq alloc_fn "alloc_constructor_owned"
                                then LLVMValue.call "alloc_constructor_owned" LLVMType.i64_
                                    (List.cons (LLVMValue.int_ tag_val) (List.cons (LLVMValue.int_ (List.length all_vals)) List.empty)) false
                                else LLVMValue.alloc_constructor tag_val all_vals in
                            let assign_instr := LLVMInstruction.assign temp alloc_val in
                            // alloc_constructor only ALLOCATES the fields
                            // array -- it has no way to accept field
                            // values itself, so every argument needs its
                            // own @monad_set_field call to actually write
                            // it into the object (previously missing
                            // entirely: any constructor with 1+ arguments,
                            // e.g. `some 42`, allocated a correctly
                            // tagged/sized-but-uninitialized object).
                            match build_set_field_instrs (LLVMValue.var_ temp) all_vals 0 ctx_t {
                                { ctx := ctx_set, instrs := set_instrs } =>
                                    // `compose_seq` (not a blind append) --
                                    // see `NtvArgs.last_val`'s own doc
                                    // comment: if the LAST arg was itself
                                    // branching, `all_instrs` already ends
                                    // in a real terminator, and this
                                    // constructor's own alloc/set-field
                                    // instrs must be spliced into that
                                    // arg's own merge block, not appended
                                    // after its branch.
                                    match compose_seq ({ instrs := all_instrs, blocks := all_blocks, val := args_last_val }) ({ instrs := (List.cons assign_instr set_instrs), blocks := List.empty, val := (LLVMValue.var_ temp) }) {
                                        { instrs := final_instrs, blocks := final_blocks, val := final_val } =>
                                            CompileResult.ok ctx_set final_instrs final_val final_blocks all_funcs all_globals,
                                    },
                            },
                    },
            },
    }

pub struct SetFieldResult {
    ctx : CodegenCtx,
    instrs : List LLVMInstruction,
}

/// One @monad_set_field call per already-compiled argument value, in
/// order -- the write half of constructor field storage (monad_get_field
/// is the read half, used by match dispatch).
#[partial]
def build_set_field_instrs (obj_val : LLVMValue) (vals : List LLVMValue) (idx : I64) (c : CodegenCtx) : SetFieldResult :=
    match vals {
        List.empty => { ctx := c, instrs := List.empty },
        List.cons v rest =>
            match fresh_temp c {
                CtxStrPair.mk ctx1 temp =>
                    let set_call := LLVMValue.call "monad_set_field" LLVMType.i64_ (List.cons obj_val (List.cons (LLVMValue.int_ idx) (List.cons v List.empty))) false in
                    let set_instr := LLVMInstruction.assign temp set_call in
                    match build_set_field_instrs obj_val rest (idx + 1) ctx1 {
                        { ctx := ctx2, instrs := rest_instrs } =>
                            { ctx := ctx2, instrs := (List.cons set_instr rest_instrs) },
                    },
            },
    }

pub struct IfLabels {
    ctx_after : CodegenCtx,
    then_label : String,
    else_label : String,
    merge_label : String,
}

#[partial]
def build_if_labels (c : CodegenCtx) : IfLabels :=
    match fresh_label c "then" {
        CtxStrPair.mk ctx1 tl =>
            match fresh_label ctx1 "else" {
                CtxStrPair.mk ctx2 el =>
                    match fresh_label ctx2 "merge" {
                        CtxStrPair.mk ctx3 ml =>
                            { ctx_after := ctx3, then_label := tl, else_label := el, merge_label := ml }
                    },
            },
    }

#[partial]
def build_branch_block (label : String) (merge_label : String) (instrs : List LLVMInstruction) : LLVMBasicBlock :=
    if ends_with_terminator instrs
    then LLVMBasicBlock.mk label instrs
    else LLVMBasicBlock.mk label (List.append instrs (List.cons (LLVMInstruction.jump merge_label) List.empty))

#[partial]
def ends_with_terminator (instrs : List LLVMInstruction) : Bool := match instrs {
    List.empty => false,
    List.cons hd tl => match tl {
        List.empty => is_terminator_instr hd,
        List.cons x y => ends_with_terminator tl,
    },
}

#[partial]
def is_terminator_instr (instr : LLVMInstruction) : Bool := match instr {
    LLVMInstruction.branch a b c => true,
    LLVMInstruction.jump a => true,
    LLVMInstruction.ret a => true,
    LLVMInstruction.assign a b => false,
    LLVMInstruction.store _a _pty _b => false,
    LLVMInstruction.comment a => false,
    // A void call (`monad_release`) falls straight through to the
    // next instruction, same as any other statement -- not a
    // terminator.
    LLVMInstruction.call_void a => false,
    // NOT a terminator. Also why a marker must never sit last in a list:
    // `ends_with_terminator` reads only the final element.
    LLVMInstruction.loc_marker _loc => false,
}

// ─── Safe sequential composition (fixes a real "dropped continuation"
// codegen bug) ──────────────────────────────────────────────────────
//
// Every "combine a sub-expression's compiled result into a bigger
// context" call site in this file used to just concatenate the two
// instruction lists directly (`List.append a_instrs b_instrs`),
// assuming `a_instrs` was always safe to keep appending to. That's
// true for an ordinary computation (arithmetic, a call, a constructor
// alloc) but WRONG whenever `a` is itself an `if`/`match`: its own
// returned `instrs` field ends in a real branch (the condition-check
// `br`), and its actual VALUE lives in a `merge`/case block sitting in
// `blocks`, closed with its own `ret <val>` — a convention that's only
// correct when that `if`/`match` IS the enclosing function's own final
// answer (compile_db_def_ir's own doc comment already documents relying
// on exactly this). Appending `b_instrs` straight after `a_instrs` puts
// it AFTER that branch — unreachable, dead code — while the merge
// block's own `ret <val>` becomes the function's REAL, wrong, early
// answer, silently skipping `b_instrs` entirely.
//
// Confirmed via a minimal repro (not specific to any one call site
// above): `let x := (if true then 1 else 2) in helper x` used to
// compile AND RUN successfully, but returned 1, not `helper(1) = 2` —
// `helper` was never actually called. (`let x := v in body` desugars
// to `(fn x => body) v`, so this hits exactly the "argument is a
// branching sub-expression" combine sites below.)
//
// `compose_seq a b` is the fix: sequences `b` after `a`, correctly
// splicing `b` into `a`'s own merge/case block (identified by searching
// `a`'s own `blocks` for the one ending in `ret <a's val>`) instead of
// blindly appending, whenever `a`'s own `instrs` already ends in a
// terminator. Recursively correct even for a "branching sub-expression
// feeding into ANOTHER branching sub-expression" chain (`b` itself
// ending in a terminator too) — see `splice_into_terminal_block`'s own
// doc comment for how. Degrades to the original plain-concatenation
// behavior whenever `a` isn't itself branching, i.e. the overwhelming
// majority of real code — this changes nothing about ordinary,
// non-branching compilation.
pub struct Triple {
    instrs : List LLVMInstruction,
    blocks : List LLVMBasicBlock,
    val : LLVMValue,
}

#[partial]
def compose_seq (a : Triple) (b : Triple) : Triple := match a {
    { instrs := a_instrs, blocks := a_blocks, val := a_val } => match b {
        { instrs := b_instrs, blocks := b_blocks, val := b_val } =>
            if ends_with_terminator a_instrs then
                match splice_into_terminal_block a_blocks a_val b_instrs b_val {
                    Option.some rewritten =>
                        { instrs := a_instrs, blocks := append_blocks rewritten b_blocks, val := b_val }
                    // Couldn't find a's own terminal block (shouldn't
                    // happen given compile_db_if_ir/compile_case_arms_ir's
                    // own invariant that a branching term's LAST
                    // appended block is always closed with `ret <its
                    // own reported val>` — but stay total/safe rather
                    // than crash if that invariant is ever violated by
                    // something not yet accounted for here).
                    Option.none =>
                        { instrs := List.append a_instrs b_instrs, blocks := append_blocks a_blocks b_blocks, val := b_val }
                }
            else
                { instrs := List.append a_instrs b_instrs, blocks := append_blocks a_blocks b_blocks, val := b_val }
    },
}

/// True when a compiled fragment contributes NO code at all -- no
/// instructions and no blocks: a literal, a bare parameter/global/
/// function reference, or a const-folded native op. Such a fragment
/// moves execution nowhere, so at ACCUMULATION call sites (argument
/// lists, native operands -- `compose_seq_acc` below) it must not
/// perturb the running splice-target token; see `compose_seq_acc`'s
/// own doc comment for the corruption composing it anyway causes.
#[partial]
def triple_is_pure (t : Triple) : Bool := match t {
    { instrs := i_s, blocks := b_s, val := _v_s } => match i_s {
        List.empty => match b_s {
            List.empty => true,
            List.cons _ _ => false,
        },
        List.cons _ _ => false,
    },
}

/// `compose_seq` for ACCUMULATION call sites -- argument lists
/// (`compile_ntv_args_go`/`compile_spine_args_go`), native operands
/// (`compile_native_app_db`), callee-with-spine
/// (`compile_general_db_call`) -- where `b`'s own value is NOT the
/// expression's semantic result, only a token threaded onward as the
/// NEXT compose step's splice-target identifier. A pure `b` (see
/// `triple_is_pure`) contributes no code and moves execution nowhere,
/// so here it must be a complete NO-OP returning `a` UNCHANGED
/// (`a.val` still identifies the block execution is actually in).
/// Plain `compose_seq` would instead splice into `a`'s terminal block
/// and rewrite its `ret <a.val>` to `ret <b.val>` -- destroying the
/// previous argument's computed value (its phi) AND, whenever `b.val`
/// is a literal, leaving a token `llvm_value_eq` deliberately never
/// matches (see its own doc comment), so every FOLLOWING compose
/// step degrades into dead code flat-appended after the branch while
/// the corrupted `ret <literal>` silently stays the function's real
/// early return. Exact mechanism behind `{ x with f := x.f + 1 }`
/// miscompiling to `ret i64 1` (the literal `1` operand of the `+`,
/// following the projected-field match) and v29's
/// `module_info_cache_insert`/`module_info_cache_hit` SIGSEGVs.
/// NOT a drop-in replacement everywhere: where `b`'s value IS the
/// expression's own result (a let's body in
/// `try_compile_let_beta_db`, a def body), the pure-`b` ret rewrite
/// is load-bearing -- those callers keep plain `compose_seq`.
#[partial]
def compose_seq_acc (a : Triple) (b : Triple) : Triple :=
    if triple_is_pure b then a else compose_seq a b

/// Finds the block among `blocks` that ends in `ret <target_val>`
/// (structurally — same SSA temp/global name, `llvm_value_eq`) and
/// rewrites it in place (preserving its own label, so every existing
/// `br`/`jump` INTO that block from elsewhere still resolves): drops
/// its own trailing `ret`, appends `extra_instrs`, then re-closes with
/// a fresh `ret <extra_val>` — UNLESS `extra_instrs` itself already
/// ends in a terminator (it's itself a branching sub-expression), in
/// which case nothing more is appended: `extra_instrs`'s own nested
/// structure already closes correctly with `ret <extra_val>` somewhere
/// inside its own blocks (which `compose_seq` appends alongside), and
/// adding another `ret` here would just make THAT unreachable too —
/// this is what makes chained/nested branching sub-expressions compose
/// correctly, not just a single level.
#[partial]
def splice_into_terminal_block (blocks : List LLVMBasicBlock) (target_val : LLVMValue) (extra_instrs : List LLVMInstruction) (extra_val : LLVMValue) : Option (List LLVMBasicBlock) := match blocks {
    List.empty => Option.none,
    List.cons b rest =>
        match b {
            LLVMBasicBlock.mk label instrs =>
                if block_ends_with_ret_of instrs target_val then
                    let without_ret := drop_last_instr instrs in
                    let merged := List.append without_ret extra_instrs in
                    let new_instrs :=
                        if ends_with_terminator extra_instrs
                        then merged
                        else List.append merged (List.cons (LLVMInstruction.ret extra_val) List.empty) in
                    Option.some (List.cons (LLVMBasicBlock.mk label new_instrs) rest)
                else
                    match splice_into_terminal_block rest target_val extra_instrs extra_val {
                        Option.some rewritten => Option.some (List.cons b rewritten),
                        Option.none => Option.none,
                    },
        },
}

#[partial]
def block_ends_with_ret_of (instrs : List LLVMInstruction) (target_val : LLVMValue) : Bool := match instrs {
    List.empty => false,
    List.cons i rest => match rest {
        List.empty => instr_is_ret_of i target_val,
        List.cons _ _ => block_ends_with_ret_of rest target_val,
    },
}

#[partial]
def instr_is_ret_of (i : LLVMInstruction) (target_val : LLVMValue) : Bool := match i {
    LLVMInstruction.ret v => llvm_value_eq v target_val,
    LLVMInstruction.branch a b c => false,
    LLVMInstruction.jump a => false,
    LLVMInstruction.assign a b => false,
    LLVMInstruction.store _a _pty _b => false,
    LLVMInstruction.comment a => false,
    // Not a `ret`.
    LLVMInstruction.call_void a => false,
    LLVMInstruction.loc_marker _loc => false,
}

/// Structural equality over every ATOMIC `LLVMValue` variant that
/// uniquely, unambiguously identifies ONE logical value within a single
/// function's compilation -- these are the variants that can plausibly
/// appear as a `Triple.val`/"running composed result" threaded through
/// `compose_seq`'s repeated splice-target search
/// (`splice_into_terminal_block`/`retarget_terminal_ret`). NOT just
/// `var_` (a branching sub-expression's own fresh SSA phi/call temp,
/// `compile_db_if_ir`/`build_merge_result`'s own `fresh_temp`-allocated
/// result). A bare, unrebound function-parameter reference compiles to
/// `LLVMValue.parm_`, not `var_` -- confirmed as a real gap via a minimal
/// standalone repro isomorphic to `build_db_if_blocks`'s own call to
/// `build_merge_result` (a chained dot-access match immediately followed
/// by a bare parameter, immediately followed by more dot-access matches,
/// all as sibling call arguments): once a `parm_` value got spliced into
/// a block's `ret` as the running composed value, the NEXT `compose_seq`
/// step's search for that exact `parm_` value always returned `false`
/// (old code's wildcard `_ => false` for any non-`var_` pair, even two
/// structurally-identical ones), so `splice_into_terminal_block` could
/// never find that block again -- silently falling back to flat
/// concatenation instead of splicing, corrupting every subsequent
/// argument's control flow into unreachable, unlabeled dead code and
/// leaving the earlier block permanently `ret`ing the stale value instead
/// of its real continuation. `global_`/`fn_ref` are the same shape
/// (`idx`/`name` uniquely picks out one specific parameter/global/
/// function within this compilation) so get the same treatment.
///
/// Deliberately NOT extended to `int_`/`int32_`/`bool_`/`void_val`: a
/// bare literal is NOT a unique identifier the way a parameter index or
/// global/function name is -- two UNRELATED branches within the same
/// accumulated `blocks` list can each legitimately `ret` the identical
/// literal (e.g. two different arms both happening to return `0`, or two
/// different Unit-typed computations both `ret`ing `void_val`) without
/// being "the same running composed value" `compose_seq` is trying to
/// splice into. Treating those as equal would make `splice_into_terminal_
/// block` match the WRONG (coincidentally-identical-valued but logically
/// unrelated) block, so those four variants were dropped from an earlier,
/// broader version of this function on principle -- NOT because doing so
/// was confirmed to fix a live bug (a runtime crash surfaced once the
/// self-compile got far enough to actually RUN the resulting binary --
/// `strlen` segfaulting on a garbage `String` -- persisted identically
/// with or without the literal cases, so it has a different, not yet
/// root-caused source; still worth keeping this function narrow to its
/// PROVEN-necessary variants regardless). Every compound/expression
/// variant (`call`,
/// `add`, `icmp_eq`, `phi`, ...) still falls through to `false` via the
/// wildcard -- none of those should ever legitimately appear as a splice
/// target either (a `Triple.val` is always some atomic identifier, never
/// a live unassigned expression).
#[partial]
def llvm_value_eq (a : LLVMValue) (b : LLVMValue) : Bool := match a {
    LLVMValue.var_ na => match b {
        LLVMValue.var_ nb => String.beq na nb,
        _ => false,
    },
    LLVMValue.parm_ ia => match b {
        LLVMValue.parm_ ib => I64.beq ia ib,
        _ => false,
    },
    LLVMValue.global_ na => match b {
        LLVMValue.global_ nb => String.beq na nb,
        _ => false,
    },
    LLVMValue.fn_ref na => match b {
        LLVMValue.fn_ref nb => String.beq na nb,
        _ => false,
    },
    _ => false,
}

// ─── Free-variable computation for closure capture ─────────────────────
//
// A lifted lambda (`compile_db_lam_ir`, below) is compiled into a
// brand-new, independent top-level LLVM function -- so any name its
// body references that isn't its own parameter must be explicitly
// CAPTURED (read out of its own closure instance's env array at
// runtime, see `monad_closure_get_env`/`monad_closure_set_env`,
// `runtime/src/runtime.c`) rather than referenced directly, which
// would produce a dangling cross-function SSA reference (`llc: use of
// undefined value`) the moment it referred to anything bound in the
// ENCLOSING function. `free_names_of_term` computes exactly the set of
// names a `Term` references that are NOT bound somewhere inside that
// same `Term` (i.e. its free variables), given the names already bound
// by the ENCLOSING scope at the point this `Term` appears (`bound`,
// threaded through and grown at each binder). Name-based throughout
// (matches `ctx_lookup_local`'s own name-based, not de-Bruijn-index-
// based, scoping convention -- `compile_db_term_ir`'s `Term.var` case
// never consults `idx` at all).
//
// Deliberately a separate, shadow-AWARE family from
// `collect_referenced_names` (below, in the reachability-analysis
// section) -- that one collects EVERY name a `Term` references,
// including ones that are actually locally bound (e.g. a lambda's own
// parameter, or an inner match arm's own binder), which is exactly
// right for its own purpose (a conservative reachability
// over-approximation) but wrong here: capturing a name that's actually
// bound INSIDE the lambda's own body, not free at all, would shadow the
// real (inner) binding with a stale captured value.
/// Intersects a raw free-name list against the CURRENT `CodegenCtx`'s
/// actual locals -- only names that resolve to a real LOCAL binding
/// here are genuine capture candidates. A name that's free in the body
/// but resolves to `Option.none` here is a global/constructor/def
/// reference, correctly excluded (left to the existing global-lookup
/// path inside the lifted function, unchanged).
#[partial]
def build_capture_list (c : CodegenCtx) (names : List Identifier) : List LocalBinding := match names {
    List.empty => List.empty,
    List.cons n rest =>
        match ctx_lookup_local c n {
            Option.some val =>
                let binding : LocalBinding := LocalBinding.mk n val in
                List.cons binding (build_capture_list c rest),
            Option.none => build_capture_list c rest,
        },
}

#[partial]
def captures_to_vals (captures : List LocalBinding) : List LLVMValue := match captures {
    List.empty => List.empty,
    List.cons cap rest =>
        match cap {
            LocalBinding.mk _cname cval => List.cons cval (captures_to_vals rest),
        },
}

pub struct GetEnvResult {
    ctx : CodegenCtx,
    instrs : List LLVMInstruction,
}

/// Binds each captured name, in order, to a fresh
/// `@monad_closure_get_env` call reading from THIS closure instance's
/// own env array (`self = parm_ 0`, the lifted function's own new
/// leading param -- see `compile_db_lam_ir`'s own doc comment) -- the
/// read half mirroring `build_set_env_instrs` below. Order MUST match
/// `build_set_env_instrs`'s/`captures_to_vals`'s own iteration order --
/// both are driven by the SAME `captures` list, built once, so this
/// holds by construction.
#[partial]
def build_get_env_instrs (c : CodegenCtx) (captures : List LocalBinding) (idx : I64) : GetEnvResult := match captures {
    // The trailing comma here is LOAD-BEARING, not style -- without it,
    // this case's body (`{ ctx := c, instrs := List.empty }`) is a
    // struct literal whose last field value is a bare identifier
    // (`List.empty`), and the expression parser's application-chain
    // continuation (`expr_climb_rest`, lang/parser.mo) doesn't stop at
    // the newline: it keeps parsing further atoms as more curried args,
    // swallowing the NEXT case's own constructor name and bound pattern
    // names (`List.cons cap rest`) as if they were extra arguments to
    // this case's body. That corrupted the match's own case list with a
    // wrong/empty constructor name -- see `plans/implementations/
    // 2026-08-30-match-case-comma-parser-bug.md` for the full
    // root-cause writeup. `match_case_name`'s own `dotted_identifier`
    // call now fails loudly instead of silently accepting the resulting
    // empty name (see that same doc), but the actual fix here is this
    // comma: never omit the trailing comma after a match case whose body
    // ends in a bare identifier/call (anything that could itself be a
    // curried application head).
    List.empty => { ctx := c, instrs := List.empty },
    List.cons cap rest =>
        match cap {
            LocalBinding.mk cname _cval =>
                match fresh_temp c {
                    CtxStrPair.mk ctx1 temp =>
                        let get_call := LLVMValue.call "monad_closure_get_env" LLVMType.i64_
                            (List.cons (LLVMValue.parm_ 0) (List.cons (LLVMValue.int_ idx) List.empty)) false in
                        let get_instr := LLVMInstruction.assign temp get_call in
                        let ctx2 := ctx_bind_local ctx1 cname (LLVMValue.var_ temp) in
                        match build_get_env_instrs ctx2 rest (idx + 1) {
                            { ctx := ctx3, instrs := rest_instrs } => { ctx := ctx3, instrs := List.cons get_instr rest_instrs },
                        },
                },
        },
}

pub struct SetEnvResult {
    ctx : CodegenCtx,
    instrs : List LLVMInstruction,
}

/// One `@monad_closure_set_env` call per captured value, in order --
/// mirrors `build_set_field_instrs` (above) exactly, just against the
/// closure's own distinct env-array layout (`monad_closure_set_env`,
/// `runtime/src/runtime.c`).
#[partial]
def build_set_env_instrs (obj_val : LLVMValue) (vals : List LLVMValue) (idx : I64) (c : CodegenCtx) : SetEnvResult := match vals {
    // See `build_get_env_instrs`'s own doc comment above -- this trailing
    // comma is load-bearing for the exact same reason (bare-identifier
    // struct-literal field value + no comma corrupts the NEXT case's own
    // constructor name via the expression parser's application-chain
    // continuation).
    List.empty => { ctx := c, instrs := List.empty },
    List.cons v rest =>
        match fresh_temp c {
            CtxStrPair.mk ctx1 temp =>
                let set_call := LLVMValue.call "monad_closure_set_env" LLVMType.i64_
                    (List.cons obj_val (List.cons (LLVMValue.int_ idx) (List.cons v List.empty))) false in
                let set_instr := LLVMInstruction.assign temp set_call in
                match build_set_env_instrs obj_val rest (idx + 1) ctx1 {
                    { ctx := ctx2, instrs := rest_instrs } => { ctx := ctx2, instrs := List.cons set_instr rest_instrs },
                },
        },
}

// This is reached ONLY for a genuinely NESTED `Term.lam` appearing in
// VALUE position -- a top-level def's own OUTER, param-introducing
// lambdas never reach here (`compile_db_def_ir` peels those off first
// via `strip_db_lams`/`collect_db_params`, building the LLVMFunction's
// params directly), and a lambda immediately APPLIED as a beta-redex
// (`(\x -> body) arg`, i.e. a `let`) is special-cased earlier by
// `compile_db_app_ir`, before its head ever reaches the general
// `Term.lam` dispatch here. So every lambda this function lifts is one
// some OTHER call's argument (or a stored/returned value) will apply
// dynamically via `apply_closureN` -- e.g. every do-notation
// continuation passed as `Monad.bind`'s own second argument, whose
// compiled instance body (`match a { io a => f a }`) applies its `f`
// parameter exactly that way. Returning a bare `LLVMValue.fn_ref` (a
// raw code pointer, not a `Closure*`) used to leave that call reading
// `((Closure*)fn_ptr)->entry` off the LIFTED FUNCTION'S OWN machine
// code as if it were a heap-allocated `Closure` struct -- confirmed as
// a real gap via direct repro (a do-block whose bind continuation
// segfaulted inside `apply_closure1`, called with the raw lambda
// symbol instead of a boxed closure). Box it via `alloc_closure`
// instead, mirroring the identical, already-correct fix for a NAMED
// global def referenced as a first-class value (`compile_db_term_ir`'s
// own `Term.var`/arity>0 case, just above).
///
/// **Free-variable capture** (see the `free_names_of_term`/
/// `build_capture_list`/`build_get_env_instrs`/`build_set_env_instrs`
/// family, just above): this lambda's body may reference names bound
/// in its ENCLOSING function's own scope (e.g. an earlier do-notation
/// statement's bound name) -- since the lambda is lifted into a
/// genuinely separate top-level LLVM function, those references can't
/// resolve to the outer function's own registers (`llc` correctly
/// rejects that as `use of undefined value`). Instead: compute the
/// body's free names, capture their CURRENT values into the closure's
/// own env array at allocation time (`monad_closure_set_env`), and
/// prepend `monad_closure_get_env` reads at the top of the lifted
/// function's own body to rebind them locally before compiling `body`
/// for real. The lifted function gains a new leading `self` parameter
/// (`p0`, the closure pointer itself) so it can identify which closure
/// INSTANCE it's running as (`apply_closureN`, `runtime.c`, now
/// uniformly passes it) -- the lambda's own real parameter shifts to
/// `p1`.
/// Compile a located term: record the position, compile the term under it,
/// and PREPEND a marker so every instruction the term produced carries it.
///
/// Prepend, never append. `ends_with_terminator` inspects an instruction
/// list's LAST element and `drop_last_instr` (`codegen/util.mo`) drops
/// it blindly, so a marker sitting at the end of a list would be read as a
/// terminator or silently discarded. Prepending holds that invariant by
/// construction rather than by remembering it.
///
/// `current_loc` is restored to the caller's on the way out: a location is
/// scoped to the term it was written on, and leaking it outward would
/// attribute a sibling's instructions to this term's line.
#[partial]
def compile_located_term_ir (c : CodegenCtx) (loc : Location) (inner : Term) : CompileResult :=
    match compile_db_term_ir { c with current_loc := dbg_loc_of_location loc } inner {
        CompileResult.ok c2 instrs val blocks funcs globals =>
            CompileResult.ok { c2 with current_loc := c.current_loc }
                (prepend_loc_marker loc instrs)
                val blocks funcs globals,
    }

/// A marker is only worth emitting if the term produced instructions to
/// attribute to it -- one before an empty list would end up at the END of
/// whatever list it is spliced into, which is the shape the prepend rule
/// exists to avoid.
#[partial]
def prepend_loc_marker (loc : Location) (instrs : List LLVMInstruction) : List LLVMInstruction :=
    match instrs {
        List.empty => List.empty,
        List.cons _ _ => prepend_loc_marker_go (dbg_loc_of_location loc) instrs,
    }

#[partial]
def prepend_loc_marker_go (d : Option DbgLoc) (instrs : List LLVMInstruction) : List LLVMInstruction :=
    match d {
        Option.some dl => List.cons (LLVMInstruction.loc_marker dl) instrs,
        Option.none => instrs,
    }

#[partial]
def compile_db_lam_ir (c : CodegenCtx) (bnd : Binder) (typ : Term) (body : Term) : CompileResult :=
    match fresh_label c "lambda" {
        CtxStrPair.mk ctx1 lam_name =>
            let name : Identifier := match binder_name bnd {
                named id => id,
                unnamed => Identifier.id "x",
            } in
            // Free vars of body, excluding the lambda's own param;
            // intersected against what's a REAL local at THIS call
            // site (the ENCLOSING function's own ctx, `ctx1`) -- see
            // `free_names_of_term`/`build_capture_list`'s own doc
            // comments.
            let raw_free := dedup_idents (free_names_of_term (List.cons name List.empty) body) in
            let captures := build_capture_list ctx1 raw_free in
            let capture_vals := captures_to_vals captures in

            // Fresh, EMPTY-locals ctx for the lifted function's own
            // body -- must NOT carry the outer function's locals
            // forward (see `ctx_reset_locals`'s own doc comment, the
            // actual fix). `p0` = self (the closure pointer), `p1` =
            // the lambda's own real formal param -- shifted by one
            // from before.
            let ctx_inner0 := ctx_reset_locals ctx1 in
            let ctx_inner1 := ctx_bind_local ctx_inner0 name (LLVMValue.parm_ 1) in
            match build_get_env_instrs ctx_inner1 captures 0 {
                { ctx := ctx_inner2, instrs := get_env_instrs } =>
                    match compile_db_term_ir ctx_inner2 body {
                        CompileResult.ok ctx2_raw instrs_r val_r blocks_r funcs_r globals_r =>
                            // `ctx2_raw`'s own `locals` is still the
                            // lifted function's reset-and-rebuilt list
                            // (only its own param + captures) -- restore
                            // the ENCLOSING function's original locals
                            // (`c`, this call's own starting ctx) before
                            // handing control back to it, carrying
                            // forward only `ctx2_raw`'s updated
                            // `next_temp`/`next_label` counters. See
                            // `ctx_restore_locals`'s own doc comment --
                            // this is a real, distinct bug from the one
                            // `ctx_reset_locals` fixes: without this, a
                            // SECOND lifted lambda compiled later in the
                            // SAME enclosing function's body silently
                            // loses every local the first one's own
                            // reset ctx never had.
                            let ctx2 := ctx_restore_locals c ctx2_raw in
                            let body_instrs := List.append get_env_instrs instrs_r in
                            // Only append the body's own `ret` when the
                            // entry block does not ALREADY end in a
                            // terminator. A lifted lambda whose body is
                            // an `if`/`match` compiles its entry
                            // instructions down to a `br` into its own
                            // branch blocks, and `val_r` is then produced
                            // by a phi in the merge block those branches
                            // reach -- appending a `ret val_r` here emits
                            // an instruction AFTER the terminator that
                            // references a value defined in a LATER
                            // block. LLVM silently drops unreachable
                            // trailing instructions rather than
                            // rejecting them, so `llc` accepted the
                            // module and the bug surfaced only at
                            // runtime, as a corrupt value crossing a
                            // do-block `Monad_IO_bind` boundary
                            // (confirmed live: `elaborate_loaded_modules`
                            // segfaulted in `flatten_module_decls` on the
                            // `loaded` it received). 66 such blocks in
                            // one self-compiled binary. Same guard
                            // `build_match_case_block` already applies to
                            // a match arm's own instructions.
                            // A lifted lambda's own `ret` is the ONE value
                            // position the boxing helpers below never saw:
                            // the top-level def path materializes its
                            // `ret` (`materialize_branch_val` for a plain
                            // body, `materialize_terminal_ret` when the
                            // body's value lives in its own merge block),
                            // but this function appended `ret val_r`
                            // verbatim -- so a lambda whose BODY is a
                            // native comparison (`List.find_by (fn x => x
                            // == 9)`, `std/src/list.mo`) returned a raw
                            // `icmp`-shaped `i1` from an `i64` function.
                            // MEASURED: `llc: '%t164' defined with type
                            // 'i1' but expected 'i64'` at `lambda_69`'s own
                            // `ret i64 %t164`. Same class as the def-path
                            // holes those helpers' doc comments record; the
                            // fix is to give a lifted lambda exactly what
                            // the def path already gets.
                            let already_terminated := ends_with_terminator body_instrs in
                            let bmr := materialize_branch_val ctx2 body body_instrs val_r in
                            let tb := materialize_terminal_ret already_terminated bmr.ctx body val_r blocks_r in
                            let entry_instrs :=
                                if already_terminated
                                then body_instrs
                                else List.append bmr.instrs (List.cons (LLVMInstruction.ret bmr.val) List.empty) in
                            let entry_block := LLVMBasicBlock.mk "entry" entry_instrs in
                            let self_pair := ParamPair.mk "p0" LLVMType.i64_ in
                            let lam_pair := ParamPair.mk "p1" LLVMType.i64_ in
                            let lam_params := List.cons self_pair (List.cons lam_pair List.empty) in
                            let lam_func := LLVMFunction.mk lam_name lam_params LLVMType.i64_ (append_blocks (List.cons entry_block List.empty) tb.blocks) Option.none in
                            match fresh_temp tb.ctx {
                                CtxStrPair.mk ctx_box temp =>
                                    // `2` here is `lam_func`'s own real
                                    // LLVM param count (self + 1 real
                                    // param) -- controls the bitcast's
                                    // function-TYPE text
                                    // (`global_fn_ptr_text`'s own
                                    // `arity` param feeds
                                    // `repeat_type`). NOT the same
                                    // number as `alloc_closure`'s own
                                    // `1` just below (the LOGICAL/
                                    // apply-arity `apply_closureN`'s
                                    // own dispatch is keyed on) -- the
                                    // two genuinely diverge now that
                                    // every lifted function gains a
                                    // leading `self` param.
                                    let entry_text := global_fn_ptr_text lam_name 2 in
                                    let box_val := LLVMValue.alloc_closure entry_text 1 capture_vals in
                                    let box_instr := LLVMInstruction.assign temp box_val in
                                    match build_set_env_instrs (LLVMValue.var_ temp) capture_vals 0 ctx_box {
                                        { ctx := ctx_set, instrs := set_env_instrs } =>
                                            let all_instrs := List.cons box_instr set_env_instrs in
                                            CompileResult.ok ctx_set all_instrs (LLVMValue.var_ temp) List.empty (List.cons lam_func funcs_r) globals_r,
                                    },
                            },
                    },
            },
    }

#[partial]
def compile_db_if_ir (c : CodegenCtx) (cond : Term) (then_ : Term) (else_ : Term) : CompileResult :=
    match compile_db_term_ir c cond {
        CompileResult.ok ctx_cond cond_instrs cond_val blocks_cond funcs_cond globals_cond =>
            match ensure_i1_cond ctx_cond cond_instrs blocks_cond cond_val cond {
                { ctx := ctx_bool, instrs := instrs_bool, blocks := blocks_bool, val := bool_val } =>
                    match build_if_labels ctx_bool {
                        { ctx_after := ctx_branches, then_label := then_label, else_label := else_label, merge_label := merge_label } =>
                            let branch_instr := LLVMInstruction.branch bool_val then_label else_label in
                            // `if (if p then true else false) then ...`
                            // -- a branching COND itself -- means
                            // `instrs_bool` might already end in a
                            // terminator; splice via `compose_seq`
                            // instead of blindly appending (see its own
                            // doc comment above `ends_with_terminator`).
                            match compose_seq ({ instrs := instrs_bool, blocks := blocks_bool, val := bool_val }) ({ instrs := (List.cons branch_instr List.empty), blocks := List.empty, val := bool_val }) {
                                { instrs := entry_instrs, blocks := blocks_bool_spliced, val := _ } =>
                                    build_db_if_blocks ctx_branches then_label else_label merge_label then_ else_ entry_instrs blocks_bool_spliced funcs_cond globals_cond,
                            },
                    },
            },
    }

pub struct BoolCondResult {
    ctx : CodegenCtx,
    instrs : List LLVMInstruction,
    blocks : List LLVMBasicBlock,
    val : LLVMValue,
}

/// LLVM's `br i1 <cond>` requires a genuine i1 value. Native comparison
/// applications (I64_eq/I64_lt/I64_gt/I64_ne) already compile to a real
/// i1 (an `icmp` instruction's own SSA result), safe to use as-is. Any
/// OTHER Bool-valued condition -- a call to a def like `List.is_empty`,
/// a bare `true`/`false` reference, anything routed through the general
/// `compile_db_term_ir` path -- compiles to a heap-allocated, tagged
/// Bool value (this codegen's uniform i64-everywhere convention for
/// calls -- see constructor_tag), and using that i64 pointer value
/// directly as an i1 is a genuine LLVM type mismatch ('%tN defined with
/// type i64 but expected i1') -- hit the first time any program's `if`
/// condition was anything other than a direct native comparison, e.g.
/// `List.last`'s `if List.is_empty tail then ... else ...`
/// (init/prelude.mo). Needs unboxing instead: read its runtime tag and
/// compare against Bool.true's tag to get a genuine i1.
/// `blocks`/`cond_val` -- threaded through (`blocks` used to be dropped
/// entirely by this function's own caller, `compile_db_if_ir`, before
/// this fix) so a branching `cond_term` splices correctly via
/// `compose_seq` instead of blindly appending the tag-check
/// instructions after an already-terminated `instrs`.
#[partial]
def ensure_i1_cond (c : CodegenCtx) (instrs : List LLVMInstruction) (blocks : List LLVMBasicBlock) (cond_val : LLVMValue) (cond_term : Term) : BoolCondResult :=
    if term_is_native_bool_op cond_term
    then { ctx := c, instrs := instrs, blocks := blocks, val := cond_val }
    else
        match fresh_temp c {
            CtxStrPair.mk ctx1 tag_temp =>
                let tag_call := LLVMValue.call "monad_get_tag" LLVMType.i64_ (List.cons cond_val List.empty) false in
                let tag_instr := LLVMInstruction.assign tag_temp tag_call in
                match fresh_temp ctx1 {
                    CtxStrPair.mk ctx2 bool_temp =>
                        let bool_true_tag := constructor_tag c "true" in
                        let cmp_instr := LLVMInstruction.assign bool_temp (LLVMValue.icmp_eq (LLVMValue.var_ tag_temp) (LLVMValue.int_ bool_true_tag)) in
                        let extra := List.cons tag_instr (List.cons cmp_instr List.empty) in
                        match compose_seq ({ instrs := instrs, blocks := blocks, val := cond_val }) ({ instrs := extra, blocks := List.empty, val := (LLVMValue.var_ bool_temp) }) {
                            { instrs := new_instrs, blocks := new_blocks, val := new_val } =>
                                { ctx := ctx2, instrs := new_instrs, blocks := new_blocks, val := new_val }
                        },
                },
        }

/// Dispatches through `lookup_native_any` (above), NOT a private,
/// narrower name-matching copy -- `is_native_bool_op_name`'s own prior
/// body compared `extract_base_name (symbol_identifier id)` (bare-only,
/// e.g. `"lt"` for `I64.lt`) against underscore-mangled strings
/// (`"I64_lt"`), which can never match: the exact same dotted-vs-
/// mangled-name mismatch class of bug `lookup_native_any`'s own doc
/// comment documents fixing for `try_compile_inline_native_db` (never
/// applied here). Confirmed as a real, previously-undiagnosed bug via a
/// direct repro (`if I64.lt a b then ... else ...`, non-constant so
/// constant-folding doesn't hide it): `term_is_native_bool_op` always
/// returned `false` for a DOTTED comparison (the only form real parsed
/// source ever produces), so `ensure_i1_cond` always took its "needs
/// unboxing" path even for a condition that already compiled to a
/// genuine `icmp`-produced `i1` -- `llc: '%tN' defined with type 'i1'
/// but expected 'i64'` the moment `monad_get_tag` tried to treat that
/// `i1` as a boxed pointer. This is exactly the shape the self-hosted
/// PARSER's own `furthest_error` (`lang/parser/combinators.mo`) uses
/// (`if I64.lt (String.length ...) (String.length ...) then ...`),
/// which blocked `bootstrap compile cli/src/main.mo monad`'s own
/// self-compile (`cli/src/main.mo` depends on the parser).
/// `term_peel` at the entry, not a shape match on `t` directly: since
/// stage 6 locates EVERY module's decls under debug, a dep module's
/// def body is routinely `Term.ctx _ (I64.beq a b)` -- e.g.
/// `number::BEq_I64_beq`, whose unboxed tail this probe exists to
/// catch. Matching the wrapper silently answered `false` and shipped a
/// raw `i1` `ret` (`llc: '%t11' defined with type 'i1' but expected
/// 'i64'`), which is exactly the silent-stop-matching failure mode
/// `term_peel`'s own doc comment warns about.
#[partial]
def term_is_native_bool_op (t : Term) : Bool := match term_peel t {
    Term.app fun_ _arg =>
        match fun_ {
            Term.app fun2 _arg2 =>
                match fun2 {
                    Term.var _idx dbg =>
                        match dbg {
                            DebugName.named id => is_native_bool_op_name (symbol_identifier id),
                            DebugName.unnamed => false,
                        },
                    _ => false,
                },
            _ => false,
        },
    _ => false,
}

/// `name` is a raw (possibly dotted, e.g. `"I64.lt"`) identifier
/// string -- routes through `lookup_native_any` (above), which already
/// tries both the underscore-mangled and bare-extracted forms, rather
/// than re-deriving that normalization here. Only `op_eq`/`op_lt`/
/// `op_gt`/`op_ne` produce a genuine `icmp`-shaped `i1` (`op_add`/
/// `op_sub`/`op_mul`/`op_sdiv` are I64-valued, not Bool-valued, and
/// never appear as an `if`'s own condition; the IO/string ops
/// `lookup_native_any` also resolves are irrelevant here too) -- see
/// `term_is_native_bool_op`'s own doc comment for the bug this fixes.
#[partial]
def is_native_bool_op_name (name : String) : Bool := match lookup_native_any name {
    Option.some op =>
        match op {
            NativeOp.op_eq => true,
            NativeOp.op_lt => true,
            NativeOp.op_gt => true,
            NativeOp.op_ne => true,
            _ => false,
        },
    Option.none => false,
}

#[partial]
def build_db_if_blocks (ctx : CodegenCtx) (then_label : String) (else_label : String) (merge_label : String) (then_ : Term) (else_ : Term) (entry_instrs : List LLVMInstruction) (entry_blocks : List LLVMBasicBlock) (entry_funcs : List LLVMFunction) (entry_globals : List LLVMGlobal) : CompileResult :=
    // Branch bodies are compiled one level deeper: an owned value bound
    // inside one is not guaranteed to dominate the function's exits, so
    // its `let` must not become a drop candidate.
    let outer_depth : I64 := ctx.branch_depth in
    match compile_db_term_ir (ctx_enter_branch ctx) then_ {
        CompileResult.ok ctx_then then_instrs_raw then_val_raw blocks_then funcs_then globals_then =>
            // A branch whose OWN instructions already end in a real
            // terminator (a nested if/match that itself returns
            // directly) never actually reaches `merge_label` at all --
            // `build_branch_block` correctly leaves its own terminator
            // alone rather than appending a `jump merge_label`, but
            // `build_merge_result` used to unconditionally build a
            // 2-entry phi keyed on `then_label`/`else_label` regardless,
            // producing a real, non-predecessor phi edge -- confirmed
            // via a direct repro (`lang/parser/position.mo`'s
            // `line_col_scan_direct`, chained/nested ifs): `llc`'s
            // verifier rejects it ("PHINode should have one entry for
            // each predecessor of its parent basic block!" /
            // "Instruction does not dominate all uses!"). Mirrors
            // `build_match_case_block`'s own already-established handling
            // of the identical shape for match arms.
            let then_reaches := not (ends_with_terminator then_instrs_raw) in
            let then_bmr := materialize_branch_val ctx_then then_ then_instrs_raw then_val_raw in
            // Same terminal-`ret` boxing `build_match_case_block` does for
            // a match arm -- see `materialize_terminal_ret`'s own doc
            // comment. A branch that doesn't "reach" the merge (its own
            // instrs already ended in a terminator) still contributes a
            // `phi` operand, and `build_merge_result`'s own
            // `resolve_branch_merge_info` retargets that value's `ret`,
            // so the box must happen FIRST for both to agree.
            let then_tm := materialize_terminal_ret (not then_reaches) then_bmr.ctx then_ then_bmr.val blocks_then in
            let then_block := build_branch_block then_label merge_label then_bmr.instrs in
            // The else arm starts from the branch-ENTRY bindings with the
            // then arm's fresh-name counters, not from then_tm.ctx: ctx_lookup_local
            // is name-keyed, so the then arm's own bindings would otherwise
            // leak into the else arm -- a shared name (a shadowing bind, the
            // shape the kernel walks need) would resolve to the then arm's
            // slot and emit IR whose uses its def does not dominate
            // (`llc: Instruction does not dominate all uses!`). This is the
            // same leak `build_match_case_block` already closes for match
            // arms with ctx_restore_locals -- confirmed live via a direct
            // repro (a self-recursive loop whose then-arm rebinds a
            // parameter name). Counters still carry forward so the two
            // arms' fresh SSA names never collide.
            match compile_db_term_ir (ctx_enter_branch (ctx_restore_locals ctx then_tm.ctx)) else_ {
                CompileResult.ok ctx_else else_instrs_raw else_val_raw blocks_else funcs_else globals_else =>
                    let else_reaches := not (ends_with_terminator else_instrs_raw) in
                    let else_bmr := materialize_branch_val ctx_else else_ else_instrs_raw else_val_raw in
                    let else_tm := materialize_terminal_ret (not else_reaches) else_bmr.ctx else_ else_bmr.val blocks_else in
                    let else_block := build_branch_block else_label merge_label else_bmr.instrs in
                    build_merge_result {
                        ctx_else := ctx_leave_branch (ctx_restore_locals ctx else_tm.ctx) outer_depth,
                        merge_label := merge_label,
                        then_reaches := then_reaches,
                        then_val := then_tm.val,
                        then_label := then_label,
                        else_reaches := else_reaches,
                        else_val := else_tm.val,
                        else_label := else_label,
                        entry_instrs := entry_instrs,
                        entry_blocks := entry_blocks,
                        entry_funcs := entry_funcs,
                        entry_globals := entry_globals,
                        blocks_then := then_tm.blocks,
                        blocks_else := else_tm.blocks,
                        funcs_then := funcs_then,
                        funcs_else := funcs_else,
                        globals_then := globals_then,
                        globals_else := globals_else,
                        then_block := then_block,
                        else_block := else_block,
                    },
            },
    }

/// Builds `merge_label`'s own `PhiPair` list from whichever of
/// `then`/`else` actually reach it -- see `build_db_if_blocks`'s own
/// doc comment for why a branch might not.
#[partial]
def build_merge_phi_pairs (then_reaches : Bool) (then_val : LLVMValue) (then_label : String) (else_reaches : Bool) (else_val : LLVMValue) (else_label : String) : List PhiPair :=
    let then_pairs := if then_reaches then List.cons (PhiPair.mk then_val then_label) List.empty else List.empty in
    if else_reaches then List.cons (PhiPair.mk else_val else_label) then_pairs else then_pairs

/// `reaches`/`val`/`label`/`blocks` for ONE side (then or else) after
/// accounting for `retarget_terminal_ret` -- see `build_merge_result`'s
/// own doc comment for why a branch not directly reaching
/// `merge_label` doesn't mean it never reaches it at all.
pub struct BranchMergeInfo {
    reaches : Bool,
    label : String,
    blocks : List LLVMBasicBlock,
}

#[partial]
def resolve_branch_merge_info (reaches : Bool) (val : LLVMValue) (label : String) (blocks : List LLVMBasicBlock) (merge_label : String) : BranchMergeInfo :=
    if reaches
    then { reaches := true, label := label, blocks := blocks }
    else
        match retarget_terminal_ret blocks val merge_label {
            Option.some result => { reaches := true, label := result.label, blocks := result.blocks },
            // Shouldn't happen -- see `build_match_case_block`'s own
            // identical fallback.
            Option.none => { reaches := false, label := label, blocks := blocks },
        }

/// `then_reaches`/`else_reaches` being `false` means that side's own
/// compiled instructions already end in a real terminator (a nested
/// if/match, or a general call whose own args needed one) -- NOT that
/// it never reaches `merge_label` at all: its own deepest nested block
/// currently `ret`s its own value directly (correct only when THIS
/// if-expression is the enclosing function's own final answer, exactly
/// `compose_seq`'s own documented convention one level up) and must be
/// RETARGETED to `br label merge_label` instead, via `retarget_terminal_
/// ret` (`resolve_branch_merge_info`). An earlier version of this
/// function instead contributed NO phi entry at all for such a branch,
/// on the theory that it "never actually reaches `merge_label`" --
/// confirmed wrong live via the full `cli/src/main.mo` self-compile:
/// malformed PHI nodes at `llc`'s own IR-verification stage. Mirrors
/// `build_match_case_block`'s own identical fix for match arms.
#[partial]
def build_merge_result (ctx_else : CodegenCtx) (merge_label : String) (then_reaches : Bool) (then_val : LLVMValue) (then_label : String) (else_reaches : Bool) (else_val : LLVMValue) (else_label : String) (entry_instrs : List LLVMInstruction) (entry_blocks : List LLVMBasicBlock) (entry_funcs : List LLVMFunction) (entry_globals : List LLVMGlobal) (blocks_then : List LLVMBasicBlock) (blocks_else : List LLVMBasicBlock) (funcs_then : List LLVMFunction) (funcs_else : List LLVMFunction) (globals_then : List LLVMGlobal) (globals_else : List LLVMGlobal) (then_block : LLVMBasicBlock) (else_block : LLVMBasicBlock) : CompileResult :=
    match fresh_temp ctx_else {
        CtxStrPair.mk ctx_phi phi_temp =>
            let then_info := resolve_branch_merge_info then_reaches then_val then_label blocks_then merge_label in
            let else_info := resolve_branch_merge_info else_reaches else_val else_label blocks_else merge_label in
            let pairs := build_merge_phi_pairs then_info.reaches then_val then_info.label else_info.reaches else_val else_info.label in
            let merge_instrs := match pairs {
                // Neither branch reaches `merge_label` -- both diverge
                // via their own nested control flow, so this block is
                // genuinely dead code and no real value ever flows into
                // it. `ret` a harmless placeholder instead of emitting
                // an operand-less `phi` (invalid IR) -- mirrors
                // `phi_pairs_type`'s own "empty pairs" fallback.
                List.empty => List.cons (LLVMInstruction.ret (LLVMValue.int_ 0)) List.empty,
                List.cons _ _ =>
                    let phi_instr := LLVMInstruction.assign phi_temp (LLVMValue.phi pairs) in
                    let ret_instr := LLVMInstruction.ret (LLVMValue.var_ phi_temp) in
                    List.cons phi_instr (List.cons ret_instr List.empty),
            } in
            let merge_block := LLVMBasicBlock.mk merge_label merge_instrs in
            // Order is dominance order, and it is load-bearing -- see
            // `compile_case_arms_ir`'s own `merge_block` note for the measured
            // `llc: instruction forward referenced with type 'i64'` this
            // class produces. Entry's blocks first (the `br then/else` the
            // splice put in the cond's own terminal block lives there,
            // and `then_block`/`else_block` may read values it defines),
            // then the two branch blocks, then whatever nested blocks each
            // branch brought with it, and `merge_block` LAST: its own `phi`
            // operands are the branch values, and a branch value lives
            // either in its own branch block or -- when that branch's own
            // instructions already ended in a terminator
            // (`resolve_branch_merge_info`'s `retarget_terminal_ret` case)
            // -- inside one of its nested blocks.
            let all_blocks := append_blocks entry_blocks (List.cons then_block (List.cons else_block (append_blocks (append_blocks then_info.blocks else_info.blocks) (List.cons merge_block List.empty)))) in
            let all_funcs := List.append (List.append entry_funcs funcs_then) funcs_else in
            let all_globals := List.append (List.append entry_globals globals_then) globals_else in
            let result_val := match pairs {
                List.empty => LLVMValue.int_ 0,
                List.cons _ _ => LLVMValue.var_ phi_temp,
            } in
            CompileResult.ok ctx_phi entry_instrs result_val all_blocks all_funcs all_globals,
    }

/// The `Sort` level a builtin sort KEYWORD name stands for, or
/// `Option.none` for every other name. `Type` -> 1, `Prop`/`Pred` -> 0
/// (`Pred` is an alias for `Prop`) -- the same mapping the Rust host's
/// `core_unify.rs` `known_sort_keyword_level` applies, and the same one
/// `sort_parser`'s literal `Sort N` syntax writes.
///
/// The name is normalized twice before matching, because a reference
/// reaches codegen in whichever shape the parser/qualifier left it: after
/// its `module::` qualifier (`unqualify_def_name`, matching how the Rust
/// host looks the atom up by its module PATH's last segment) and after a
/// trailing `.` (`extract_base_name`, for the dotted spellings). A
/// deliberately narrow, four-name whitelist -- not a general "is this
/// name a sort" unfolding -- so no ordinary def can be captured by it.
/// See the value-position call site below for the bug this closes.
#[partial]
def builtin_sort_level (name : String) : Option I64 :=
    let base := extract_base_name (unqualify_def_name name) in
    if String.beq base "Type" then Option.some 1
    else if String.beq base "Prop" then Option.some 0
    else if String.beq base "Pred" then Option.some 0
    else if String.beq base "Sort" then Option.some 0
    else Option.none

/// The inert immediate a bare NAME stands for in runtime VALUE position:
/// a sort keyword's own level (`builtin_sort_level`), otherwise a declared
/// type's level (`ctx_lookup_type_level`). One helper keeps the two arms at
/// the SAME nesting depth the arm already had.
#[partial]
def value_position_level (c : CodegenCtx) (name : String) (llvm_name : String) : Option I64 :=
    match builtin_sort_level name {
        Option.some level => Option.some level,
        Option.none => ctx_lookup_type_level c llvm_name,
    }

/// The level a `Sort <n>` written as an APPLICATION stands for, or
/// `Option.none` for every other application. `Sort 1`/`Sort 0` reach
/// this codegen as an ordinary `App(Var "Sort", Lit n)` -- the Rust
/// host has a dedicated `sort_parser` producing `Sort { level }`, this
/// parser has no sort rule at all -- and the checker accepts them
/// through the fake `Sort` ScopeDef's own hole-bodied signature, so
/// without this arm they compile to `call i64 @"Sort"(i64 1)`, a symbol
/// nothing defines (measured: `init/src/tests.mo`'s `test_sort_formation`
/// reached llc as exactly that, one step behind the bare `@Pred` the
/// `builtin_sort_level` arm below closes).
///
/// The bare, UNAPPLIED `Sort` is a different shape and deliberately not
/// handled here: it arrives as a `Term.var` and `builtin_sort_level`
/// answers it there. Both spellings land on the same representation --
/// the level, as a plain i64 immediate -- matching that same arm and the
/// Rust host's inert `IrLit::Sort(level)`.
///
/// Split into one helper per pattern level because this parser has no
/// nested constructor patterns (`Term.lit (Literal.num n _)` fails to
/// parse outright, measured), so each level of the shape is peeled by
/// its own def -- and `term_peel`ed first, because `R3`
/// (`lang/parser/lower_parse.mo`) puts a position wrapper on every call
/// argument (and on the called term), so the raw `Term.app` here holds
/// `Term.ctx` nodes on both sides.
#[partial]
def sort_app_level (fun : Term) (arg : Term) : Option I64 :=
    match term_peel fun {
        Term.var _ dbg => sort_app_level_named dbg (term_peel arg),
        _ => Option.none,
    }

#[partial]
def sort_app_level_named (dbg : DebugName) (arg : Term) : Option I64 :=
    match dbg {
        DebugName.named id =>
            if String.beq (extract_base_name (unqualify_def_name (symbol_identifier id))) "Sort"
            then literal_int_level arg
            else Option.none,
        DebugName.unnamed => Option.none,
    }

/// `arg`'s own integer value when it is a numeric literal, else
/// `Option.none` -- the `Sort <n>` payload, and the only shape this arm
/// accepts (an applied `Sort` of anything else stays on the ordinary
/// application path, where it fails exactly as loudly as it did before).
#[partial]
def literal_int_level (arg : Term) : Option I64 :=
    match arg {
        Term.lit lit => literal_int_of lit,
        _ => Option.none,
    }

#[partial]
def literal_int_of (lit : Literal) : Option I64 :=
    match lit {
        Literal.num n suffix => Option.some n,
        _ => Option.none,
    }

// `Term.quote_`/`Term.var_macro` are rejected by `type_check` before
// elaboration (its own doc comment, `lang/typecheck/infer.mo`), and codegen
// only ever runs on a term that passed `type_check`, so their arms are
// fail-fast backstops.
#[partial]
def compile_db_term_ir (c : CodegenCtx) (term_ : Term) : CompileResult := match term_ {
    Term.lit val => compile_lit_ir c val,
    Term.var idx dbg =>
        match dbg {
            DebugName.named id =>
                match ctx_lookup_local c id {
                    Option.some val => CompileResult.ok c List.empty val List.empty List.empty List.empty,
                    Option.none =>
                        // Check if this is a constructor reference --
                        // guarded by `ctx_lookup_arity` too, not just
                        // `is_constructor_var`'s own bare-name-only
                        // lookup, for the same reason `try_compile_
                        // constructor_app_db`'s own identical guard
                        // exists (see its doc comment): a real top-level
                        // function can share its bare name with an
                        // unrelated constructor (e.g. `lang/parser/
                        // combinators.mo`'s `def tag` vs `ParseError`'s
                        // `tag` constructor), and a genuine constructor
                        // is never ALSO a real def, so this cannot
                        // false-negative on any real constructor.
                        let name := symbol_identifier id in
                        let llvm_name := ref_symbol_name id in
                        let also_a_real_fn := match ctx_lookup_arity c llvm_name {
                            Option.some _ => true,
                            Option.none => false,
                        } in
                        match value_position_level c name llvm_name {
                            // `Pred`/`Prop`/`Type` (and the bare `Sort`
                            // keyword) are registered as fake ScopeDefs
                            // whose own body is `Term.hole` (`lang/scope.mo`)
                            // -- enough for the CHECKER to accept them, and
                            // enough for this arm to reach the arity lookup
                            // below and emit `call i64 @"Pred"()`, a symbol
                            // nothing defines. MEASURED: `init/src/tests.mo`'s
                            // `let _x : Sort 1 := get_sort Pred in true`
                            // compiles and then fails to LINK on the
                            // undefined `@Pred` (the Rust host has these as
                            // ordinary `ctx` entries whose value IS the sort
                            // -- see `core_unify.rs`'s
                            // `known_sort_keyword_level`, `Type` -> 1 and
                            // `Prop`/`Pred` -> 0).
                            //
                            // A sort used as a VALUE needs a runtime
                            // representation, and in this codegen's uniform
                            // i64-everywhere convention the sort's own LEVEL
                            // is the faithful one: every consumer in the
                            // corpus is an identity through it
                            // (`get_sort`/`get_identity`, `init/src/
                            // tests.mo`), and the level is what the Rust
                            // host's own unifier compares these atoms
                            // against. Emitted as a plain immediate -- no
                            // call, no allocation, nothing to define.
                            //
                            // A declared TYPE's NAME answers the same way
                            // (`idT I64 5`, `sigma_snd I64 (fn (a : I64) =>
                            // I64) p`): the runtime slot stays, but the value
                            // is inert, and `I64` no longer reaches the
                            // fallback below, which emitted `call i64 @"I64"`
                            // for a symbol nothing defines.
                            Option.some level =>
                                CompileResult.ok c List.empty (LLVMValue.int_ level) List.empty List.empty List.empty,
                            Option.none =>
                            if is_constructor_var c name && Bool.not also_a_real_fn then
                            let tag_val := constructor_tag c name in
                            let ctor_arity := constructor_arity c name in
                            if I64.beq ctor_arity 0 then
                                // Compile as alloc_constructor with 0
                                // fields. Must use THIS constructor's own
                                // tag (e.g. `none` = 3), not a hardcoded 0
                                // (`Unit.unit`'s tag) -- a hardcoded tag
                                // made every bare 0-arg constructor
                                // reference indistinguishable from
                                // Unit.unit during match dispatch.
                                match fresh_temp c {
                                    CtxStrPair.mk ctx_t temp =>
                                        let alloc_val := LLVMValue.call "alloc_constructor" LLVMType.i64_ (List.cons (LLVMValue.int_ tag_val) (List.cons (LLVMValue.int_ 0) List.empty)) false in
                                        let assign_instr := LLVMInstruction.assign temp alloc_val in
                                        CompileResult.ok ctx_t (List.cons assign_instr List.empty) (LLVMValue.var_ temp) List.empty List.empty List.empty,
                                }
                            else
                                // A bare, unapplied reference to an
                                // arity>0 constructor (e.g. `List.map
                                // Identifier.id ids`, `List.map Option.
                                // some xs`) -- the constructor ITSELF is
                                // a first-class value here, not a
                                // saturated application (that shape goes
                                // through `try_compile_constructor_app_
                                // db` instead, never reaching this bare-
                                // Term.var case at all). The `ctor_arity
                                // == 0` branch above would allocate a
                                // 0-field object regardless of the real
                                // field count -- correct only for a
                                // genuinely nullary constructor. Boxes a
                                // genuine closure instead, mirroring the
                                // ordinary "arity>0 def referenced as a
                                // value" case just below
                                // (`build_closure_shim_func`), generalized
                                // for a constructor: `build_constructor_
                                // closure_shim_func`'s shim allocates a
                                // real tagged Constructor and sets each
                                // field from its own forwarded args,
                                // rather than forwarding to another
                                // function. Confirmed as a real gap via a
                                // live self-compiled binary's own SIGSEGV
                                // (jumping to a garbage function pointer
                                // inside `List.map`'s `apply_closure1`,
                                // traced to `ids_to_module_path`'s own
                                // `List.map Identifier.id ids`).
                                match fresh_temp c {
                                    CtxStrPair.mk ctx_t temp =>
                                        let shim_name := String.concat llvm_name "_ctor_closure_shim" in
                                        let shim_alloc_fn := ctor_alloc_fn c id Option.none ctor_arity in
                                        let shim_func := build_constructor_closure_shim_func shim_name tag_val ctor_arity shim_alloc_fn in
                                        let entry_text := global_fn_ptr_text shim_name (ctor_arity + 1) in
                                        let box_val := LLVMValue.alloc_closure entry_text ctor_arity List.empty in
                                        let assign_instr := LLVMInstruction.assign temp box_val in
                                        CompileResult.ok ctx_t (List.cons assign_instr List.empty) (LLVMValue.var_ temp) List.empty (List.cons shim_func List.empty) List.empty,
                                }
                            else
                            // A bare reference to a global (non-local,
                            // non-constructor) name, in VALUE position --
                            // i.e. reached here rather than being
                            // special-cased by `compile_general_db_call`'s
                            // own bypass for the CALLEE position (see that
                            // function's own doc comment). A 0-arity
                            // top-level `def` compiles to a real LLVM
                            // function taking no arguments -- referencing
                            // it as a VALUE means "the result of calling
                            // it", so this must emit an actual 0-arg call,
                            // not a bare `%llvm_name` SSA reference (no
                            // such register is ever assigned otherwise --
                            // confirmed as a real bug via a minimal
                            // standalone repro, `def five : I64 := 5` /
                            // `def main : I64 := five`, which previously
                            // failed `llc` outright with "use of undefined
                            // value '%five'").
                            //
                            // An arity>0 def referenced this way means
                            // something different: "the function itself,
                            // as a first-class value" (stored, passed,
                            // boxed into a struct field -- e.g. a Phase 2
                            // dictionary's own method fields, see
                            // plans/bootstrapping/self-hosted-compiler.md).
                            // Eager-0-arg-calling it here would be
                            // invalid LLVM (an arg-count mismatch against
                            // its real declared signature) -- box it via
                            // `alloc_closure` instead (Phase 0 of that
                            // same plan), producing a genuine callable
                            // value `compile_general_db_call`'s callee
                            // dispatch (below) can later call through
                            // indirectly via `apply_closureN`.
                            match ctx_lookup_arity c llvm_name {
                                Option.some arity =>
                                    if I64.beq arity 0 then
                                        match fresh_temp c {
                                            CtxStrPair.mk ctx_t temp =>
                                                let call_val := LLVMValue.call (resolve_call_name c llvm_name) LLVMType.i64_ List.empty false in
                                                let assign_instr := LLVMInstruction.assign temp call_val in
                                                CompileResult.ok ctx_t (List.cons assign_instr List.empty) (LLVMValue.var_ temp) List.empty List.empty List.empty,
                                        }
                                    else
                                        // `apply_closureN` (runtime.c)
                                        // now uniformly passes ITS OWN
                                        // closure pointer as `entry`'s
                                        // leading arg to every closure
                                        // it invokes (needed for a REAL
                                        // lifted lambda,
                                        // `compile_db_lam_ir`, to read
                                        // its own captures) -- but
                                        // `llvm_name`'s own compiled
                                        // signature (`(p0..p{arity-1})
                                        // -> i64`, no leading self
                                        // param) is ALSO the exact
                                        // signature every ordinary
                                        // DIRECT call to it elsewhere in
                                        // the program uses, so it can't
                                        // itself grow a leading self
                                        // param without breaking those.
                                        // Box a tiny forwarding SHIM
                                        // instead of `llvm_name`'s own
                                        // entry point -- conforms to the
                                        // uniform (self, p1..p_arity)
                                        // convention `apply_closureN`
                                        // expects, ignores self,
                                        // forwards through unchanged
                                        // (`build_closure_shim_func`,
                                        // below). `llvm_name` itself is
                                        // completely untouched. `env`
                                        // stays empty -- this case
                                        // genuinely has zero captures,
                                        // it's a reference to a global.
                                        match fresh_temp c {
                                            CtxStrPair.mk ctx_t temp =>
                                                let shim_name := String.concat llvm_name "_closure_shim" in
                                                let shim_func := build_closure_shim_func shim_name (resolve_call_name c llvm_name) arity in
                                                let entry_text := global_fn_ptr_text shim_name (arity + 1) in
                                                let box_val := LLVMValue.alloc_closure entry_text arity List.empty in
                                                let assign_instr := LLVMInstruction.assign temp box_val in
                                                CompileResult.ok ctx_t (List.cons assign_instr List.empty) (LLVMValue.var_ temp) List.empty (List.cons shim_func List.empty) List.empty,
                                        },
                                // No arity known for this name (module
                                // compiled via `empty_ctx empty_arities`,
                                // or a genuinely unreachable/unresolved
                                // reference) -- fall back to the original,
                                // pre-Phase-0 eager-0-arg-call behavior.
                                // Correct for 0-arity defs; no worse than
                                // before Phase 0 for anything else.
                                Option.none =>
                                    match fresh_temp c {
                                        CtxStrPair.mk ctx_t temp =>
                                            let call_val := LLVMValue.call (resolve_call_name c llvm_name) LLVMType.i64_ List.empty false in
                                            let assign_instr := LLVMInstruction.assign temp call_val in
                                            CompileResult.ok ctx_t (List.cons assign_instr List.empty) (LLVMValue.var_ temp) List.empty List.empty List.empty,
                                    },
                            },
                        },
                },
            DebugName.unnamed =>
                CompileResult.ok c List.empty LLVMValue.void_val List.empty List.empty List.empty,
        },
    Term.lam dbg typ body => compile_db_lam_ir c dbg typ body,
    Term.app fun arg =>
        match sort_app_level fun arg {
            Option.some level =>
                CompileResult.ok c List.empty (LLVMValue.int_ level) List.empty List.empty List.empty,
            Option.none => compile_db_app_ir c fun arg,
        },
    Term.ntv native => compile_ntv_ir c native,
    Term.con constr => compile_con_ir c constr,
    // One arm: a quantifier erases exactly as an arrow does. R2b folded
    // `Term.forall` in, and the arm it used to need was this one verbatim.
    Term.pi _b _arg _ret => CompileResult.ok c List.empty LLVMValue.void_val List.empty List.empty List.empty,
    // A sort emits nothing: a type has no runtime representation.
    Term.sort _level => CompileResult.ok c List.empty LLVMValue.void_val List.empty List.empty List.empty,
    Term.hole => CompileResult.ok c List.empty LLVMValue.void_val List.empty List.empty List.empty,
    Term.ctx loc inner => compile_located_term_ir c loc inner,
    Term.cubical cub_ => compile_cubical_ir c cub_,
    Term.elim e => compile_elim_ir c e,
    // A projection is `monad_get_field(target, idx)` -- EXACTLY the call the
    // field-access path emitted before this node existed (`a.f` used to
    // compile straight to it). Nothing new at run time: the node exists so
    // the TYPE rule has a subject, and `View A -> View F` is a type-level
    // coercion with no representation change, so a view projection and a
    // value projection compile identically.
    Term.proj _ctor idx inner => compile_proj_ir c inner idx,
    Term.quote_ _quoted => codegen_backstop c "monad_backstop_quote_reached_codegen",
    Term.var_macro _idx _dbg => codegen_backstop c "monad_backstop_var_macro_reached_codegen",
}

/// Compile a field projection: `monad_get_field(target, idx)`.
///
/// The same call `bind_match_fields` makes for a matched field, and the same
/// one the pre-`Term.proj` field-access path made for `a.f`. A `View`
/// projection reuses it deliberately: a view IS the payload word (a `Cell`
/// handle, a projected field, or a scalar), so reading field `idx` of a view
/// is reading field `idx` of what it names -- no unwrapping step, which is
/// what lets `View` stay opaque.
#[partial]
def compile_proj_ir (c : CodegenCtx) (inner : Term) (idx : I64) : CompileResult :=
    match compile_db_term_ir c inner {
        CompileResult.ok c0 instrs0 val0 blocks0 funcs0 globals0 =>
            match fresh_temp c0 {
                CtxStrPair.mk c1 temp =>
                    let field_call : LLVMValue :=
                        LLVMValue.call "monad_get_field" LLVMType.i64_
                            (List.cons val0 (List.cons (LLVMValue.int_ idx) List.empty)) false in
                    let field_instr : LLVMInstruction := LLVMInstruction.assign temp field_call in
                    CompileResult.ok c1
                        (List.append instrs0 (List.cons field_instr List.empty))
                        (LLVMValue.var_ temp) blocks0 funcs0 globals0,
            },
    }

/// Fail-fast backstop for `compile_elim_ir`: an `Elim` whose inductive is not/// among the module's decls, or whose minors do not line up with its
/// constructors. The pipeline rejects both before codegen
/// (`validate_elims_well_formed`); this is reachable only from a direct
/// `compile_db_module` caller that skips the gate. Same shape and rationale
/// as `crash_struct_lit_reached_codegen` below.
#[partial]
def crash_elim_reached_codegen (c : CodegenCtx) : CompileResult :=
    codegen_backstop c "monad_backstop_ill_formed_elim_reached_codegen"

/// Stage 1 codegen for the cubical primitives.
///
/// `I` is a type and erases exactly as `Term.sort` does. `i0`/`i1` are the
/// two interval endpoints and compile to the immediates `0`/`1`, which is
/// their whole runtime content.
///
/// Everything else erases to void. That is two different policies: the
/// three De Morgan operations are NOT compiled yet -- `ineg`/`imeet`/
/// `ijoin` need real integer instructions (`1 - i`, min, max) -- and the
/// six later prims are TYPE-LEVEL: `pathp`/`is_one` form types,
/// `transp` transports at the type level, `hcomp` composes at the type
/// level, and the two face generators are consumed by the checker's face
/// lattice (`lang/src/typecheck/faces.mo`).
/// The De Morgan debt is KNOWN rather than a design: it comes due with the
/// first executable cubical proof, tracked in
/// `plans/type-system/univalence.md`. Until then the checker is the only
/// consumer, and the pins (`lang/src/tests`, `proofs/src/checker`) hold
/// everything at term level. Every primitive has an arm because with no
/// exhaustiveness checking a missing one is a silent future crash, not a
/// compile error.
def compile_cubical_ir (c : CodegenCtx) (cub_ : Cubical) : CompileResult :=
    match cub_.prim {
        CubicalPrim.i0 => CompileResult.ok c List.empty (LLVMValue.int_ 0) List.empty List.empty List.empty,
        CubicalPrim.i1 => CompileResult.ok c List.empty (LLVMValue.int_ 1) List.empty List.empty List.empty,
        CubicalPrim.interval => CompileResult.ok c List.empty LLVMValue.void_val List.empty List.empty List.empty,
        CubicalPrim.ineg => CompileResult.ok c List.empty LLVMValue.void_val List.empty List.empty List.empty,
        CubicalPrim.imeet => CompileResult.ok c List.empty LLVMValue.void_val List.empty List.empty List.empty,
        CubicalPrim.ijoin => CompileResult.ok c List.empty LLVMValue.void_val List.empty List.empty List.empty,
        CubicalPrim.pathp => CompileResult.ok c List.empty LLVMValue.void_val List.empty List.empty List.empty,
        CubicalPrim.transp => CompileResult.ok c List.empty LLVMValue.void_val List.empty List.empty List.empty,
        CubicalPrim.face_eq0 => CompileResult.ok c List.empty LLVMValue.void_val List.empty List.empty List.empty,
        CubicalPrim.face_eq1 => CompileResult.ok c List.empty LLVMValue.void_val List.empty List.empty List.empty,
        CubicalPrim.is_one => CompileResult.ok c List.empty LLVMValue.void_val List.empty List.empty List.empty,
        CubicalPrim.hcomp => CompileResult.ok c List.empty LLVMValue.void_val List.empty List.empty List.empty,
        // The `is_one i1` witness is type-level like the rest: the checker
        // consumes it and nothing at runtime does.
        CubicalPrim.it_is_one => CompileResult.ok c List.empty LLVMValue.void_val List.empty List.empty List.empty,
        // Stage 6b-ii's three form a type, introduce into it and project
        // back out: type-level throughout, so all three erase to void.
        CubicalPrim.glue => CompileResult.ok c List.empty LLVMValue.void_val List.empty List.empty List.empty,
        CubicalPrim.glue_intro => CompileResult.ok c List.empty LLVMValue.void_val List.empty List.empty List.empty,
        CubicalPrim.glue_elim => CompileResult.ok c List.empty LLVMValue.void_val List.empty List.empty List.empty,
        // A two-clause partial system is TYPE-LEVEL (`ua` uses it under
        // `Glue`); like the other non-endpoint cubical tags it erases.
        CubicalPrim.system => CompileResult.ok c List.empty LLVMValue.void_val List.empty List.empty List.empty,
    }

// ── View bind fusion (view-types P2) ────────────────────────────────
//
// A read used to cost three allocations: `RawIO.io`, `IO.mk`, and the
// `Pair` C builds in `view_copy_impl`. When a `let`'s initializer IS one
// of the four `Cell` accessors and the continuation is the shape that
// consumes the result without boxing, the binding is lowered DIRECTLY
// here: the payload comes back as one i64 word (`monad_view_payload`)
// and the handle is passed through unchanged -- `view_copy_impl` returns
// the very word it was given, which is what makes a single i64 result
// enough for both halves of the pair.
//
// The source shape is the pure `let x := Cell.copy c in body`: the accessors
// are pure linear mutations (the native mutates only the handle it consumes
// and returns, so there is nothing for `IO` to track), and a `let` is the
// parser's `app (lam x ?) body`. Before 2026-11-25 the accessors returned
// `IO` and the shape was a do-bind; that matcher is gone with the API.
//
// This is shape-selected, never a semantic change. An escaping pair (the
// `finish_with_42`/`write_again` shape in `init/src/view_tests.mo`) or a
// continuation that is not the immediate match falls straight through to the
// boxed path, which is unchanged and remains the reference semantics (the
// Rust host interprets that path).
//
// The accessor head is matched by its RESOLVED symbol
// (`init.view::Cell.copy`, ...), not a bare name, so a user def that
// happens to spell `Cell.copy` can never trigger fusion.

type ViewBindOp {
    view_copy,
    view_new,
    view_set,
    view_free,
}

struct ViewAccessorCall {
    op : ViewBindOp,
    args : List Term,
}

struct ViewBindPlan {
    op : ViewBindOp,
    args : List Term,
    binder : Binder,
    body : Term,
}

struct ViewPairArm {
    payload_var : Identifier,
    handle_var : Identifier,
    body : Term,
}

struct ViewOperands {
    cell : Option Term,
    value : Option Term,
}

#[partial]
def view_op_of_name (name : String) : Option ViewBindOp :=
    if String.beq name "init.view::Cell.copy" then Option.some ViewBindOp.view_copy
    else if String.beq name "init.view::Cell.new" then Option.some ViewBindOp.view_new
    else if String.beq name "init.view::Cell.set" then Option.some ViewBindOp.view_set
    else if String.beq name "init.view::Cell.free" then Option.some ViewBindOp.view_free
    else Option.none

#[partial]
def view_accessor_of (t : Term) : Option ViewAccessorCall :=
    match flatten_app_spine t {
        { head, args } =>
            match head {
                Term.var _ dbg =>
                    match dbg {
                        DebugName.named id_ =>
                            match view_op_of_name (symbol_identifier id_) {
                                Option.some op =>
                                    let call : ViewAccessorCall := { op := op, args := args } in
                                    Option.some call,
                                Option.none => Option.none,
                            },
                        DebugName.unnamed => Option.none,
                    },
                _ => Option.none,
            },
    }

/// `app (lam x => body) <accessor call>` -- the parser's desugaring of a
/// PURE `let x := Cell.copy c in body` (`lang/parser.mo`'s `let_term_body`).
/// The accessor's result is not `IO`, so there is no bind head to peel;
/// everything after the plan is built (`compile_view_bind_db`) is the same.
def view_let_plan (fun : Term) (arg : Term) : Option ViewBindPlan :=
    match term_peel fun {
        Term.lam b _typ body =>
            match view_accessor_of arg {
                Option.some call =>
                    match call {
                        { op, args } =>
                            let plan : ViewBindPlan :=
                                { op := op, args := args, binder := b, body := body } in
                            Option.some plan,
                    },
                Option.none => Option.none,
            },
        _ => Option.none,
    }

/// The last `n` terms of `xs`. The accessor's spine carries its
/// dictionary arguments BEFORE the source arguments (`[Copy A]` is
/// resolved to a dictionary VALUE and passed first -- see the emitted
/// `init.view::Cell.copy(i64 <dict>, i64 <cell>)`), so the operands this
/// fusion needs are always a suffix.
#[partial]
def view_last_n_terms (n : I64) (xs : List Term) : List Term :=
    List.reverse (view_first_n_terms n (List.reverse xs))

#[partial]
def view_first_n_terms (n : I64) (xs : List Term) : List Term :=
    if I64.beq n 0 then List.empty
    else
        match xs {
            List.empty => List.empty,
            List.cons x rest => List.cons x (view_first_n_terms (n - 1) rest),
        }

#[partial]
def view_operands (op : ViewBindOp) (args : List Term) : Option ViewOperands :=
    match op {
        ViewBindOp.view_copy => view_one_cell (view_last_n_terms 1 args),
        ViewBindOp.view_free => view_one_cell (view_last_n_terms 1 args),
        ViewBindOp.view_new => view_one_value (view_last_n_terms 1 args),
        ViewBindOp.view_set => view_cell_and_value (view_last_n_terms 2 args),
    }

#[partial]
def view_one_cell (xs : List Term) : Option ViewOperands :=
    match xs {
        List.cons cell rest =>
            match rest {
                List.empty =>
                    let ops : ViewOperands := { cell := Option.some cell, value := Option.none } in
                    Option.some ops,
                List.cons _ _ => Option.none,
            },
        List.empty => Option.none,
    }

#[partial]
def view_one_value (xs : List Term) : Option ViewOperands :=
    match xs {
        List.cons v rest =>
            match rest {
                List.empty =>
                    let ops : ViewOperands := { cell := Option.none, value := Option.some v } in
                    Option.some ops,
                List.cons _ _ => Option.none,
            },
        List.empty => Option.none,
    }

#[partial]
def view_cell_and_value (xs : List Term) : Option ViewOperands :=
    match xs {
        List.cons cell rest =>
            match rest {
                List.cons v rest2 =>
                    match rest2 {
                        List.empty =>
                            let ops : ViewOperands := { cell := Option.some cell, value := Option.some v } in
                            Option.some ops,
                        List.cons _ _ => Option.none,
                    },
                List.empty => Option.none,
            },
        List.empty => Option.none,
    }

/// Does this scrutinee name the do-bind's own binder?
#[partial]
def view_binder_matches (scrutinee : DebugName) (binder : Binder) : Bool :=
    match scrutinee {
        DebugName.named got =>
            match binder_name binder {
                DebugName.named want => String.beq (show_identifier got) (show_identifier want),
                DebugName.unnamed => false,
            },
        DebugName.unnamed => false,
    }

/// The only continuation shape a fused `get` may inline: a single-case
/// match on the bound variable, case `Pair.pair x c`, both fields plain
/// pattern variables. Anything else (a pass-through, a field pattern,
/// several cases) keeps the boxed `Pair`.
#[partial]
def view_pair_arm (c : CodegenCtx) (body : Term) (binder : Binder) : Option ViewPairArm :=
    // Laddered: this grammar supports no nested constructor patterns
    // (`Term.lit (Literal.match_ ..)` is not a pattern).
    match term_peel body {
        Term.lit lit_ => view_pair_literal lit_ binder,
        Term.elim e => view_pair_elim c e binder,
        _ => Option.none,
    }

/// The `Elim` form of the same shape: an elimination of the bound variable
/// with one arm, `pair` with two fields.
#[partial]
def view_pair_elim (c : CodegenCtx) (e : Elim) (binder : Binder) : Option ViewPairArm :=
    match term_peel e.scrutinee {
        Term.var _ dbg =>
            if Bool.not (view_binder_matches dbg binder) then Option.none
            else
                match ctx_find_inductive c e.inductive {
                    Option.none => Option.none,
                    Option.some checked_ind =>
                        let ind : Inductive := Checked.inductive_to_inductive checked_ind in
                        match elim_arms ind e {
                            Result.err _ => Option.none,
                            Result.ok arms =>
                                match arms {
                                    List.cons a rest =>
                                        match rest {
                                            List.empty => view_pair_elim_arm a,
                                            List.cons _ _ => Option.none,
                                        },
                                    List.empty => Option.none,
                                },
                        },
                },
        _ => Option.none,
    }

#[partial]
def view_pair_elim_arm (a : ElimArm) : Option ViewPairArm :=
    if Bool.not (String.beq (extract_base_name (symbol_identifier a.ctor)) "pair") then Option.none
    else
        match a.binders {
            List.cons payload_var rest =>
                match rest {
                    List.cons handle_var rest2 =>
                        match rest2 {
                            List.empty =>
                                let arm : ViewPairArm := { payload_var := payload_var, handle_var := handle_var, body := a.body } in
                                Option.some arm,
                            List.cons _ _ => Option.none,
                        },
                    List.empty => Option.none,
                },
            List.empty => Option.none,
        }

#[partial]
def view_pair_literal (lit_ : Literal) (binder : Binder) : Option ViewPairArm :=
    match lit_ {
        Literal.match_ scrut cases => view_pair_scrutinee scrut cases binder,
        _ => Option.none,
    }

#[partial]
def view_pair_scrutinee (scrut : Term) (cases : List MatchCase) (binder : Binder) : Option ViewPairArm :=
    match term_peel scrut {
        Term.var _ dbg =>
            if view_binder_matches dbg binder then
                match cases {
                    List.cons c rest =>
                        match rest {
                            List.empty => view_pair_case c,
                            List.cons _ _ => Option.none,
                        },
                    List.empty => Option.none,
                }
            else Option.none,
        _ => Option.none,
    }

#[partial]
def view_pair_case (c : MatchCase) : Option ViewPairArm :=
    match c {
        { name, args, body, field_pattern, .. } =>
            if String.beq (extract_base_name (symbol_identifier name)) "pair" then
                match field_pattern {
                    Option.none =>
                        match args {
                            List.cons payload_var rest =>
                                match rest {
                                    List.cons handle_var rest2 =>
                                        match rest2 {
                                            List.empty =>
                                                let arm : ViewPairArm :=
                                                    { payload_var := payload_var, handle_var := handle_var, body := body } in
                                                Option.some arm,
                                            List.cons _ _ => Option.none,
                                        },
                                    List.empty => Option.none,
                                },
                            List.empty => Option.none,
                        },
                    Option.some _ => Option.none,
                }
            else Option.none,
    }

/// Compile the fused bind's continuation inline (never lifted) and
/// splice it after the accessor's own instruction sequence. Mirrors
/// `try_compile_let_beta_db`'s tail: `materialize_branch_val`, then
/// `compose_seq`, so a continuation that is itself an `if`/`match` keeps
/// its own terminal block.
#[partial]
def compile_view_continuation (pre_instrs : List LLVMInstruction) (pre_blocks : List LLVMBasicBlock) (pre_val : LLVMValue) (funcs : List LLVMFunction) (globals : List LLVMGlobal) (bound_ctx : CodegenCtx) (body : Term) : Option CompileResult :=
    match compile_db_term_ir bound_ctx body {
        CompileResult.ok ctx2 instrs2_raw val2_raw blocks2 funcs2 globals2 =>
            match materialize_branch_val ctx2 body instrs2_raw val2_raw {
                { ctx := ctx2m, instrs := instrs2, val := val2 } =>
                    match compose_seq ({ instrs := pre_instrs, blocks := pre_blocks, val := pre_val }) ({ instrs := instrs2, blocks := blocks2, val := val2 }) {
                        { instrs := combined, blocks := all_blocks, val := last_val } =>
                            Option.some (CompileResult.ok ctx2m combined last_val all_blocks (List.append funcs funcs2) (List.append globals globals2)),
                    },
            },
    }

/// `new`/`set`: one native call whose result IS the value the do-binder
/// names.
#[partial]
def compile_view_call_bind_db (c : CodegenCtx) (target : String) (operands : List Term) (binder : Binder) (body : Term) : Option CompileResult :=
    let seq := compile_spine_args c operands in
    match fresh_temp seq.ctx {
        CtxStrPair.mk ctx_call temp =>
            let native_call := LLVMValue.call target LLVMType.i64_ seq.vals false in
            let assign := LLVMInstruction.assign temp native_call in
            match compose_seq ({ instrs := seq.instrs, blocks := seq.blocks, val := seq.last_val }) ({ instrs := List.cons assign List.empty, blocks := List.empty, val := LLVMValue.var_ temp }) {
                { instrs := call_instrs, blocks := call_blocks, val := call_last } =>
                    match binder_name binder {
                        DebugName.named name =>
                            let bound := ctx_bind_local ctx_call name (LLVMValue.var_ temp) in
                            compile_view_continuation call_instrs call_blocks call_last seq.funcs seq.globals bound body,
                        DebugName.unnamed =>
                            compile_view_continuation call_instrs call_blocks call_last seq.funcs seq.globals ctx_call body,
                    },
            },
    }

/// `free`: the accessor returns `IO Unit`. A binder named something
/// other than `_` gets a fresh `Unit` value; the common
/// `let _ <- Cell.free c` skips the allocation entirely.
#[partial]
def compile_view_free_bind_db (c : CodegenCtx) (cell : Term) (binder : Binder) (body : Term) : Option CompileResult :=
    let seq := compile_spine_args c (List.cons cell List.empty) in
    match fresh_temp seq.ctx {
        CtxStrPair.mk ctx_call temp =>
            let native_call := LLVMValue.call "monad_view_free" LLVMType.i64_ seq.vals false in
            let assign := LLVMInstruction.assign temp native_call in
            match compose_seq ({ instrs := seq.instrs, blocks := seq.blocks, val := seq.last_val }) ({ instrs := List.cons assign List.empty, blocks := List.empty, val := LLVMValue.var_ temp }) {
                { instrs := call_instrs, blocks := call_blocks, val := call_last } =>
                    match binder_name binder {
                        // `let _ <- Cell.free c` is the common shape: the
                        // binder cannot be referenced, so skip the Unit
                        // allocation entirely.
                        DebugName.named name =>
                            if String.beq (symbol_identifier name) "_"
                            then compile_view_continuation call_instrs call_blocks call_last seq.funcs seq.globals ctx_call body
                            else
                                match fresh_temp ctx_call {
                                    CtxStrPair.mk ctx_unit unit_temp =>
                                        let unit_tag := constructor_tag ctx_call "Unit.unit" in
                                        let unit_call := LLVMValue.call "alloc_constructor" LLVMType.i64_ (List.cons (LLVMValue.int_ unit_tag) (List.cons (LLVMValue.int_ 0) List.empty)) false in
                                        let unit_assign := LLVMInstruction.assign unit_temp unit_call in
                                        match compose_seq ({ instrs := call_instrs, blocks := call_blocks, val := call_last }) ({ instrs := List.cons unit_assign List.empty, blocks := List.empty, val := LLVMValue.var_ unit_temp }) {
                                            { instrs := full_instrs, blocks := full_blocks, val := full_last } =>
                                                let bound := ctx_bind_local ctx_unit name (LLVMValue.var_ unit_temp) in
                                                compile_view_continuation full_instrs full_blocks full_last seq.funcs seq.globals bound body,
                                        },
                                },
                        DebugName.unnamed =>
                            compile_view_continuation call_instrs call_blocks call_last seq.funcs seq.globals ctx_call body,
                    },
            },
    }

/// `get`: read the payload with `monad_view_payload`, pass the handle
/// through unchanged (the invariant `view_copy_impl` documents), bind the
/// two pattern variables, and inline the arm.
#[partial]
def compile_view_copy_bind_db (c : CodegenCtx) (cell : Term) (arm : ViewPairArm) : Option CompileResult :=
    let seq := compile_spine_args c (List.cons cell List.empty) in
    match fresh_temp seq.ctx {
        CtxStrPair.mk ctx_call temp =>
            let payload_call := LLVMValue.call "monad_view_payload" LLVMType.i64_ seq.vals false in
            let assign := LLVMInstruction.assign temp payload_call in
            match compose_seq ({ instrs := seq.instrs, blocks := seq.blocks, val := seq.last_val }) ({ instrs := List.cons assign List.empty, blocks := List.empty, val := LLVMValue.var_ temp }) {
                { instrs := call_instrs, blocks := call_blocks, val := call_last } =>
                    match seq.vals {
                        List.cons cell_val _rest =>
                            match arm {
                                { payload_var, handle_var, body := arm_body } =>
                                    let bound_payload := ctx_bind_local ctx_call payload_var (LLVMValue.var_ temp) in
                                    let bound_handle := ctx_bind_local bound_payload handle_var cell_val in
                                    compile_view_continuation call_instrs call_blocks call_last seq.funcs seq.globals bound_handle arm_body,
                            },
                        List.empty => Option.none,
                    },
            },
    }

#[partial]
def compile_view_bind_db (c : CodegenCtx) (plan : ViewBindPlan) : Option CompileResult :=
    match plan {
        { op, args, binder, body } =>
            match view_operands op args {
                Option.none => Option.none,
                Option.some ops =>
                    match ops {
                        { cell, value } =>
                            match op {
                                ViewBindOp.view_copy =>
                                    match cell {
                                        Option.some cell_arg =>
                                            match view_pair_arm c body binder {
                                                Option.some arm => compile_view_copy_bind_db c cell_arg arm,
                                                Option.none => Option.none,
                                            },
                                        Option.none => Option.none,
                                    },
                                ViewBindOp.view_new =>
                                    match value {
                                        Option.some v =>
                                            compile_view_call_bind_db c "monad_view_new" (List.cons v List.empty) binder body,
                                        Option.none => Option.none,
                                    },
                                ViewBindOp.view_set =>
                                    match cell {
                                        Option.some cell_arg =>
                                            match value {
                                                Option.some v =>
                                                    compile_view_call_bind_db c "monad_view_set" (List.cons cell_arg (List.cons v List.empty)) binder body,
                                                Option.none => Option.none,
                                            },
                                        Option.none => Option.none,
                                    },
                                ViewBindOp.view_free =>
                                    match cell {
                                        Option.some cell_arg => compile_view_free_bind_db c cell_arg binder body,
                                        Option.none => Option.none,
                                    },
                            },
                    },
            },
    }

#[partial]
def try_compile_view_bind_db (c : CodegenCtx) (fun : Term) (arg : Term) : Option CompileResult :=
    match view_let_plan fun arg {
        Option.none => Option.none,
        Option.some plan => compile_view_bind_db c plan,
    }

// ── IO do-bind fusion (heapless-loops H1) ───────────────────────────
//
// A do-bind in IO desugars to `Monad.bind m (λx. rest)`, which elaboration
// rewrites through the `Monad IO` instance to that instance's promoted
// method (`...::Monad_IO_bind`). Compiled naively that is
// `monad_io_bind(m, closure)`, and `monad_io_bind_impl` runs the
// continuation INSIDE its own C frame -- every recursive IO loop nests one
// frame per iteration, and Boehm keeps everything those frames reference
// (the weaver frame loop measured 649 MB/min;
// `plans/bootstrapping/heapless-loops.md`). Compiled IO is eager, so the
// bind is just "take `m`'s payload and continue": this fusion compiles the
// continuation INLINE, with no closure and no bind call. A recursive def's
// last statement then calls itself in tail position, which `tco.mo`
// already rewrites into a loop.
//
// Exactness: `IO.bind a f` is
// `IO.mk (RawIO.bind raw (λx. match f x { IO.mk r => r }))`, and
// `RawIO.bind` returns `f`'s value unchanged, so the inlined
// continuation's value IS the bind's value.
//
// The cancel check stays a real bind point: the runtime's
// `monad_io_bind_guard` performs `monad_io_bind_impl`'s sentinel/fiber
// check without calling anything, and the lowering branches on it. The
// cancel arm jumps to the merge phi rather than returning early on
// purpose -- `tco.mo` aborts the loop rewrite when pruning a recursive
// site would leave a phi with no predecessors, and this arm is the
// base-case edge it must keep.
//
// Shape-selected, never semantic: a hand-written `IO.bind` with a named
// continuation, plain `Monad.bind` (the generic form), or any other Monad
// falls through to the existing boxed path unchanged.

type IoBindKind {
    io_bind,
    raw_io_bind,
}

struct IoBindPlan {
    kind : IoBindKind,
    initializer : Term,
    binder : Binder,
    body : Term,
}

/// Everything the fused bind's entry block produces before the branch:
/// `m`'s value, the guard call, the compare, and the labels of the
/// cancel/continue/merge triangle.
struct IoBindEntry {
    ctx : CodegenCtx,
    entry : Triple,
    funcs : List LLVMFunction,
    globals : List LLVMGlobal,
    m_val : LLVMValue,
    guard_temp : String,
    then_label : String,
    else_label : String,
    merge_label : String,
}

/// The continue branch: the payload read plus the continuation, compiled
/// inline. `reached` is false when the body's own instructions already
/// ended in a terminator (a nested if/match), which the merge machinery
/// retargets.
struct IoBindCont {
    ctx : CodegenCtx,
    instrs : List LLVMInstruction,
    val : LLVMValue,
    blocks : List LLVMBasicBlock,
    reached : Bool,
    funcs : List LLVMFunction,
    globals : List LLVMGlobal,
}

/// The bind heads the fusion may claim. Deliberately NOT plain
/// `Monad.bind`: that spelling is the generic/abstract form, and fusing it
/// would treat an unknown monad as IO. The promoted spellings are matched
/// by their `::`-boundary suffix for the same reason the view fusion does
/// (the class's module prefix is not stable), while still excluding a user
/// def literally named `Foo_Monad_IO_bind`; `IO.bind`/`RawIO.bind` cover
/// hand-written binds. The IR tests pin the real spelling, so a prelude
/// rename fails loudly instead of silently losing the fusion.
#[partial]
def io_bind_kind_of_name (name : String) : Option IoBindKind :=
    if String.beq name "IO.bind" then Option.some IoBindKind.io_bind
    else if String.beq name "RawIO.bind" then Option.some IoBindKind.raw_io_bind
    else if String.ends_with name "::Monad_RawIO_bind" then Option.some IoBindKind.raw_io_bind
    else if String.ends_with name "::Monad_IO_bind" then Option.some IoBindKind.io_bind
    else Option.none

#[partial]
def io_bind_head_kind (t : Term) : Option IoBindKind :=
    match spine_head_name t {
        Option.some name => io_bind_kind_of_name name,
        Option.none => Option.none,
    }

/// `app (app <IO bind> <initializer>) (lam x => body)` -- a do-bind, with
/// the IO/RawIO bind head.
#[partial]
def io_bind_plan (callee : Term) (arg : Term) : Option IoBindPlan :=
    match term_peel arg {
        Term.lam b _typ body =>
            match term_peel callee {
                Term.app f m =>
                    match io_bind_head_kind f {
                        Option.some kind =>
                            let plan : IoBindPlan := { kind := kind, initializer := m, binder := b, body := body } in
                            Option.some plan,
                        Option.none => Option.none,
                    },
                _ => Option.none,
            },
        _ => Option.none,
    }

/// Compile `m` once, then the guard call, the compare and the branch into
/// the cancel (`then`) and continue (`else`) blocks.
#[partial]
def build_io_bind_entry (c : CodegenCtx) (m : Term) : Option IoBindEntry :=
    let seq := compile_spine_args c (List.cons m List.empty) in
    match seq.vals {
        List.empty => Option.none,
        List.cons m_val _rest =>
            match fresh_temp seq.ctx {
                CtxStrPair.mk ctx_guard guard_temp =>
                    let guard_instr := LLVMInstruction.assign guard_temp (LLVMValue.call "monad_io_bind_guard" LLVMType.i64_ (List.cons m_val List.empty) false) in
                    match compose_seq ({ instrs := seq.instrs, blocks := seq.blocks, val := seq.last_val }) ({ instrs := List.cons guard_instr List.empty, blocks := List.empty, val := LLVMValue.var_ guard_temp }) {
                        { instrs := instrs_guard, blocks := blocks_guard, val := _ } =>
                            match fresh_temp ctx_guard {
                                CtxStrPair.mk ctx_cmp cmp_temp =>
                                    let cmp_instr := LLVMInstruction.assign cmp_temp (LLVMValue.icmp_ne (LLVMValue.var_ guard_temp) (LLVMValue.int_ 0)) in
                                    match compose_seq ({ instrs := instrs_guard, blocks := blocks_guard, val := LLVMValue.var_ guard_temp }) ({ instrs := List.cons cmp_instr List.empty, blocks := List.empty, val := LLVMValue.var_ cmp_temp }) {
                                        { instrs := instrs_cmp, blocks := blocks_cmp, val := _ } =>
                                            match build_if_labels ctx_cmp {
                                                { ctx_after := ctx_labels, then_label, else_label, merge_label } =>
                                                    let branch_instr := LLVMInstruction.branch (LLVMValue.var_ cmp_temp) then_label else_label in
                                                    let entry := compose_seq ({ instrs := instrs_cmp, blocks := blocks_cmp, val := LLVMValue.var_ cmp_temp }) ({ instrs := List.cons branch_instr List.empty, blocks := List.empty, val := LLVMValue.var_ cmp_temp }) in
                                                    let e : IoBindEntry := { ctx := ctx_labels, entry := entry, funcs := seq.funcs, globals := seq.globals, m_val := m_val, guard_temp := guard_temp, then_label := then_label, else_label := else_label, merge_label := merge_label } in
                                                    Option.some e,
                                            },
                                    },
                            },
                    },
            },
    }

/// The payload value of a fused bind: `IO` reads a second field out of
/// the `RawIO.io` box, `RawIO`'s payload IS the first field (nothing to
/// copy -- an SSA `%t = %u` copy is not a valid LLVM instruction).
struct IoBindPayload {
    ctx : CodegenCtx,
    instrs : List LLVMInstruction,
    val : LLVMValue,
}

#[partial]
def io_bind_payload_read (c : CodegenCtx) (kind : IoBindKind) (raw_temp : String) : IoBindPayload :=
    match kind {
        IoBindKind.io_bind =>
            match fresh_temp c {
                CtxStrPair.mk ctx_p temp =>
                    let field_zero := List.cons (LLVMValue.int_ 0) List.empty in
                    let inner_call := LLVMValue.call "monad_get_field" LLVMType.i64_ (List.cons (LLVMValue.var_ raw_temp) field_zero) false in
                    let instr := LLVMInstruction.assign temp inner_call in
                    { ctx := ctx_p, instrs := List.cons instr List.empty, val := LLVMValue.var_ temp },
            },
        IoBindKind.raw_io_bind =>
            { ctx := c, instrs := List.empty, val := LLVMValue.var_ raw_temp },
    }

/// The continue branch. The payload read lives here, not in the entry
/// block: it must not run on the cancel path (where `m` is the sentinel,
/// not a constructor). `IO` wraps twice (`IO.mk (RawIO.io x)`); `RawIO`
/// once.
#[partial]
def compile_io_bind_cont (e : IoBindEntry) (kind : IoBindKind) (binder : Binder) (body : Term) : Option IoBindCont :=
    match fresh_temp e.ctx {
        CtxStrPair.mk ctx_raw raw_temp =>
            let field_zero := List.cons (LLVMValue.int_ 0) List.empty in
            let raw_instr := LLVMInstruction.assign raw_temp (LLVMValue.call "monad_get_field" LLVMType.i64_ (List.cons e.m_val field_zero) false) in
            match io_bind_payload_read ctx_raw kind raw_temp {
                { ctx := ctx_payload, instrs := payload_instrs, val := payload_val } =>
                    let bound_ctx := match binder_name binder {
                        DebugName.named name =>
                            if String.beq (symbol_identifier name) "_"
                            then ctx_payload
                            else ctx_bind_local ctx_payload name payload_val,
                        DebugName.unnamed => ctx_payload,
                    } in
                    match compile_db_term_ir (ctx_enter_branch bound_ctx) body {
                        CompileResult.ok ctx_b instrs_b val_b blocks_b funcs_b globals_b =>
                            let reached := not (ends_with_terminator instrs_b) in
                            let bmr := materialize_branch_val ctx_b body instrs_b val_b in
                            let tm := materialize_terminal_ret (not reached) bmr.ctx body bmr.val blocks_b in
                            let prefix := List.cons raw_instr payload_instrs in
                            let cont : IoBindCont := { ctx := ctx_leave_branch tm.ctx e.ctx.branch_depth, instrs := List.append prefix bmr.instrs, val := tm.val, blocks := tm.blocks, reached := reached, funcs := funcs_b, globals := globals_b } in
                            Option.some cont,
                    },
            },
    }

#[partial]
def compile_io_bind_db (c : CodegenCtx) (plan : IoBindPlan) : Option CompileResult :=
    match plan {
        { kind, initializer, binder, body } =>
            match build_io_bind_entry c initializer {
                Option.none => Option.none,
                Option.some e =>
                    match compile_io_bind_cont e kind binder body {
                        Option.none => Option.none,
                        Option.some cont =>
                            let then_block := build_branch_block e.then_label e.merge_label List.empty in
                            let else_block := build_branch_block e.else_label e.merge_label cont.instrs in
                            Option.some (build_merge_result {
                                ctx_else := cont.ctx,
                                merge_label := e.merge_label,
                                then_reaches := true,
                                then_val := LLVMValue.var_ e.guard_temp,
                                then_label := e.then_label,
                                else_reaches := cont.reached,
                                else_val := cont.val,
                                else_label := e.else_label,
                                entry_instrs := e.entry.instrs,
                                entry_blocks := e.entry.blocks,
                                entry_funcs := e.funcs,
                                entry_globals := e.globals,
                                blocks_then := List.empty,
                                blocks_else := cont.blocks,
                                funcs_then := List.empty,
                                funcs_else := cont.funcs,
                                globals_then := List.empty,
                                globals_else := cont.globals,
                                then_block := then_block,
                                else_block := else_block,
                            }),
                    },
            },
    }

#[partial]
def try_compile_io_bind_db (c : CodegenCtx) (fun : Term) (arg : Term) : Option CompileResult :=
    match io_bind_plan fun arg {
        Option.none => Option.none,
        Option.some plan => compile_io_bind_db c plan,
    }

#[partial]
def compile_db_app_ir (c : CodegenCtx) (fun : Term) (arg : Term) : CompileResult :=
    // The view fusion first: its shape (`app lam <view accessor call>`) is
    // also a plain let-beta redex, and only the view fusion knows how to
    // read the payload without building the `Pair`. Then the general IO
    // fusion, which claims every IO do-bind. Both run before
    // `try_compile_let_beta_db` could lift the continuation.
    match try_compile_view_bind_db c fun arg {
        Option.some result => result,
        Option.none =>
        match try_compile_io_bind_db c fun arg {
            Option.some result => result,
            Option.none =>
            // Check `let`-shaped beta-redexes next -- `fun` here is a bare
            // `Term.lam`, a shape none of the other cases below ever
            // match (they all key off `fun`/its own head being `Term.var`), so
            // ordering relative to them doesn't matter for correctness. It's
            // checked early purely because it's the single most common call
            // shape in real code (see its own doc comment).
            match try_compile_let_beta_db c fun arg {
                Option.some result => result,
                Option.none =>
                    // Check if this is a constructor application
                    match try_compile_constructor_app_db c fun arg {
                        Option.some result => result,
                        Option.none =>
                            match try_compile_inline_native_db c fun arg {
                                Option.some result => result,
                                Option.none => compile_general_db_call c fun arg,
                            },
                    },
            },
        },
    }

/// `let x := arg in body` (`lang/parser.mo`'s `let_term_body`) desugars
/// to literally `Term.app (Term.lam x _ body) arg` -- NOT a distinct
/// `Term.let_` AST node, so every `let` in the entire corpus is,
/// structurally, an immediately-applied lambda. Before this case
/// existed, `compile_db_app_ir` had no way to tell "immediately-applied"
/// apart from "stored/passed/returned as a first-class value" and
/// treated BOTH the same way: compiling `fun` via `compile_db_term_ir`
/// (`Term.lam`'s case) always LIFTS it to a brand-new independent
/// top-level LLVM function (`compile_db_lam_ir`, a single-parameter
/// function whose only local binding is that one parameter).
///
/// For a genuinely first-class lambda (stored in a variable, passed to
/// `List.map`, ...) that's the right (if still capture-incomplete --
/// see `compile_db_lam_ir`'s own doc comment) shape. But for a `let`,
/// it's actively wrong: lifting throws away every binding already in
/// scope in the CURRENT function, so a chain of lets --
/// `let a := 2 in let b := 3 in I64.add a b` -- lifts `b`'s continuation
/// into its OWN fresh function whose only parameter is named `p0`, and
/// since `ctx_bind_local` merely PREPENDS the new binding onto whatever
/// bindings the surrounding context (wrongly) carried forward, `a`
/// (bound to the OUTER lifted function's own `p0`) and `b` (bound to
/// the INNER one's `p0`) both end up resolving to the exact same LLVM
/// value `%p0` inside `b`'s function body -- `I64.add a b` silently
/// compiles as `add i64 %p0, %p0`. Confirmed via a real compile-and-run
/// repro (returned 6, not 5) before this fix, and via the classic
/// `llc: use of undefined value '%lambda_N'` failure for chains that
/// reference a still-outer-outer local no longer in scope at all once
/// lifted.
///
/// The fix: recognize this exact shape and DON'T lift at all -- this is
/// a plain beta-reduction, not a real closure. Compile `arg`, bind the
/// lambda's own parameter name directly to `arg`'s resulting value in
/// the CURRENT context (exactly what an ordinary `let` should do), and
/// keep compiling `body` inline in the SAME function. No new function,
/// no lost bindings, no capture problem -- because nothing is captured
/// across a function boundary at all.
#[partial]
def try_compile_let_beta_db (c : CodegenCtx) (fun : Term) (arg : Term) : Option CompileResult :=
    match fun {
        Term.lam dbg _typ body =>
            let name : Identifier := match binder_name dbg {
                named id => id,
                unnamed => Identifier.id "_",
            } in
            match compile_db_term_ir c arg {
                CompileResult.ok ctx1 instrs1 val1_raw blocks1 funcs1 globals1 =>
                    // `arg` may be a native boolean comparison
                    // (`I64.lt`/etc) -- box it into a genuine tagged
                    // Bool object HERE, at the let-binding site, same as
                    // `materialize_native_bool_arg`'s own doc comment
                    // (`compile_spine_args_go`/`compile_ntv_args_go`
                    // above): once bound to `name`, every LATER reference
                    // is just `Term.var name`, which loses the "this came
                    // from a native comparison" term-shape signal
                    // `ensure_i1_cond`/this same check needs -- so a
                    // let-bound comparison's raw `i1` must be boxed NOW,
                    // not deferred to whichever later use-site happens to
                    // re-derive it (most of them can't). Confirmed as a
                    // real gap via `bootstrap compile cli/src/main.mo
                    // monad`'s own self-compile (`render_source_context`,
                    // `lang/parser/diagnostic.mo`): a `let`-bound
                    // comparison reused as a LATER `if`'s own condition
                    // hit `ensure_i1_cond`'s "needs unboxing" branch
                    // (correctly, since `Term.var name` isn't itself a
                    // native-op application) and called `monad_get_tag`
                    // on a still-raw `i1` -- `llc: '%tN' defined with
                    // type 'i1' but expected 'i64'`.
                    //
                    // The boxing goes in via `compose_seq`, NOT a blind
                    // `List.append`. This site used to append, justified
                    // by "a native comparison never itself compiles to a
                    // branch/multiple blocks, so `instrs1` never ends in a
                    // terminator" -- and that is FALSE, because the
                    // comparison's own OPERANDS need not be pure:
                    //
                    //     def loc_eq_opt (got : Option Location) ... :=
                    //         match got {
                    //             Option.some l => I64.beq l.line expect.line
                    //                              && I64.beq l.column expect.column,
                    //             ...
                    //         }
                    //
                    // is a `let`-bound comparison in the desugared form,
                    // and `l.line` is a struct field access, which is a
                    // `entry`/`check`/`merge` block chain whose `merge`
                    // closes with `ret <the raw icmp>` (the `compose_seq`
                    // convention). So `instrs1` here DID end in a
                    // terminator (`br label %check_N`), the boxing
                    // instructions were appended AFTER it as dead code
                    // referencing a value defined only in a later block,
                    // and the merge block kept its raw `ret i64 <icmp>`:
                    // `llc: '%tN' defined with type 'i1' but expected
                    // 'i64'` at that `ret`, plus every later use of the
                    // bound name reading a temp that was never computed in
                    // its own block. MEASURED, four lines, before the fix:
                    // `let a := I64.beq l.line e.line; let b := ...; Bool.and a b`.
                    //
                    // `compose_seq` splices the boxing into whichever block
                    // ends in `ret <val1_raw>` -- exactly the right place,
                    // and exactly what `materialize_terminal_ret` does for
                    // the tail-position case -- while degrading to the old
                    // blind concatenation whenever `instrs1` is NOT already
                    // terminated (the pure-operand case that comment was
                    // written for), so nothing changes there.
                    match materialize_native_bool_arg ctx1 arg val1_raw {
                        { ctx := ctx1b, instrs := bool_instrs, val := val1 } =>
                            match compose_seq ({ instrs := instrs1, blocks := blocks1, val := val1_raw }) ({ instrs := bool_instrs, blocks := List.empty, val := val1 }) {
                                { instrs := instrs1m, blocks := blocks1m, val := val1m } =>
                                let ctx_bound := bind_let_with_plan ctx1b name val1 (term_is_fresh_ctor ctx1b arg) in
                                match compile_db_term_ir ctx_bound body {
                                    CompileResult.ok ctx2 instrs2_raw val2_raw blocks2 funcs2 globals2 =>
                                    // `body` (the let's own continuation)
                                    // needs the same materialization as
                                    // `arg` above -- confirmed via a real
                                    // repro (`lang/parser/position.mo`'s
                                    // `combine_line_col_scan`: `let
                                    // trailing := (if ...) in { struct
                                    // literal using trailing }`). The
                                    // struct literal is a SEPARATE,
                                    // already-filed bug (doesn't desugar
                                    // to `Term.con` here, `implementations/
                                    // 2026-08-29-struct-literal-not-
                                    // desugared-in-branch-position.md`),
                                    // but its `void_val` reaches THIS
                                    // exact site (a let's own body/
                                    // continuation) and `compose_seq`
                                    // splices it straight into the
                                    // `if`-expr's own dangling `ret %tN`
                                    // (from compiling `arg`) unmaterialized
                                    // -- `ret void` where `i64` is
                                    // expected. `materialize_branch_val`'s
                                    // own "skip if already terminated"
                                    // guard means this is a no-op whenever
                                    // `body` is itself branching (its own
                                    // `instrs2_raw` already ends in a
                                    // terminator then).
                                    match materialize_branch_val ctx2 body instrs2_raw val2_raw {
                                        { ctx := ctx2m, instrs := instrs2, val := val2 } =>
                                            match compose_seq ({ instrs := instrs1m, blocks := blocks1m, val := val1m }) ({ instrs := instrs2, blocks := blocks2, val := val2 }) {
                                                { instrs := combined, blocks := all_blocks, val := last_val } =>
                                                    Option.some (CompileResult.ok ctx2m combined last_val all_blocks (List.append funcs1 funcs2) (List.append globals1 globals2)),
                                            },
                                    },
                                },
                            },
                    },
            },
        _ => Option.none,
    }

/// Detects a fully-applied constructor call of ANY arity by flattening
/// the WHOLE application spine (`Term.app fun arg` as a unit, not just
/// `fun`/`arg` in isolation) and checking whether its ultimate HEAD is a
/// known constructor -- generalizes the previous single-arg-only version
/// (which only matched when `fun` was directly `Term.var`, so a 2+-arg
/// constructor call's outer `Term.app` -- `fun` itself another `Term.app`
/// -- never matched at all and fell through to `compile_general_db_call`'s
/// ordinary-function-call path, producing `llc: use of undefined value
/// '@Foo_bar'` for any constructor with 2+ fields, INCLUDING builtins
/// like `List.cons`, not just user-defined types). Safe to flatten the
/// full spine here: `compile_db_app_ir` (this function's own caller) is
/// only ever invoked once per ORIGINAL, outermost `Term.app` node in the
/// term tree (`compile_db_term_ir`'s own top-down dispatch) --
/// `compile_general_db_call`'s own internal spine-flattening never
/// re-enters this "try" chain on an inner node, so there's no risk of
/// this matching a PARTIAL sub-application twice.
/// See `implementations/2026-08-29-user-defined-constructor-codegen-gap.md`.
/// `is_constructor_var`'s own bare-name-only lookup (needed for match-arm
/// dispatch, which really can only ever supply a bare constructor name --
/// see its own doc comment) can't distinguish an ordinary top-level
/// FUNCTION from a data constructor of some unrelated type that happens
/// to share the same bare name -- e.g. `lang/parser/combinators.mo`'s own
/// `def tag (s : String) (input : Text) : ParseResult String` versus
/// `lang/parser/core.mo`'s `ParseError`'s `tag (expected) (remaining)`
/// constructor: same bare name, same arity. Reusing that table here to
/// decide "is this call spine's head actually a constructor?" silently
/// miscompiled EVERY call to the real `tag` function throughout
/// `lang/parser.mo`/`combinators.mo` into `alloc_constructor`-ing a bare
/// `ParseError.tag` object instead -- confirmed via a minimal standalone
/// repro (a same-named 2-arg function alongside a same-named 2-arg
/// constructor) and via the real self-compiled binary's own crash
/// (`String_length` segfaulting on a garbage pointer, deep in
/// `furthest_error`/`alt_fold`'s recursion, the moment the resulting
/// binary tried to parse anything -- `llc`'s IR verifier can't catch
/// this, the miscompiled IR is structurally valid, just semantically
/// wrong). A genuine constructor is never ALSO a real top-level def, so
/// checking `ctx_lookup_arity` (keyed the same way an ordinary function
/// call's own callee name resolution already is, `compile_db_term_ir`'s
/// `Term.var` case just above) and preferring the function-call
/// interpretation whenever it's present cannot false-negative on any
/// real constructor call, and directly resolves this class of collision
/// without touching the parser's own source.
#[partial]
def try_compile_constructor_app_db (c : CodegenCtx) (fun : Term) (arg : Term) : Option CompileResult :=
    match flatten_app_spine (Term.app fun arg) {
        { head, args } =>
            match head {
                Term.var idx dbg =>
                    match dbg {
                        DebugName.named id =>
                            let name := symbol_identifier id in
                            let llvm_name := ref_symbol_name id in
                            let looks_like_ctor := is_constructor_var c name in
                            let also_a_real_fn := match ctx_lookup_arity c llvm_name {
                                Option.some _ => true,
                                Option.none => false,
                            } in
                            // A LOCAL of the same bare name shadows the
                            // constructor, and `compile_call_head` -- the
                            // fallback this bails out to -- already checks
                            // locals first. Without the same check here the
                            // earlier try wins and steals the call: an
                            // arity-1 constructor named `f` anywhere in the
                            // whole-program namespace turned
                            // `init/src/io.mo`'s `Monad IO`.bind
                            // (`match a { io a => f a }`) into
                            // `alloc_constructor`, so bind returned a
                            // wrapped payload and never invoked its
                            // continuation -- every `do` block in any
                            // program loading that module silently did
                            // nothing. Found via `motes/tui`'s `Key.f
                            // (n : I64)`; pinned by
                            // `slow_tests/src/codegen_ctor_shadows_param_tests.mo`.
                            let also_a_local := match ctx_lookup_local c id {
                                Option.some _ => true,
                                Option.none => false,
                            } in
                            if looks_like_ctor && Bool.not also_a_real_fn && Bool.not also_a_local
                            then
                                let base_name := extract_base_name name in
                                let con := Con.mk (Identifier.id base_name) (NamePath.mk List.empty) (List.length args) (wrap_some_list args) in
                                Option.some (compile_con_ir c con)
                            else Option.none,
                        DebugName.unnamed => Option.none,
                    },
                _ => Option.none,
            },
    }

#[partial]
def wrap_some_list (xs : List Term) : List (Option Term) := match xs {
    List.empty => List.empty,
    List.cons x rest => List.cons (Option.some x) (wrap_some_list rest),
}

#[partial]
def try_compile_inline_native_db (c : CodegenCtx) (fun : Term) (arg : Term) : Option CompileResult :=
    match fun {
        Term.app fun2 arg2 =>
            match fun2 {
                Term.var idx dbg =>
                    match dbg {
                        DebugName.named id =>
                            let name := symbol_identifier id in
                            match lookup_native_any name {
                                Option.some op =>
                                    Option.some (compile_native_app_db c op arg2 arg),
                                Option.none => Option.none,
                            },
                        DebugName.unnamed => Option.none,
                    },
                _ => Option.none,
            },
        Term.var idx dbg =>
            match dbg {
                DebugName.named id =>
                    let name := symbol_identifier id in
                    match lookup_native_any name {
                        Option.some op =>
                            Option.some (compile_native_app_unary_db c op arg),
                        Option.none => Option.none,
                    },
                DebugName.unnamed => Option.none,
            },
        _ => Option.none,
    }

/// Every native op whose Monad-level declared type is `RawIO _`
/// (`std/io.mo`) -- `op_file_exists`/`op_is_dir` -- needs its raw call
/// result wrapped in a real `RawIO.io`-tagged constructor before the
/// `.mo` wrapper can add `IO.mk` and the value be used as an `IO` value
/// (do-notation's `<-`, `Monad_IO_bind`, ...). The 8
/// arithmetic/comparison ops and
/// `op_i64_to_string` (`I64 -> String`, genuinely pure, no `IO` in its
/// type at all) do not. Used as-is, the raw result was misread by
/// `Monad_IO_bind`'s `monad_get_field(io_val, 0)` as a tagged
/// constructor object -- compiled and linked cleanly, then segfaulted the
/// moment the bound value was used.
#[partial]
def needs_raw_io_wrap (op : NativeOp) : Bool :=
    match op {
        NativeOp.op_file_exists => true,
        NativeOp.op_is_dir => true,
        // `String.hash : String -> U64` is pure (init/string.mo) -- no
        // `IO` in its type at all, same as `op_i64_to_string`.
        NativeOp.op_string_hash => false,
        _ => false,
    }

/// `IO.file_exists`/`IO.is_dir` (`monad_file_exists`/`monad_is_dir`,
/// `runtime.c`) use a "truthy pointer" C convention -- a non-null
/// pointer for true, `NULL` for false -- not a genuine tagged `Bool`.
/// Left as-is, `wrap_raw_io_value_native_result` stores that raw pointer
/// directly as `RawIO.io _`'s field, so any `if` that later consumes it
/// (through a `do`-block bind, never as a bare comparison term, so
/// `term_is_native_bool_op`'s fast path never applies) calls
/// `monad_get_tag` on it and reads garbage header bytes at that address
/// instead of a real tag -- the branch then always reads false.
/// Confirmed live: `IO.is_dir (Path.path "/tmp")` printed "false" once
/// compiled and run (correct under the tree-walking interpreter).
#[partial]
def native_op_returns_truthy_ptr (op : NativeOp) : Bool := match op {
    NativeOp.op_file_exists => true,
    NativeOp.op_is_dir => true,
    _ => false,
}

/// Fixes the gap `native_op_returns_truthy_ptr`'s doc comment
/// describes, the same way `materialize_native_bool_arg` fixes the
/// sibling i1-vs-value gap: `icmp_ne` the raw pointer against 0 first
/// to get a genuine i1, then reuse its zext + `2 - raw` tag mapping to
/// build a real heap `Bool` constructor.
#[partial]
def materialize_truthy_ptr_as_bool (c : CodegenCtx) (raw_val : LLVMValue) : MaterializedVal :=
    match fresh_temp c {
        CtxStrPair.mk ctx0 cmp_temp =>
            match fresh_temp ctx0 {
                CtxStrPair.mk ctx1 zext_temp =>
                    match fresh_temp ctx1 {
                        CtxStrPair.mk ctx2 tag_temp =>
                            match fresh_temp ctx2 {
                                CtxStrPair.mk ctx3 con_temp =>
                                    let cmp_instr := LLVMInstruction.assign cmp_temp (LLVMValue.icmp_ne raw_val (LLVMValue.int_ 0)) in
                                    let zext_instr := LLVMInstruction.assign zext_temp (LLVMValue.zext (LLVMValue.var_ cmp_temp) LLVMType.i1_ LLVMType.i64_) in
                                    let tag_val := LLVMValue.sub (LLVMValue.int_ 2) (LLVMValue.var_ zext_temp) in
                                    let tag_instr := LLVMInstruction.assign tag_temp tag_val in
                                    let con_val := LLVMValue.call "alloc_constructor" LLVMType.i64_ (List.cons (LLVMValue.var_ tag_temp) (List.cons (LLVMValue.int_ 0) List.empty)) false in
                                    let con_instr := LLVMInstruction.assign con_temp con_val in
                                    { ctx := ctx3, instrs := (List.cons cmp_instr (List.cons zext_instr (List.cons tag_instr (List.cons con_instr List.empty)))), val := (LLVMValue.var_ con_temp) },
                            },
                    },
            },
    }

#[partial]
def compile_native_app_unary_db (c : CodegenCtx) (op : NativeOp) (arg : Term) : CompileResult :=
    match compile_db_term_ir c arg {
        CompileResult.ok ctx1 instrs1 val1 blocks1 funcs1 globals1 =>
            // For unary native operations like file_exists, call the runtime function
            match fresh_temp ctx1 {
                CtxStrPair.mk ctx_t temp =>
                    let fn_name := native_op_to_fn_name op in
                    let call_val := LLVMValue.call fn_name LLVMType.i64_ (List.cons val1 List.empty) false in
                    let assign_instr := LLVMInstruction.assign temp call_val in
                    // `println (if p then "a" else "b")`-shaped code:
                    // `arg` itself branching means `instrs1` already
                    // ends in a terminator -- splice via `compose_seq`
                    // instead of blindly appending (see its own doc
                    // comment above `ends_with_terminator`).
                    match compose_seq ({ instrs := instrs1, blocks := blocks1, val := val1 }) ({ instrs := (List.cons assign_instr List.empty), blocks := List.empty, val := (LLVMValue.var_ temp) }) {
                        { instrs := new_instrs, blocks := new_blocks, val := _ } =>
                            if needs_raw_io_wrap op then
                                if native_op_returns_truthy_ptr op then
                                    match materialize_truthy_ptr_as_bool ctx_t (LLVMValue.var_ temp) {
                                        { ctx := ctx_b, instrs := bool_instrs, val := bool_val } =>
                                            wrap_raw_io_value_native_result ctx_b (LLVMValue.var_ temp) bool_instrs new_instrs new_blocks funcs1 globals1 bool_val,
                                    }
                                else
                                    wrap_raw_io_value_native_result ctx_t (LLVMValue.var_ temp) List.empty new_instrs new_blocks funcs1 globals1 (LLVMValue.var_ temp)
                            else
                                CompileResult.ok ctx_t new_instrs (LLVMValue.var_ temp) new_blocks funcs1 globals1,
                    },
            },
    }

/// Wraps an ALREADY-COMPUTED value (`inner_val`, e.g. `file_exists`'s
/// materialized `Bool`) ONCE as `RawIO.io inner_val` -- the `.mo` wrapper
/// adds `IO.mk`, exactly like a `raw_io_passthrough` native. See
/// `needs_raw_io_wrap`'s own doc comment for why this is needed.
/// `extra_pre_instrs` (empty except at the truthy-pointer-to-`Bool` call
/// site above, which must run its own materialization instructions BEFORE
/// the `RawIO.io _` alloc) comes before `prior_instrs`/
/// `prior_blocks` positionally to match.
///
/// `prior_val` -- the raw native call's OWN result value -- is required,
/// not optional: whenever the native's ARGUMENT was itself branching
/// (`IO.is_dir (if p then a else b)`), `prior_instrs`/`prior_blocks`
/// already end in a real terminator (`compose_seq`'s own convention --
/// see its doc comment), and the ONLY way to correctly append more code
/// is `compose_seq` again, which needs `prior_val` to find the right
/// terminal block to splice into. Naively `List.append`-ing the wrap code
/// onto `prior_instrs` used to put it right after that terminator instead
/// -- unreachable dead code, with the branching arg's own placeholder
/// `ret` becoming the function's real, early, wrong answer.
#[partial]
def wrap_raw_io_value_native_result (ctx : CodegenCtx) (prior_val : LLVMValue) (extra_pre_instrs : List LLVMInstruction) (prior_instrs : List LLVMInstruction) (prior_blocks : List LLVMBasicBlock) (funcs : List LLVMFunction) (globals : List LLVMGlobal) (inner_val : LLVMValue) : CompileResult :=
    match fresh_temp ctx {
        CtxStrPair.mk ctx_raw temp_raw =>
            let raw_alloc := LLVMValue.alloc_constructor (constructor_tag ctx "RawIO.io") (List.cons inner_val List.empty) in
            let raw_instr := LLVMInstruction.assign temp_raw raw_alloc in
            match build_set_field_instrs (LLVMValue.var_ temp_raw) (List.cons inner_val List.empty) 0 ctx_raw {
                { ctx := ctx_set, instrs := raw_set_instrs } =>
                    let wrap_instrs := List.append extra_pre_instrs (List.cons raw_instr raw_set_instrs) in
                    match compose_seq ({ instrs := prior_instrs, blocks := prior_blocks, val := prior_val }) ({ instrs := wrap_instrs, blocks := List.empty, val := (LLVMValue.var_ temp_raw) }) {
                        { instrs := all_instrs, blocks := all_blocks, val := final_val } =>
                            CompileResult.ok ctx_set all_instrs final_val all_blocks funcs globals,
                    },
            },
    }

#[partial]
def native_op_to_fn_name (op : NativeOp) : String := match op {
    NativeOp.op_add => "I64_add",
    NativeOp.op_sub => "I64_sub",
    NativeOp.op_mul => "I64_mul",
    NativeOp.op_sdiv => "I64_div",
    NativeOp.op_eq => "I64_eq",
    NativeOp.op_lt => "I64_lt",
    NativeOp.op_gt => "I64_gt",
    NativeOp.op_ne => "I64_ne",
    NativeOp.op_file_exists => "monad_file_exists",
    NativeOp.op_is_dir => "monad_is_dir",
    NativeOp.op_string_hash => "monad_string_hash",
    NativeOp.op_i64_to_string => "monad_i64_to_string",
}

/// `arg2`'s own compiled fragment (`instrs2`/`blocks2`/...) used to be
/// combined with `arg`'s via blind `List.append instrs2 instrs1`,
/// with `blocks`/`funcs`/`globals` from BOTH operands silently
/// DISCARDED entirely (`_ _ _` on both matches) -- i.e. this had the
/// same "dropped continuation" bug as every other combine site in this
/// file (see `compose_seq`'s own doc comment) AND an even more basic
/// one: any branching operand's own `then`/`else`/`merge` blocks were
/// thrown away outright, not merely misplaced. `a + (if p then 1 else
/// 2)`-shaped code -- and, since `==`/`<`/`>` are native ops too,
/// ordinary boolean comparisons wrapping a conditional -- hit this.
#[partial]
def compile_native_app_db (c : CodegenCtx) (op : NativeOp) (arg2 : Term) (arg : Term) : CompileResult :=
    match compile_db_term_ir c arg2 {
        CompileResult.ok ctx2 instrs2 val2 blocks2 funcs2 globals2 =>
            match compile_db_term_ir ctx2 arg {
                CompileResult.ok ctx1 instrs1 val1 blocks1 funcs1 globals1 =>
                    // `compose_seq_acc`: a PURE second operand (a literal --
                    // `triple_is_pure`) must keep `val2` as the running
                    // splice-target token; composing it anyway would rewrite a
                    // branching FIRST operand's terminal block to
                    // `ret <literal>` and strand the native op itself as dead
                    // code after its branch (`llvm_value_eq` refuses literal
                    // splice targets).
                    match compose_seq_acc ({ instrs := instrs2, blocks := blocks2, val := val2 }) ({ instrs := instrs1, blocks := blocks1, val := val1 }) {
                        { instrs := combined, blocks := all_blocks, val := last_val } =>
                            let all_funcs := List.append funcs2 funcs1 in
                            let all_globals := List.append globals2 globals1 in
                            // Literal operands fold; an op with no inline
                            // form (`compile_native_val` is `none`) is the
                            // runtime call, via `emit_arith_instr`.
                            match extract_lit_from_val val2 {
                                Option.some n1 =>
                                    match extract_lit_from_val val1 {
                                        Option.some n2 =>
                                            match fold_native_const op n1 n2 {
                                                Option.some folded =>
                                                    CompileResult.ok ctx1 combined folded all_blocks all_funcs all_globals,
                                                Option.none =>
                                                    emit_arith_instr ctx1 op val2 val1 combined all_blocks all_funcs all_globals last_val,
                                            },
                                        Option.none =>
                                            emit_arith_instr ctx1 op val2 val1 combined all_blocks all_funcs all_globals last_val,
                                    },
                                Option.none =>
                                    emit_arith_instr ctx1 op val2 val1 combined all_blocks all_funcs all_globals last_val,
                            },
                    },
            },
    }

pub struct AppSpine {
    head : Term,
    args : List Term,
}

/// Walks a left-nested `Term.app` chain (`f a b c` desugars to
/// `App (App (App f a) b) c`) down to its non-App head, collecting
/// arguments in left-to-right call order. Needed so a multi-argument
/// call to a top-level def (which `compile_db_def_ir` already uncurries
/// into ONE N-ary LLVM function -- see its `collect_db_params`/
/// `strip_db_lams`) compiles to ONE call with every argument, instead of
/// one (wrong, single-argument) call per nested `Term.app`.
#[partial]
def flatten_app_spine (t : Term) : AppSpine :=
    flatten_app_spine_go t List.empty

#[partial]
def flatten_app_spine_go (t : Term) (acc : List Term) : AppSpine :=
    // Peels, for the same reason `flatten_call_spine_go` (`lang/scope.mo`)
    // does: an early-terminated spine emits the wrong call shape.
    match term_peel t {
        Term.app fun_ arg_ => flatten_app_spine_go fun_ (List.cons arg_ acc),
        _ => { head := term_peel t, args := acc },
    }

/// `last_val` is the running "last-known value" from `compose_seq`'s
/// own accumulation (see `compile_spine_args_go`) -- exposed so THIS
/// spine's own caller (`compile_general_db_call`) can keep correctly
/// splicing after it too, instead of losing track once the args are
/// fully combined.
pub struct SpineArgs {
    ctx : CodegenCtx,
    instrs : List LLVMInstruction,
    blocks : List LLVMBasicBlock,
    funcs : List LLVMFunction,
    globals : List LLVMGlobal,
    vals : List LLVMValue,
    last_val : LLVMValue,
}

#[partial]
def compile_spine_args (c : CodegenCtx) (terms : List Term) : SpineArgs :=
    compile_spine_args_go c terms List.empty List.empty List.empty List.empty List.empty LLVMValue.void_val

/// Compile every argument term in a flattened spine, in order,
/// threading the ctx/instrs/blocks/funcs/globals accumulation through
/// each one -- same pattern `compile_ntv_args_go` uses for native calls,
/// just over a plain `List Term` (no `Option` wrapping needed).
///
/// Accumulator-style, sequencing each arg via `compose_seq_acc` (see
/// its own doc comment) instead of blindly
/// concatenating instrs -- this USED to combine the first arg's own
/// instrs with the WHOLE recursively-combined rest of the spine as one
/// flat step, which had no single value to splice against whenever the
/// REST covered more than one arg (a multi-arg spine has no one
/// "value"), so a branching arg followed by more arguments silently
/// dropped everything after it -- the exact bug `let x := (if/match) in
/// f x y z` hits (`let`s desugar to an application spine).
#[partial]
def compile_spine_args_go (c : CodegenCtx) (terms : List Term) (acc_instrs : List LLVMInstruction) (acc_blocks : List LLVMBasicBlock) (acc_funcs : List LLVMFunction) (acc_globals : List LLVMGlobal) (acc_vals : List LLVMValue) (acc_val : LLVMValue) : SpineArgs :=
    match terms {
        // Trailing comma load-bearing -- see `build_get_env_instrs`'s
        // doc comment (codegen/emit.mo) for why.
        List.empty => { ctx := c, instrs := acc_instrs, blocks := acc_blocks, funcs := acc_funcs, globals := acc_globals, vals := List.reverse acc_vals, last_val := acc_val },
        List.cons t rest =>
            match compile_db_term_ir c t {
                CompileResult.ok ctx1 instrs1 val1_raw blocks1 funcs1 globals1 =>
                    // `val1_raw` may be `LLVMValue.void_val` (e.g. `t`
                    // is `Term.hole`, do-notation's own implicit
                    // trailing `Monad.pure hole`) -- an ARGUMENT
                    // position can never legally be LLVM's own `void`
                    // (only a function's own return type may be
                    // `void`), so materialize a real Unit value first
                    // (see `materialize_void`'s own doc comment).
                    match materialize_void ctx1 val1_raw {
                        { ctx := ctx1m, instrs := void_instrs, val := val1_v } =>
                            match materialize_native_bool_arg ctx1m t val1_v {
                                { ctx := ctx1b, instrs := bool_instrs, val := val1 } =>
                                    // Splice, don't blind-append -- see
                                    // `try_compile_let_beta_db`'s own doc
                                    // comment for the measured repro. `blocks1`
                                    // MUST come from the splice result rather
                                    // than the original compile: the boxing's
                                    // own instructions are what the rewritten
                                    // terminal block now ends with.
                                    match compose_seq_acc ({ instrs := instrs1, blocks := blocks1, val := val1_raw }) ({ instrs := (List.append void_instrs bool_instrs), blocks := List.empty, val := val1 }) {
                                        { instrs := instrs1m, blocks := blocks1m, val := val1m } =>
                                            // `compose_seq_acc` for the same reason as
                                            // `compile_ntv_args_go` above: a PURE arg
                                            // (literal/bare reference -- `triple_is_pure`)
                                            // must leave the accumulator untouched so
                                            // `acc_val` keeps identifying the block
                                            // execution is actually in (its own value
                                            // still reaches `acc_vals` below regardless).
                                            match compose_seq_acc ({ instrs := acc_instrs, blocks := acc_blocks, val := acc_val }) ({ instrs := instrs1m, blocks := blocks1m, val := val1m }) {
                                                { instrs := new_instrs, blocks := new_blocks, val := new_val } =>
                                                    compile_spine_args_go ctx1b rest
                                                        new_instrs new_blocks
                                                        (List.append acc_funcs funcs1)
                                                        (List.append acc_globals globals1)
                                                        (List.cons val1 acc_vals)
                                                        new_val,
                                            },
                                    },
                            },
                    },
            },
    }

/// Compiles a call spine's own `head` (the function being applied,
/// after `flatten_app_spine`) -- deliberately NOT the same as plain
/// `compile_db_term_ir`, which (as of the fix documented on its own
/// `Term.var` case above) now emits a real 0-arg CALL for a bare
/// global-name reference in ordinary VALUE position. `head` is a
/// CALLEE position: `compile_general_db_call`'s own caller (below)
/// needs the bare `LLVMValue.var_ <name>` shape back, unevaluated, so
/// it can build ONE outer call carrying all of `args` — calling `head`
/// itself first (0 args) and THEN trying to apply the result to
/// `args` would be wrong. Mirrors the exact bare-name-extraction shape
/// `try_compile_constructor_app_db`/`try_compile_inline_native_db`
/// already use for the same reason, generalized to the "plain
/// function, no constructor/native match" case those two don't cover.
#[partial]
def compile_call_head (c : CodegenCtx) (head : Term) : CompileResult :=
    match head {
        Term.var idx dbg =>
            match dbg {
                DebugName.named id =>
                    match ctx_lookup_local c id {
                        Option.some _ => compile_db_term_ir c head,
                        Option.none =>
                            let name := symbol_identifier id in
                            let llvm_name := ref_symbol_name id in
                            // IS reachable: `try_compile_constructor_app_
                            // db` bails out to `Option.none` (falling
                            // through to here, via `compile_general_db_
                            // call`) whenever `is_constructor_var` is
                            // true but `ctx_lookup_arity` shows the SAME
                            // bare name is ALSO a real top-level def --
                            // see that function's own doc comment for
                            // why (a function/constructor bare-name
                            // collision). This check must stay in sync
                            // with that one: without the SAME `ctx_
                            // lookup_arity` guard here, a real function
                            // reaching this fallback would still get
                            // misclassified as a constructor right here
                            // instead, one level down.
                            let also_a_real_fn := match ctx_lookup_arity c llvm_name {
                                Option.some _ => true,
                                Option.none => false,
                            } in
                            if is_constructor_var c name && Bool.not also_a_real_fn
                            then compile_db_term_ir c head
                            else
                                // `fn_ref`, not `var_` -- this IS a
                                // statically-known callable global
                                // function name (not a local SSA
                                // register that merely happens to hold
                                // a runtime value) -- see `fn_ref`'s own
                                // doc comment, `llvm/src/ir.mo`.
                                CompileResult.ok c List.empty (LLVMValue.fn_ref (resolve_call_name c llvm_name)) List.empty List.empty List.empty,
                    },
                DebugName.unnamed => compile_db_term_ir c head,
            },
        _ => compile_db_term_ir c head,
    }

#[partial]
def compile_general_db_call (c : CodegenCtx) (fun : Term) (arg : Term) : CompileResult :=
    match flatten_app_spine (Term.app fun arg) {
        { head, args } =>
            match compile_call_head c head {
                CompileResult.ok ctx_h_raw instrs_h_raw val_h_raw blocks_h funcs_h globals_h =>
                    // `head` -- a COMPUTED callee (a struct/dictionary
                    // field extraction, a branching expression, ...) --
                    // can compile to a raw `void_val`/native-`i1`, same as
                    // any other call-argument or branch-merge position
                    // (`materialize_branch_val`'s own doc comment). Left
                    // unmaterialized here, `combine_indirect_call` passed
                    // it straight through as `apply_closureN`'s own first
                    // argument -- `llc: void type only allowed for
                    // function results`, `call i64 @apply_closure3(void
                    // void, ...)`. Confirmed blocking `bootstrap compile
                    // cli/src/main.mo monad`'s self-compile once it got past
                    // the write_file/user-defined-constructor fixes.
                    match materialize_branch_val ctx_h_raw head instrs_h_raw val_h_raw {
                        { ctx := ctx_h, instrs := instrs_h, val := val_h } =>
                        match compile_spine_args ctx_h args {
                            { ctx := ctx_a, instrs := instrs_a, blocks := blocks_a, funcs := funcs_a, globals := globals_a, vals := vals_a, last_val := last_val_a } =>
                            // `compose_seq_acc`: an all-PURE spine (every
                            // argument a literal/bare reference --
                            // `triple_is_pure`) must keep `val_h` as the
                            // running splice-target token; composing it anyway
                            // would rewrite a BRANCHING callee's terminal
                            // block to `ret <last literal>` and strand the
                            // call itself as dead code after its branch.
                            match compose_seq_acc ({ instrs := instrs_h, blocks := blocks_h, val := val_h }) ({ instrs := instrs_a, blocks := blocks_a, val := last_val_a }) {
                                { instrs := combined, blocks := all_blocks, val := combined_val } =>
                                    let all_funcs := List.append funcs_h funcs_a in
                                    let all_globals := List.append globals_h globals_a in
                                    // Dispatch on `val_h` itself (WHICH
                                    // function to call), not
                                    // `combined_val` (compose_seq's own
                                    // "last known value", used only for
                                    // splicing purposes below).
                                    match val_h {
                                        // Only `fn_ref` -- produced
                                        // exclusively by `compile_call_head`'s
                                        // own bare-global-name-in-callee-
                                        // position bypass -- means the
                                        // callee is a statically-known
                                        // global function; see its own
                                        // doc comment (`llvm/src/ir.mo`)
                                        // for why `var_` (an SSA local
                                        // register that may itself hold a
                                        // runtime closure value) must NOT
                                        // be treated the same way.
                                        LLVMValue.fn_ref name =>
                                            combine_direct_call_arity_checked ctx_a name vals_a combined all_blocks all_funcs all_globals combined_val,
                                        // Any other shape (`var_`, `parm_`,
                                        // or a computed value -- a struct/
                                        // dictionary field extraction, a
                                        // local holding a boxed function
                                        // value, ...) means the callee
                                        // isn't a statically-known global
                                        // name -- go through a real
                                        // indirect call (Phase 0 of
                                        // plans/bootstrapping/self-hosted-compiler.md's
                                        // dictionary-passing plan) instead
                                        // of silently producing `void_val`.
                                        _ =>
                                            combine_indirect_call ctx_a val_h vals_a combined all_blocks all_funcs all_globals combined_val,
                                    },
                            },
                        },
                    },
            },
    }

/// `arg_vals` holds every argument in the flattened call spine, in
/// order -- emits ONE call carrying all of them (see `flatten_app_spine`).
/// `last_val` is `compose_seq`'s own running "last-known value" from
/// combining the callee + every argument (`compile_general_db_call`) --
/// needed so the CALL instruction itself gets correctly spliced into a
/// branching callee/argument's own terminal block too, instead of just
/// everything BEFORE it.
#[partial]
def combine_direct_call (ctx_a : CodegenCtx) (name : String) (arg_vals : List LLVMValue) (combined : List LLVMInstruction) (blocks : List LLVMBasicBlock) (funcs : List LLVMFunction) (globals : List LLVMGlobal) (last_val : LLVMValue) : CompileResult :=
    match fresh_temp ctx_a {
        CtxStrPair.mk ctx_t temp =>
            let call_instr := LLVMInstruction.assign temp
                (LLVMValue.call name LLVMType.i64_ arg_vals false) in
            match compose_seq ({ instrs := combined, blocks := blocks, val := last_val }) ({ instrs := (List.cons call_instr List.empty), blocks := List.empty, val := (LLVMValue.var_ temp) }) {
                { instrs := new_instrs, blocks := new_blocks, val := _ } =>
                    CompileResult.ok ctx_t new_instrs (LLVMValue.var_ temp) new_blocks funcs globals,
            },
    }

/// `flatten_app_spine`'s own arg count is driven purely by the SOURCE
/// TERM's `Term.app` spine -- for an ordinary top-level def this always
/// matches the def's own REAL compiled arity (`collect_db_params`/
/// `build_arity_table`, both "count leading `Term.lam`s"), since both are
/// driven by the same source-level lambda chain. It does NOT match for a
/// def whose first param is `destructured` (`({ x, y } : T) (extra) :=
/// ...`, `lang/parser.mo`'s `lam_parsed_params_loop`): the desugared term
/// is only ONE leading `Term.lam` (the struct param) followed by a
/// `Literal.match_` whose case body holds the REST of the curried chain
/// as NESTED `Term.lam`s -- so the def's own compiled arity is 1
/// regardless of how many more params it logically has, while a call
/// site applying ALL of them (`use_it r_in 3`) still flattens to a
/// 2-arg spine. `combine_direct_call`'s blind `call @name(all_args)`
/// then emits an LLVM call with more args than `name`'s declared
/// signature -- confirmed via a minimal repro to silently return the
/// wrong (garbage-looking, boxed-closure-as-if-it-were-a-plain-i64)
/// value rather than fail to link, discovered chasing `elaborate_def_
/// with_scope`'s identically-shaped `({ name, typ, term := body, ... } :
/// Def) (scope) (locals)` once the `@body` unresolved-capture bug
/// (`lang/typecheck/infer.mo`'s `type_check_field_pattern_case`) was
/// fixed and self-compile progressed far enough to actually call it.
/// Splits the flattened args at the callee's REAL arity (when known and
/// smaller than the spine) -- the first `real_arity` go into one direct
/// call, matching `name`'s true declared signature; everything past that
/// applies one arg at a time (`apply_extra_args_one_by_one`) against the
/// direct call's own result, which -- per `lam_parsed_params_loop`'s own
/// desugaring -- is exactly a boxed closure expecting the NEXT curried
/// param, mirroring how `compile_call_head`'s "arity>0 def referenced as
/// a value" case already boxes a shim for the identical currying shape.
/// Falls through to the original unconditional behavior whenever arity
/// is unknown or already matches/exceeds the spine (the overwhelming
/// common case) -- this only changes behavior for genuine over-
/// application of an under-arity compiled function.
#[partial]
def combine_direct_call_arity_checked (ctx_a : CodegenCtx) (name : String) (arg_vals : List LLVMValue) (combined : List LLVMInstruction) (blocks : List LLVMBasicBlock) (funcs : List LLVMFunction) (globals : List LLVMGlobal) (last_val : LLVMValue) : CompileResult :=
    match ctx_lookup_arity ctx_a name {
        Option.some real_arity =>
            let supplied := List.length arg_vals in
            if I64.gt supplied real_arity then
                let direct_args := take_vals real_arity arg_vals in
                let extra_args := drop_vals real_arity arg_vals in
                match combine_direct_call ctx_a name direct_args combined blocks funcs globals last_val {
                    CompileResult.ok ctx_d instrs_d val_d blocks_d funcs_d globals_d =>
                        apply_extra_args_one_by_one ctx_d val_d extra_args instrs_d blocks_d funcs_d globals_d,
                }
            else if I64.lt supplied real_arity then
                // UNDER-application: a genuine partial application of a
                // direct top-level function reference (e.g. `load_scope_
                // entry ""`, passed as `load_dependency_entries`'s own
                // `loader` param by `lang/module.mo`'s since-deleted
                // `build_prelude_init_base`, later invoked via
                // `apply_closure1`). Previously
                // fell through to the `else` branch below unconditionally
                // -- `combine_direct_call` blindly emits `call @name(<all
                // supplied args>)` with FEWER arguments than `name`'s own
                // real declared LLVM signature. This is invalid IR (an
                // arg-count mismatch against the callee's own signature),
                // but this project's own `link_ir` step passes clang
                // `-disable-llvm-verifier`, so it links and runs anyway
                // -- the missing parameter register(s) inside `name` just
                // read whatever an EARLIER, unrelated call happened to
                // leave there, silently corrupting execution instead of
                // failing to compile. Confirmed as the real cause of a
                // live self-compile SIGSEGV inside `monad_get_tag`
                // (traced through `build_prelude_init_base` ->
                // `load_scope_entry ""` -> `module_path_to_file`: the
                // leftover register held a stale `List ModulePath`
                // instead of the missing `mp : ModulePath` argument) via
                // a minimal direct repro (a 2-arg def partially applied
                // to 1 arg and called through an intermediate function,
                // SIGSEGVs before this fix). Boxes a genuine closure
                // instead -- mirrors `compile_db_term_ir`'s own "arity>0
                // def referenced as a bare value" case (`Term.var`, ZERO
                // supplied args) and `build_closure_shim_func` just
                // above, generalized to `supplied > 0`: the already-
                // supplied args become the closure's own captures
                // (`build_set_env_instrs`, same as any other closure with
                // real captures), and its own declared arity is only the
                // REMAINING (`real_arity - supplied`) args still needed.
                combine_partial_apply ctx_a name arg_vals real_arity combined blocks funcs globals last_val
            else
                combine_direct_call ctx_a name arg_vals combined blocks funcs globals last_val,
        Option.none =>
            combine_direct_call ctx_a name arg_vals combined blocks funcs globals last_val,
    }

/// First `n` values, or the whole list if it has fewer than `n`.
#[partial]
def take_vals (n : I64) (xs : List LLVMValue) : List LLVMValue :=
    if I64.lt n 1 then List.empty
    else match xs {
        List.empty => List.empty,
        List.cons v rest => List.cons v (take_vals (n - 1) rest),
    }

/// Everything after the first `n` values.
#[partial]
def drop_vals (n : I64) (xs : List LLVMValue) : List LLVMValue :=
    if I64.lt n 1 then xs
    else match xs {
        List.empty => List.empty,
        List.cons _v rest => drop_vals (n - 1) rest,
    }

/// Applies each of `extra_args`, one at a time, to the running callee
/// value -- see `combine_direct_call_arity_checked`'s own doc comment.
/// Each step is a single-arg `combine_indirect_call` (its own trampoline
/// name is `apply_closure<List.length arg_vals>`, so passing exactly one
/// arg per step always picks `apply_closure1`, matching how each
/// remaining curried param was lifted as its OWN separate one-param
/// closure, never fused with its siblings).
#[partial]
def apply_extra_args_one_by_one (ctx : CodegenCtx) (callee_val : LLVMValue) (extra_args : List LLVMValue) (instrs : List LLVMInstruction) (blocks : List LLVMBasicBlock) (funcs : List LLVMFunction) (globals : List LLVMGlobal) : CompileResult :=
    match extra_args {
        List.empty => CompileResult.ok ctx instrs callee_val blocks funcs globals,
        List.cons arg rest =>
            let one_arg : List LLVMValue := List.cons arg List.empty in
            match combine_indirect_call ctx callee_val one_arg instrs blocks funcs globals callee_val {
                CompileResult.ok ctx2 instrs2 val2 blocks2 funcs2 globals2 =>
                    apply_extra_args_one_by_one ctx2 val2 rest instrs2 blocks2 funcs2 globals2,
            },
    }

/// Indirect calls -- through a `parm_`-shaped value (a function passed
/// in as an argument) or any other computed callee value (a struct/
/// dictionary field extraction, a local bound to a boxed function value,
/// ...) that isn't a statically-known global name -- go through a
/// fixed-arity `apply_closureN` runtime trampoline (`runtime.c`, N =
/// this call's own real arg count), keyed off the SAME boxed-closure
/// representation `Term.var`'s value-position case now produces for an
/// arity>0 global reference (`compile_db_term_ir`, `alloc_closure`) --
/// Phase 0 of plans/bootstrapping/self-hosted-compiler.md's
/// dictionary-passing plan. This is the "fuller closure-application
/// scheme" a previous version of this function's own doc comment called
/// for and deferred (it used to call a single-argument `apply_fun`
/// trampoline that was never actually defined in `runtime.c` -- always
/// broken, never reachable from any real call graph until now).
/// `callee_val` is `val_h` from `compile_general_db_call` -- the
/// compiled callee itself, passed as `apply_closureN`'s own first
/// argument (a previous version of this function ignored `val_h`
/// entirely and mis-called `apply_fun` with only the first ordinary
/// arg, never the callee -- confirmed broken by inspection, never
/// exercised). `last_val` -- see `combine_direct_call`'s own doc comment.
#[partial]
def combine_indirect_call (ctx_a : CodegenCtx) (callee_val : LLVMValue) (arg_vals : List LLVMValue) (combined : List LLVMInstruction) (blocks : List LLVMBasicBlock) (funcs : List LLVMFunction) (globals : List LLVMGlobal) (last_val : LLVMValue) : CompileResult :=
    let trampoline_name := String.concat "apply_closure" (I64.to_string (List.length arg_vals)) in
    match fresh_temp ctx_a {
        CtxStrPair.mk ctx_t temp =>
            let call_instr := LLVMInstruction.assign temp
                (LLVMValue.call trampoline_name LLVMType.i64_ (List.cons callee_val arg_vals) false) in
            match compose_seq ({ instrs := combined, blocks := blocks, val := last_val }) ({ instrs := (List.cons call_instr List.empty), blocks := List.empty, val := (LLVMValue.var_ temp) }) {
                { instrs := new_instrs, blocks := new_blocks, val := _ } =>
                    CompileResult.ok ctx_t new_instrs (LLVMValue.var_ temp) new_blocks funcs globals,
            },
    }

/// `blocks`/`funcs`/`globals`/`last_val` -- see `compile_native_app_db`'s
/// own doc comment: threaded through (no longer discarded), and
/// `last_val` lets the arithmetic instruction itself be correctly
/// spliced into a branching operand's own terminal block via
/// `compose_seq`, instead of blindly appended after it.
#[partial]
def emit_arith_instr (c : CodegenCtx) (op : NativeOp) (lhs : LLVMValue) (rhs : LLVMValue) (instrs : List LLVMInstruction) (blocks : List LLVMBasicBlock) (funcs : List LLVMFunction) (globals : List LLVMGlobal) (last_val : LLVMValue) : CompileResult :=
    match compile_native_val op lhs rhs {
        Option.none => emit_native_call2_instr c op lhs rhs instrs blocks funcs globals last_val,
        Option.some arith_val => emit_arith_value c arith_val instrs blocks funcs globals last_val,
    }

#[partial]
def emit_arith_value (c : CodegenCtx) (arith_val : LLVMValue) (instrs : List LLVMInstruction) (blocks : List LLVMBasicBlock) (funcs : List LLVMFunction) (globals : List LLVMGlobal) (last_val : LLVMValue) : CompileResult :=
    match fresh_temp c {
        CtxStrPair.mk new_ctx temp =>
            let arith_instr := LLVMInstruction.assign temp arith_val in
            match compose_seq ({ instrs := instrs, blocks := blocks, val := last_val }) ({ instrs := (List.cons arith_instr List.empty), blocks := List.empty, val := (LLVMValue.var_ temp) }) {
                { instrs := new_instrs, blocks := new_blocks, val := _ } =>
                    CompileResult.ok new_ctx new_instrs (LLVMValue.var_ temp) new_blocks funcs globals,
            },
    }

/// Non-arithmetic sibling of `emit_arith_instr` for `compile_native_app_db`
/// (see its own doc comment for why): `arg1_val`/`arg2_val` are the two
/// already-compiled operand values in call order (`arg1_val` first). No
/// 2-arg non-arithmetic op exists today -- the remaining IO ops are all
/// arity-1, handled by `compile_native_app_unary_db` -- so this is kept
/// generic rather than crashing.
#[partial]
def emit_native_call2_instr (c : CodegenCtx) (op : NativeOp) (arg1_val : LLVMValue) (arg2_val : LLVMValue) (instrs : List LLVMInstruction) (blocks : List LLVMBasicBlock) (funcs : List LLVMFunction) (globals : List LLVMGlobal) (last_val : LLVMValue) : CompileResult :=
    match fresh_temp c {
        CtxStrPair.mk new_ctx temp =>
            let fn_name := native_op_to_fn_name op in
            let call_val := LLVMValue.call fn_name LLVMType.i64_ (List.cons arg1_val (List.cons arg2_val List.empty)) false in
            let call_instr := LLVMInstruction.assign temp call_val in
            match compose_seq ({ instrs := instrs, blocks := blocks, val := last_val }) ({ instrs := (List.cons call_instr List.empty), blocks := List.empty, val := (LLVMValue.var_ temp) }) {
                { instrs := new_instrs, blocks := new_blocks, val := _ } =>
                    if needs_raw_io_wrap op then
                        wrap_raw_io_value_native_result new_ctx (LLVMValue.var_ temp) List.empty new_instrs new_blocks funcs globals (LLVMValue.var_ temp)
                    else
                        CompileResult.ok new_ctx new_instrs (LLVMValue.var_ temp) new_blocks funcs globals,
            },
    }

#[partial]
def extract_lit_from_val (val : LLVMValue) : Option I64 := match val {
    LLVMValue.int_ n => Option.some n,
    LLVMValue.int32_ n => Option.none,
    LLVMValue.bool_ b => Option.none,
    LLVMValue.void_val => Option.none,
    LLVMValue.var_ name => Option.none,
    LLVMValue.parm_ idx => Option.none,
    LLVMValue.typed v ty => Option.none,
    LLVMValue.global_ name => Option.none,
    LLVMValue.fn_ref name => Option.none,
    LLVMValue.call fn_name ret_ty args tail => Option.none,
    LLVMValue.add lhs rhs => Option.none,
    LLVMValue.sub lhs rhs => Option.none,
    LLVMValue.mul lhs rhs => Option.none,
    LLVMValue.sdiv lhs rhs => Option.none,
    LLVMValue.udiv lhs rhs => Option.none,
    LLVMValue.urem lhs rhs => Option.none,
    LLVMValue.srem lhs rhs => Option.none,
    LLVMValue.and_ lhs rhs => Option.none,
    LLVMValue.or_ lhs rhs => Option.none,
    LLVMValue.xor_ lhs rhs => Option.none,
    LLVMValue.shl_ lhs rhs => Option.none,
    LLVMValue.lshr_ lhs rhs => Option.none,
    LLVMValue.ashr lhs rhs => Option.none,
    LLVMValue.icmp_eq lhs rhs => Option.none,
    LLVMValue.icmp_ne lhs rhs => Option.none,
    LLVMValue.icmp_slt lhs rhs => Option.none,
    LLVMValue.icmp_sgt lhs rhs => Option.none,
    LLVMValue.icmp_ult lhs rhs => Option.none,
    LLVMValue.icmp_ugt lhs rhs => Option.none,
    LLVMValue.zext val from_ty to_ty => Option.none,
    LLVMValue.sext val from_ty to_ty => Option.none,
    LLVMValue.trunc val from_ty to_ty => Option.none,
    LLVMValue.ptrtoint val from_ty to_ty => Option.none,
    LLVMValue.inttoptr val from_ty to_ty => Option.none,
    LLVMValue.phi pairs => Option.none,
    LLVMValue.gep base indices => Option.none,
    LLVMValue.load _ty _pty ptr => Option.none,
    LLVMValue.bitcast val _from_ty _to_ty => Option.none,
    LLVMValue.alloc_closure entry arity env_size => Option.none,
    LLVMValue.alloc_constructor tag field_count => Option.none,
    LLVMValue.native_op op args => Option.none,
}

#[partial]
def append_blocks (a : List LLVMBasicBlock) (b : List LLVMBasicBlock) : List LLVMBasicBlock := match a {
    List.empty => b,
    List.cons hd tl => List.cons hd (append_blocks tl b),
}

#[partial]
def param_name_db (p : Checked.Param) : Identifier := match p {
    Checked.Param.mk name typ_ mult default _attrs => name,
}

pub struct DefResult {
    ctx : CodegenCtx,
    funcs : List LLVMFunction,
    globals : List LLVMGlobal,
    externs : List ExternInfo,
}

/// Per-def FFI descriptor for `#[extern "c" ...]` defs. `ext_link_name`
/// is the symbol name to call/declare (defaults to the def's own
/// unqualified base name when no `link_name := "..."` override was
/// given); `ext_param_tys`/`ext_ret_ty` are the true ABI types (NOT the
/// uniform boxed-i64 convention every other def uses) — Phase 5 wrapper
/// emits `declare <ret> @<link>(<param tys>);` and a wrapper
/// `define <ret> @<def>(<param tys>) { ... call <ret> @<link>(<args>) ... ret <ret> }`.
///
/// Deliberately carries NO library name. Which C symbol this def binds to
/// is a property of the declaration; which libraries the linker is handed
/// is a property of the PACKAGE, and lives in `mote.toml`'s `[link] libs`
/// (`lang.module`'s `collect_link_libs`).
struct ExternInfo {
    ext_link_name : String,
    ext_param_tys : List LLVMType,
    ext_ret_ty : LLVMType,
    /// Whether the def's declared return type is `RawIO A`. The C call
    /// returns A's raw word; the wrapper boxes it as `RawIO.io` (via
    /// `monad_io_pure`) so the value composes with `IO.mk` exactly like
    /// a `RawIO`-returning native. False for a pure extern, whose wrapper
    /// returns the raw word unchanged.
    ext_wrap_raw_io : Bool,
    /// Whether the def's declared return type is `Bool` (possibly under
    /// `RawIO`). C's `bool` is a genuine `i1`; Monad's `Bool` is a
    /// heap-allocated tagged constructor. Widening the `i1` to a raw word
    /// is NOT a `Bool` -- the value carries no constructor header, so the
    /// first `match`/`if` on it calls `monad_get_tag` on an address that
    /// is the integer 0 or 1 and segfaults. See
    /// `compile_extern_def_wrapper_ir` for the materialization.
    ext_ret_is_bool : Bool,
    /// `#[extern "c" {buf_params := "payload"}]`. When true, a `Buf E` /
    /// `ByteBuf` parameter crosses as its payload address
    /// (`monad_buf_data_ptr` / `monad_bytebuf_ptr`); when false (the
    /// default) it crosses as the opaque handle word, which is what the
    /// existing `motes/web_wasm` C wrappers expect -- they validate the
    /// buffer's tag/kind/length before handing the payload to JS. Opt-in
    /// precisely so this change does not silently re-type those.
    ext_buf_payload : Bool,
}

/// Maps each `#[extern "c" ...]` def's `llvm_name` to its wrapper's
/// distinct LLVM function name (`monad_extern_<llvm_name>`) -- see
/// `CodegenCtx.extern_wrappers`'s own doc comment for why the wrapper
/// must not share the def's name. `extern_attr_info` (the same check
/// `compile_db_def_ir` uses to dispatch an extern def) decides
/// membership; non-extern defs are simply absent from the table.
#[partial]
def build_extern_wrapper_table (defs : List Checked.Def) : HashMap String String := build_extern_wrapper_table_go defs str_map_empty

#[partial]
def build_extern_wrapper_table_go (defs : List Checked.Def) (acc : HashMap String String) : HashMap String String := match defs {
    List.empty => acc,
    List.cons d rest =>
        match d {
            Checked.Def.mk {name, typ := _typ, term := term_, constraints := _constraints, attrs := _attrs, vis := _vis, ..} =>
                let llvm_name := def_symbol_name name in
                let params := collect_db_params term_ in
                match extern_attr_info d params {
                    Option.some _ => build_extern_wrapper_table_go rest (str_map_insert llvm_name (String.concat "monad_extern_" llvm_name) acc),
                    Option.none => build_extern_wrapper_table_go rest acc,
                },
        },
}

#[partial]
def build_llvm_params_db (params : List Checked.Param) : List ParamPair :=
    build_llvm_params_from_db params 0

/// Parses a `#[extern "c" ...]` attribute (if `attrs` contains one) into
/// an `ExternInfo`. Returns `Option.none` for any def lacking the
/// attribute — `compile_db_def_ir`'s own dispatch treats that as "not an
/// extern, fall through to ordinary body/native compilation". The first
/// positional `AttrArg.str "c"` confirms the ABI is C (rather than, e.g.,
/// a future `#[extern "rust"]`); without it we reject the def even if
/// the attribute name matches.
#[partial]
def extern_attr_info (def_ : Checked.Def) (params : List Checked.Param) : Option ExternInfo :=
    match def_ {
        Checked.Def.mk {name, typ, term := _term, constraints := _constraints, attrs, vis := _vis, ..} => build_extern_info name typ params attrs,
    }

/// Splits `extern_attr_info` into a separate top-level def so the
/// `Option.some x => if ... then ... else ...` nested-in-match-arm
/// shape is parseable (the self-hosted parser disallows an `if-then-
/// else` whose `then` branch opens a multi-line `let` sequence directly
/// inside an `Option.some` arm body).
#[partial]
def build_extern_info (name : NamePath) (typ : Term) (params : List Checked.Param) (attrs : List Attribute) : Option ExternInfo :=
    match find_attr_args "extern" attrs {
        Option.none => Option.none,
        Option.some ext_args => build_extern_info_some name typ params ext_args,
    }

#[partial]
def build_extern_info_some (name : NamePath) (typ : Term) (params : List Checked.Param) (ext_args : List AttrArg) : Option ExternInfo :=
    // The positional `AttrArg.str "c"` is what confirms the ABI is
    // really C rather than, e.g., a future `#[extern "rust"]` — see
    // `extern_attr_info`'s own doc comment. Any other `AttrArg` shape is
    // not the ABI marker.
    let is_c_abi := List.any (fn (a : AttrArg) => match a { AttrArg.str v => String.beq v "c", _ => false }) ext_args in
    match is_c_abi {
        true =>
            let link_name := extern_link_name_from_args ext_args name in
            let buf_payload := extern_buf_payload_from_args ext_args in
            let param_tys := param_llvm_types buf_payload params in
            let ret_ty := return_llvm_type typ in
            let wrap_raw_io := return_is_raw_io typ in
            let ret_is_bool := return_is_bool typ in
            Option.some (ExternInfo.mk link_name param_tys ret_ty wrap_raw_io ret_is_bool buf_payload),
        false => Option.none,
    }

/// Helper for `extern_attr_info`: extracts the C-link symbol name from
/// an `#[extern "c" ...]` attribute's args. Returns the explicit
/// `link_name := "..."` value if present, else falls back to the last
/// segment of the def's own name — with `unqualify_def_name` applied to
/// it, which is what makes that fallback name the C symbol rather than
/// the Monad one: by the time codegen runs, `qualify_modules` has
/// rewritten every def's name to `qualified_def_name modpath n` =
/// `bare_modpath "<modpath>::<n>"`. Note `bare_modpath`: the result is a
/// SINGLE segment whose text happens to contain `"::"`, so
/// `last_segment_of_name_path` hands back the whole `"ffi_example::sin"`
/// and the program failed to link with `undefined reference to
/// 'ffi_example::sin'`. A name that was never qualified comes back
/// whole, which is what the direct `compile_db_decls_ir` callers that
/// skip qualification need.
///
/// `unqualify_def_name` splits on the FIRST `"::"` rather than the last,
/// which is the same split here: a def name never carries more than one
/// (module paths render with `.`, so `qualified_def_name_str` is the
/// only thing that introduces `"::"` at all).
#[partial]
def extern_link_name_from_args (ext_args : List AttrArg) (fallback_np : NamePath) : String :=
    match find_named_arg "link_name" ext_args {
        Option.some n => n,
        Option.none => unqualify_def_name (last_segment_of_name_path fallback_np),
    }

/// `#[extern "c" {buf_params := "payload"}]`: whether a `Buf E` / `ByteBuf`
/// parameter crosses as its payload address. Off by default -- a bare
/// buffer parameter keeps the handle word, which is the pre-existing
/// behaviour `motes/web_wasm`'s C wrappers depend on.
#[partial]
def extern_buf_payload_from_args (ext_args : List AttrArg) : Bool :=
    match find_named_arg "buf_params" ext_args {
        Option.some v => String.beq v "payload",
        Option.none => false,
    }

/// Extracts the LAST identifier from a (possibly qualified) decl name
/// — used to strip `ffi_example.libc.` off `ffi_example.libc.puts` when
/// no explicit `link_name := "..."` override was given. A `NamePath`,
/// not a `ModulePath`: this is the name half (`Def.name`), not the file
/// path a `use ... ::` names.
#[partial]
def last_segment_of_name_path (np : NamePath) : String := match np {
    NamePath.mk ids => last_segment_of_id_list ids,
}

#[partial]
def last_segment_of_id_list (ids : List Identifier) : String := match ids {
    List.empty => "",
    List.cons hd rest =>
        match rest {
            List.empty => match hd { Identifier.id s => s },
            List.cons _ _ => last_segment_of_id_list rest,
        },
}

/// The head type constructor of `t`, ignoring `Term.ctx` wrappers and
/// application: `Buf U8` and `Buf E` both head `Buf`; `ByteBuf` heads
/// `ByteBuf`. Written with `term_peel` at each step for the reason
/// `term_to_llvm_type` is -- a shape probe that misses a `ctx` wrapper
/// silently stops matching.
#[partial]
def term_head_named (t : Term) (want : String) : Bool := match term_peel t {
    Term.var _idx dbg =>
        match dbg {
            DebugName.named id => String.beq (show_identifier id) want,
            DebugName.unnamed => false,
        },
    Term.app fun_ _arg => term_head_named fun_ want,
    _ => false,
}

/// The runtime symbol that yields one `#[extern "c"]` parameter's PAYLOAD
/// address, or `""` when the parameter is not a buffer. A `Buf E` crosses
/// as `monad_buf_data_ptr` and a `ByteBuf` as `monad_bytebuf_ptr` -- both
/// already declared by `runtime_declarations`, so an extern that passes a
/// buffer needs no new runtime symbol. The wrapper calls the symbol and
/// `inttoptr`s the result (`extern_buffer_arg`), exactly as the kernel stub
/// does for a `memref` argument, so a C function receives the bytes with no
/// `Ptr` for the buffer in sight.
#[partial]
def extern_param_extract (buf_payload : Bool) (p : Checked.Param) : String :=
    if Bool.not buf_payload then "" else extern_param_extract_buffer p

#[partial]
def extern_param_extract_buffer (p : Checked.Param) : String :=
    let t := param_type_ p in
    if term_head_named t "Buf" then "monad_buf_data_ptr"
    else if term_head_named t "ByteBuf" then "monad_bytebuf_ptr"
    else ""

#[partial]
def extern_param_extracts (buf_payload : Bool) (params : List Checked.Param) : List String := match params {
    List.empty => List.empty,
    List.cons p rest => List.cons (extern_param_extract buf_payload p) (extern_param_extracts buf_payload rest),
}

/// `Option`-less nth for `List String`, defaulting to `""` (matching
/// `nth_llvm_type`'s i64 fallback for a malformed signature).
#[partial]
def nth_extract (xs : List String) (idx : I64) : String :=
    match xs {
        List.empty => "",
        List.cons hd tl => if I64.beq idx 0 then hd else nth_extract tl (idx - 1),
    }

/// Maps a `Checked.Param`'s own declared `type_` Term to its LLVMType at the FFI
/// boundary — `String` → `i8*` (matches runtime.c's existing raw-`char*`
/// convention; no boxing wrapper required), `I32` → `i32`, `F64` →
/// `double`/`f64_`, anything else (including `I64`) → `i64` (the uniform
/// boxed-i64 calling convention every non-extern def uses too). A buffer
/// parameter is `i8*` because its payload address is what crosses the
/// boundary (`extern_param_extract`). `TypeName` lookup: a `Term.var` whose
/// `DebugName.named` carries the type name.
#[partial]
def extern_param_llvm_type (buf_payload : Bool) (p : Checked.Param) : LLVMType :=
    if String.is_empty (extern_param_extract buf_payload p)
    then term_to_llvm_type (param_type_ p)
    else LLVMType.ptr LLVMType.i8_

#[partial]
def param_llvm_types (buf_payload : Bool) (params : List Checked.Param) : List LLVMType := match params {
    List.empty => List.empty,
    List.cons p rest => List.cons (extern_param_llvm_type buf_payload p) (param_llvm_types buf_payload rest),
}

#[partial]
def param_type_ (p : Checked.Param) : Term := match p {
    Checked.Param.mk _name type_ _mult _default _attrs => type_,
}

/// `term_peel` at the entry: since every term carries a `Term.ctx`
/// source-location wrapper on every path (`lang/src/module.mo`'s
/// `parse_all_decls`), a raw shape match here sees `Term.ctx` and falls
/// through to the `i64` default. That is how an `F64` extern came out
/// declared `i64`.
#[partial]
def term_to_llvm_type (t : Term) : LLVMType := match term_peel t {
    Term.var _idx dbg =>
        match dbg {
            DebugName.named id =>
                let s := show_identifier id in
                if String.beq s "String" then LLVMType.ptr LLVMType.i8_
                else if String.beq s "Ptr" then LLVMType.ptr LLVMType.i8_
                else if String.beq s "I32" then LLVMType.i32_
                else if String.beq s "F32" then LLVMType.f32_
                else if String.beq s "F64" then LLVMType.f64_
                else if String.beq s "I8" then LLVMType.i8_
                else if String.beq s "Bool" then LLVMType.i1_
                else LLVMType.i64_,
            DebugName.unnamed => LLVMType.i64_,
        },
    // `RawIO A` is the type a SIDE-EFFECTING extern is declared with; the
    // C function still returns A's raw word (the wrapper boxes it, see
    // `compile_extern_def_wrapper_ir`), so the true ABI type is A's --
    // without this, `RawIO I32` fell through to `i64` and the wrapper
    // dropped the `sext i32` that makes a negative C int negative.
    Term.app fun_ arg =>
        if term_head_is_raw_io fun_
        then term_to_llvm_type arg
        else term_to_llvm_type fun_,
    _ => LLVMType.i64_,
}

/// Whether `t`'s head is literally named `RawIO` -- reads the payload type
/// out of a `RawIO A` extern return, and decides whether the generated
/// wrapper must allocate the `RawIO.io` box.
#[partial]
def term_head_is_raw_io (t : Term) : Bool := match term_peel t {
    Term.app fun_ _arg => term_head_is_raw_io fun_,
    Term.var _idx dbg =>
        match dbg {
            DebugName.named id => String.beq (show_identifier id) "RawIO",
            DebugName.unnamed => false,
        },
    _ => false,
}

/// Whether a def's declared return type is `RawIO A`. Mirrors
/// `return_llvm_type`'s binder walk: `typ` is the full pi chain, so an
/// explicit parameter binder is stepped past to reach the return type.
#[partial]
def return_is_raw_io (typ : Term) : Bool := match term_peel typ {
    // EVERY `pi` binder is a parameter, implicit or not, so the return type
    // is what lies past all of them. The old `binder_is_explicit` test read
    // the whole quantifier on an implicit binder, where the head is `pi`,
    // not `RawIO` -- so a generic extern (`{A : Type} ... : RawIO A`, the
    // shape `web_wasm.Keep` needs to pass a `Ref` through an opaque slot)
    // silently lost its `monad_io_pure` box and broke the caller's IO chain.
    Term.pi _b _arg body => return_is_raw_io body,
    _ => term_head_is_raw_io typ,
}

/// Whether `typ`'s return type (past every `pi` binder, and past a
/// `RawIO` head) is literally named `Bool`. Reads the same shapes
/// `return_is_raw_io` and `term_to_llvm_type` do, and for the same
/// reason: a `RawIO Bool` returns the payload's `i1`, so the flag has to
/// be found under the `RawIO` application rather than on its head.
///
/// This is not a cosmetic distinction. `term_to_llvm_type` maps `Bool`
/// to `i1` -- correct for the C ABI, since C's `bool` is one bit -- but
/// the wrapper's job is to produce a MONAD value, and a Monad `Bool` is a
/// heap-allocated constructor with a tag header. Widening the `i1` to an
/// `i64` word (what `emit_extern_return_cast`'s `i1_` arm does) yields a
/// word holding 0 or 1, which every consumer reads as a POINTER to a
/// constructor. Confirmed live building the `sdl3` binding:
/// `SDL_Init : U32 -> RawIO Bool` compiled to
/// `%t1 = zext i1 %t0 to i64; %t2 = call i64 @monad_io_pure(i64 %t1)`,
/// and the first `Show.show` on the result segfaulted inside
/// `monad_get_tag` reading address `0x1`.
#[partial]
def return_is_bool (typ : Term) : Bool := match term_peel typ {
    Term.pi _b _arg body => return_is_bool body,
    Term.app fun_ arg =>
        if term_head_is_raw_io fun_
        then term_is_bool_named arg
        else return_is_bool fun_,
    _ => term_is_bool_named typ,
}

/// Whether `t`'s head is literally the type name `Bool` -- the one
/// spelling `term_to_llvm_type` keys its `i1_` arm on.
#[partial]
def term_is_bool_named (t : Term) : Bool := match term_peel t {
    Term.var _idx dbg =>
        match dbg {
            DebugName.named id => String.beq (show_identifier id) "Bool",
            DebugName.unnamed => false,
        },
    _ => false,
}

/// Maps the def's own declared return `typ` to its LLVMType at the FFI
/// boundary. For a `Unit`-typed extern (rare — typically externs return
/// `I64` or `F64`), falls back to `i64` rather than emitting a literal
/// `void` (LLVM's `void` is a real IR type but the backend's `i64`-returning
/// wrapper convention needs `void` callers explicitly handle the absence
/// of a return value, which is a separate, larger fix). One in-tree
/// counterexample is `IO` — and externs are never `IO`-typed: a
/// side-effecting extern is declared `RawIO A`, whose payload type
/// `term_to_llvm_type` unwraps (the wrapper adds the `RawIO.io` box).
///
/// The def's `typ` field is the FULL pi type (`Term.pi` per param, e.g.
/// `(x : F64) -> F64`), not the bare return expression — peel the pi
/// chain to reach the actual return type. Without this, `sin : F64 ->
/// F64` would map to `i64` (the `_ =>` fallback in `term_to_llvm_type`)
/// and emit `declare i64 @sin(double)` / `call i64 @sin(...)`.
///
/// `term_peel` before the pi match, for the same reason
/// `term_to_llvm_type` needs it: a located `Term.ctx(Term.pi ...)` is
/// not a `Term.pi`, so the chain would never be peeled at all.
#[partial]
def return_llvm_type (typ : Term) : LLVMType := match term_peel typ {
    // Guarded (R2b). The decls this runs over are
    // `elaborate_module_decls_best_effort`'s output, so a polymorphic
    // def's `typ` really is quantifier-headed and this arm really does
    // see one. Before the fold such a `typ` fell to the catch-all and
    // the def's return type was read off the whole quantifier, i.e. the
    // `_ =>` fallback in `term_to_llvm_type`. Merged verbatim it would
    // instead peel the quantifier and read the body's return type --
    // more correct, but a codegen change, and not one R2b is making.
    Term.pi b _ body => if binder_is_explicit b then return_llvm_type body else term_to_llvm_type typ,
    _ => term_to_llvm_type typ,
}

#[partial]
def build_llvm_params_from_db (params : List Checked.Param) (idx : I64) : List ParamPair := match params {
    List.empty => List.empty,
    List.cons p rest =>
        let pp := ParamPair.mk (String.concat "p" (I64.to_string idx)) LLVMType.i64_ in
        List.cons pp (build_llvm_params_from_db rest (idx + 1)),
}

/// Whether `t`'s head (after peeling any `Term.app` spine, matching
/// `lang/typecheck/infer.mo`'s own `type_head_name` convention) is
/// literally named `IO` — i.e. `t` is (an application of) the `IO`
/// type, e.g. `IO I64`.
///
/// `t` here is a `Def`'s FULL `typ` field, not just the bare
/// return-type expression after `:` — `lang/parser.mo`'s
/// `build_param_pi_chain` (its own doc comment explains why) folds
/// every param's type into `typ` as a `Term.pi` chain, so
/// `def main (args : List String) : IO I64 := ...` has `typ` shaped
/// `Term.pi <List String> (IO I64 application)`, `Term.pi`-headed, not
/// `Term.app`/`Term.var`-headed. Strip those leading binders first
/// (`strip_all_leading_binders`, `lang.scope` — the same helper
/// `full_return_carrier`/`resolve_class_calls_decls_go` already use for
/// this exact "get a def's return-type carrier out of a full
/// param-including typ" problem) or this silently returns `false` for
/// any `main` with an explicit parameter, i.e. every realistic Monad
/// `main` — confirmed as a real, previously-undiagnosed bug: with this
/// check wrongly `false`, `main`'s returned `IO.mk (RawIO.io ...)` pointer never gets
/// unwrapped (see `unwrap_io_return_blocks` below), so the raw boxed
/// pointer reaches the C runtime's plain-`int` `main()` and the process
/// exits a garbage code with no output at all.
#[partial]
pub def emit_type_head_is_io (t : Term) : Bool :=
    emit_type_head_is_io_go (strip_all_leading_binders t)

#[partial]
def emit_type_head_is_io_go (t : Term) : Bool := match t {
    Term.var _idx dbg => match dbg {
        DebugName.named id_ => String.beq (symbol_identifier id_) "IO",
        DebugName.unnamed => false,
    },
    Term.app f _arg => emit_type_head_is_io_go f,
    _ => false,
}

/// Is this def's declared return type `IO Unit`?
///
/// `unwrap_io_return_blocks` reads the `IO.mk` box's field 0 (the `RawIO.io`
/// value), then that box's field 0 (the payload), and returns it,
/// which is right for an `IO I64` and wrong for an `IO Unit`: `Unit` is its
/// own 0-field allocation (`alloc_constructor 0 0`, below), so the pointer
/// to it became the process's exit code -- 144 here, 96 in another devenv,
/// never 0. Since `main : IO Unit` is what nearly every program declares,
/// that made a successful exit unreliable for the common case
/// (`plans/implementations/2026-10-04-main-unit-return-exits-garbage-code.md`).
#[partial]
pub def emit_type_is_io_unit (t : Term) : Bool :=
    emit_type_is_io_unit_go (strip_all_leading_binders t)

#[partial]
def emit_type_is_io_unit_go (t : Term) : Bool := match t {
    Term.app f arg => emit_type_head_is_io_go f && emit_term_head_name_is arg "Unit",
    _ => false,
}

#[partial]
def emit_term_head_name_is (t : Term) (wanted : String) : Bool := match t {
    Term.var _idx dbg => match dbg {
        DebugName.named id_ => String.beq (symbol_identifier id_) wanted,
        DebugName.unnamed => false,
    },
    Term.app f _arg => emit_term_head_name_is f wanted,
    Term.ctx _loc inner => emit_term_head_name_is inner wanted,
    _ => false,
}

/// `ret 0` in every block that ends in a bare `ret`, for an `IO Unit`
/// `main`. The sibling of `unwrap_io_return_blocks`, and the alternative to
/// it rather than an addition: there is no payload worth reading here, only
/// a `Unit` pointer nobody can use as an exit code. The effects already
/// happened -- the value being discarded is the result of evaluating them,
/// not the evaluation.
#[partial]
def zero_return_blocks (blocks : List LLVMBasicBlock) : List LLVMBasicBlock := match blocks {
    List.empty => List.empty,
    List.cons b rest =>
        match b {
            LLVMBasicBlock.mk label instrs =>
                List.cons (LLVMBasicBlock.mk label (zero_return_instrs instrs)) (zero_return_blocks rest),
        },
}

#[partial]
def zero_return_instrs (instrs : List LLVMInstruction) : List LLVMInstruction := match instrs {
    List.empty => List.empty,
    List.cons i rest =>
        match rest {
            List.empty =>
                match i {
                    LLVMInstruction.ret _v => List.cons (LLVMInstruction.ret (LLVMValue.int_ 0)) List.empty,
                    _ => List.cons i List.empty,
                },
            List.cons _ _ => List.cons i (zero_return_instrs rest),
        },
}

/// Fixes a genuine, previously-undiagnosed native-codegen bug: a `main`
/// declared `IO _` (e.g. `def main : IO I64 := IO.pure 5`) used to have
/// its RAW returned pointer (a boxed `IO.mk (RawIO.io _)` constructor VALUE
/// from `init/io.mo`) returned straight to the C
/// runtime's `int main() { return (int)main_monad(args); }`, which
/// casts it directly to `int` with no unwrapping at all — the process's
/// actual exit code ends up being whatever the low byte of a heap
/// pointer happens to be, not the `I64` the program's own source
/// intended. Confirmed fixed end-to-end (real `compile` + run, not just
/// IR-text inspection): `def main : IO I64 := IO.pure 5` now genuinely
/// exits 5.
///
/// Fixed here, not in `runtime.c`: the C runtime has no way to tell a
/// raw returned `i64` apart from a boxed pointer (this runtime doesn't
/// tag scalars vs. pointers) — only codegen still has the STATIC type
/// (`typ`, this Def's own declared return type) needed to know which
/// case applies, and only for `main` specifically (an ordinary function
/// returning `IO T` to another Monad function is fine exactly as
/// compiled today — `IO`'s own `bind`/`pure` instance already knows how
/// to unwrap it; it's specifically the boundary into the plain-`int`
/// C `main` that needs this).
///
/// **Does NOT fix `{ ... }` do-notation bodies** — `def main : IO I64 {
/// return 5 }` (do-block sugar, as opposed to an ordinary expression)
/// is a SEPARATE, deeper, still-open gap: do-notation doesn't compile
/// its actual value to real IR at all, falling through to a meaningless
/// zero-field placeholder constructor regardless of this fix (confirmed
/// via the same real compile+run: exits 0, not 5, because `main`'s
/// whole body silently became `alloc_constructor(tag=0, fields=0)`
/// rather than anything derived from `return 5`). This is exactly the
/// pre-existing gap `codegen/test_driver.mo`'s own doc comment
/// already flags ("do-notation/IO-typed main was apparently never
/// exercised through the compile-then-run path... worth its own future
/// investigation, but out of scope to fix generally here") — this fix
/// addresses the pointer-cast half of that comment's original garbled-
/// exit-code symptom, not the do-notation-codegen half.
///
/// Rewrites EVERY block that ends in a bare `ret v` (a function's body
/// can compile to several such blocks — one per branch of a top-level
/// `if`/`match`, see `compile_db_if_ir`/`compile_case_arms_ir` — not just
/// one) to first call the runtime's own `monad_get_field(v, 0)` (field
/// 0 of the 1-field `RawIO.io` constructor (inner of `IO.mk`) is its payload) and return THAT
/// instead of the raw constructor pointer.
#[partial]
def unwrap_io_return_blocks (blocks : List LLVMBasicBlock) (idx : I64) : List LLVMBasicBlock := match blocks {
    List.empty => List.empty,
    List.cons b rest =>
        match b {
            LLVMBasicBlock.mk label instrs =>
                let temp_name := String.concat "__io_unwrap" (I64.to_string idx) in
                let new_instrs := unwrap_io_return_instrs instrs temp_name in
                List.cons (LLVMBasicBlock.mk label new_instrs) (unwrap_io_return_blocks rest (I64.add idx 1)),
        },
}

/// Rewrites the LAST instruction in `instrs`, only if it's a bare
/// `LLVMInstruction.ret v` — every other instruction (and any block
/// that ends in `jump`/`branch` instead of `ret`, i.e. isn't itself a
/// return point) passes through unchanged.
#[partial]
def unwrap_io_return_instrs (instrs : List LLVMInstruction) (temp_name : String) : List LLVMInstruction := match instrs {
    List.empty => List.empty,
    List.cons i rest =>
        match rest {
            List.empty =>
                match i {
                    LLVMInstruction.ret v =>
                        // Two-layer unwrap: IO.mk (RawIO.io payload) →
                        // field 0 gives RawIO.io payload →
                        // field 0 of THAT gives the actual I64 payload.
                        let outer_args := List.cons v (List.cons (LLVMValue.int_ 0) List.empty) in
                        let outer_call := LLVMValue.call "monad_get_field" LLVMType.i64_ outer_args false in
                        let outer_assign := LLVMInstruction.assign (String.concat temp_name "_outer") outer_call in
                        let inner_args := List.cons (LLVMValue.var_ (String.concat temp_name "_outer")) (List.cons (LLVMValue.int_ 0) List.empty) in
                        let inner_call := LLVMValue.call "monad_get_field" LLVMType.i64_ inner_args false in
                        let inner_assign := LLVMInstruction.assign temp_name inner_call in
                        List.cons outer_assign (List.cons inner_assign (List.cons (LLVMInstruction.ret (LLVMValue.var_ temp_name)) List.empty)),
                    _ => List.cons i List.empty,
                },
            List.cons _ _ => List.cons i (unwrap_io_return_instrs rest temp_name),
        },
}

// ─── Self-recursive tail-call → loop rewrite (native stack-overflow
// safety) ───────────────────────────────────────────────────────────
//
// Monad's LLVM codegen had NO tail-call optimization at all: every call
// this backend emits (`combine_direct_call`/`combine_indirect_call`, ~34
// call-construction sites total) is an ordinary, non-tail LLVM `call`,
// even when the call is a function calling ITSELF as the literal last
// thing it does on some path (`remove_quotes_loop`, `replace_dots_loop`,
// `check_contains`, `build_arity_table_go`, ... -- every `*_loop`/`*_go`
// helper in this self-hosted compiler's own source). `ir.mo`'s
// `LLVMValue.call`'s own `tail : Bool` field already exists and `show_
// call` already renders it, but every call site hardwires it `false` --
// nothing anywhere detected tail position or self-recursion. The
// interpreted (Rust-host) execution path never hit this (`core_eval.rs`'s
// `eval()` is its own explicit trampoline, a `loop` over owned state, for
// exactly this reason), so it went undetected through this project's
// entire "0 errors"/"1368/1368"/"124/124" standard verification bar --
// only once the self-hosted compiler was compiled (not interpreted) and
// the resulting NATIVE binary actually ran deep enough to exercise one of
// these loops (once per character/def across this compiler's own ~50k-
// line source) did it manifest, as a native stack overflow (a SIGSEGV
// inside whatever ordinary function happened to be called next, once the
// C stack was exhausted -- `remove_quotes_loop` itself has a documented
// prior real repro of exactly this crash class, from an unrelated bug at
// the time). See plans/implementations/2026-08-31-self-tail-call-loop-
// rewrite.md for the full design writeup this implements.
//
// Fix (Lean-style, not relying on LLVM's own tail-call codegen or any
// `opt` pass -- this project's `llc` invocation runs neither): detect,
// per compiled `Def`, every call that is (a) a DIRECT, SATURATED
// (matching arity) call to that SAME Def's own compiled LLVM function
// name, and (b) in true tail position -- i.e. its result IS the value
// that ends up in the function's own terminal `ret`, possibly reached
// through a chain of `phi`s (a match/if's own merge). Rewrite each such
// call site into: update the function's own loop-carried "current
// parameter values" (materialized as fresh SSA vars fed by a `phi` at a
// new loop-header block, since LLVM function arguments are immutable
// single registers -- they can't be reassigned across a back-edge) and
// `br` back to that header, instead of making a real `call`. This runs as
// a POST-PASS over a Def's fully-composed block list, strictly after all
// of `compose_seq`/`splice_into_terminal_block`/`build_merge_result`/
// `retarget_terminal_ret`'s own work is done -- no interleaving with that
// machinery, so this can't affect (or be affected by) any of it.
//
// Deliberately SELF-recursion only (confirmed with the user before
// implementing): mutual tail recursion would need real LLVM
// `musttail` calls instead, which require the call to be immediately
// adjacent to its own `ret` -- incompatible with how this codebase's
// match/if compilation works today (a call's result always flows through
// a `phi`+merge, never a bare `ret <call>`). That's a materially riskier,
// separate follow-on, not implemented here -- code that used to rely on
// mutual tail loops (the parser's old `take_while_loop`/`take_while_check`
// pair, which blew the 8MB stack at ~11K input chars in compiled
// binaries) has instead been RESTRUCTURED to self-recursion
// (`lang/parser/combinators.mo`), which this pass handles.

// ─── Part 1: detection ──────────────────────────────────────────────

// ─── Part 2: rewrite ────────────────────────────────────────────────

/// A thin wrapper def: calls the native's own runtime function with
/// every one of `params` (positionally, `%p0`/`%p1`/... -- same naming
/// `build_llvm_params_db` already gives the function's own parameters),
/// then wraps its raw result per `kind` (see `NativeWrapKind`'s own doc
/// comment) before returning it.
#[partial]
def compile_native_def_wrapper_ir (c : CodegenCtx) (fn_name : String) (llvm_params : List ParamPair) (kind : NativeWrapKind) (params : List Checked.Param) : DefResult :=
    match kind {
        NativeWrapKind.passthrough rt_fn_name =>
            match fresh_temp c {
                CtxStrPair.mk ctx_t temp =>
                    let call_val := LLVMValue.call rt_fn_name LLVMType.i64_ (parm_values_for params) false in
                    let assign_instr := LLVMInstruction.assign temp call_val in
                    let entry_instrs := List.cons assign_instr (List.cons (LLVMInstruction.ret (LLVMValue.var_ temp)) List.empty) in
                    let entry_block := LLVMBasicBlock.mk "entry" entry_instrs in
                    let native_func := LLVMFunction.mk fn_name llvm_params LLVMType.i64_ (List.cons entry_block List.empty) Option.none in
                    { ctx := ctx_t, funcs := (List.cons native_func List.empty), globals := List.empty, externs := List.empty }
            },
        NativeWrapKind.bool_result rt_fn_name =>
            match fresh_temp c {
                CtxStrPair.mk ctx1 raw_temp =>
                    match fresh_temp ctx1 {
                        CtxStrPair.mk ctx2 tag_temp =>
                            match fresh_temp ctx2 {
                                CtxStrPair.mk ctx3 con_temp =>
                                    let call_val := LLVMValue.call rt_fn_name LLVMType.i64_ (parm_values_for params) false in
                                    let raw_instr := LLVMInstruction.assign raw_temp call_val in
                                    // Bool.true/Bool.false are tags 1/2
                                    // (`constructor_tag`); raw_result is
                                    // 0 (false) or 1 (true) -- `2 -
                                    // raw_result` maps 1->1 (true),
                                    // 0->2 (false), avoiding a branch.
                                    let tag_val := LLVMValue.sub (LLVMValue.int_ 2) (LLVMValue.var_ raw_temp) in
                                    let tag_instr := LLVMInstruction.assign tag_temp tag_val in
                                    let con_val := LLVMValue.call "alloc_constructor" LLVMType.i64_ (List.cons (LLVMValue.var_ tag_temp) (List.cons (LLVMValue.int_ 0) List.empty)) false in
                                    let con_instr := LLVMInstruction.assign con_temp con_val in
                                    let entry_instrs := List.cons raw_instr (List.cons tag_instr (List.cons con_instr (List.cons (LLVMInstruction.ret (LLVMValue.var_ con_temp)) List.empty))) in
                                    let entry_block := LLVMBasicBlock.mk "entry" entry_instrs in
                                    let native_func := LLVMFunction.mk fn_name llvm_params LLVMType.i64_ (List.cons entry_block List.empty) Option.none in
                                    { ctx := ctx3, funcs := (List.cons native_func List.empty), globals := List.empty, externs := List.empty }
                            },
                    },
            },
        NativeWrapKind.raw_io_passthrough rt_fn_name =>
            match fresh_temp c {
                CtxStrPair.mk ctx1 raw_temp =>
                    match fresh_temp ctx1 {
                        CtxStrPair.mk ctx2 raw_io_temp =>
                            let call_val := LLVMValue.call rt_fn_name LLVMType.i64_ (parm_values_for params) false in
                            let raw_instr := LLVMInstruction.assign raw_temp call_val in
                            // ONE layer only: RawIO.io raw_temp. The outer
                            // `IO.mk` is deliberately absent -- the `.mo`
                            // wrappers in std/src/process.mo add it, the
                            // same split `IO.pure`/`RawIO.pure` use, so the
                            // native stays a raw payload producer.
                            let raw_alloc := LLVMValue.alloc_constructor (constructor_tag c "RawIO.io") (List.cons (LLVMValue.var_ raw_temp) List.empty) in
                            let raw_alloc_instr := LLVMInstruction.assign raw_io_temp raw_alloc in
                            match build_set_field_instrs (LLVMValue.var_ raw_io_temp) (List.cons (LLVMValue.var_ raw_temp) List.empty) 0 ctx2 {
                                { ctx := ctx_set, instrs := raw_set_instrs } =>
                                    let entry_instrs := List.cons raw_instr (List.cons raw_alloc_instr (List.append raw_set_instrs (List.cons (LLVMInstruction.ret (LLVMValue.var_ raw_io_temp)) List.empty))) in
                                    let entry_block := LLVMBasicBlock.mk "entry" entry_instrs in
                                    let native_func := LLVMFunction.mk fn_name llvm_params LLVMType.i64_ (List.cons entry_block List.empty) Option.none in
                                    { ctx := ctx_set, funcs := (List.cons native_func List.empty), globals := List.empty, externs := List.empty },
                            },
                    },
            },
        NativeWrapKind.raw_io_truthy_ptr_bool_result rt_fn_name =>
            match fresh_temp c {
                CtxStrPair.mk ctx1 raw_temp =>
                    let call_val := LLVMValue.call rt_fn_name LLVMType.i64_ (parm_values_for params) false in
                    let raw_instr := LLVMInstruction.assign raw_temp call_val in
                    match materialize_truthy_ptr_as_bool ctx1 (LLVMValue.var_ raw_temp) {
                        { ctx := ctx2, instrs := bool_instrs, val := bool_val } =>
                            match fresh_temp ctx2 {
                                CtxStrPair.mk ctx3 raw_io_temp =>
                                    // ONE layer, like `raw_io_passthrough`:
                                    // `RawIO.io` over the materialized Bool.
                                    // The `.mo` wrapper adds `IO.mk`.
                                    let raw_alloc := LLVMValue.alloc_constructor (constructor_tag c "RawIO.io") (List.cons bool_val List.empty) in
                                    let raw_alloc_instr := LLVMInstruction.assign raw_io_temp raw_alloc in
                                    match build_set_field_instrs (LLVMValue.var_ raw_io_temp) (List.cons bool_val List.empty) 0 ctx3 {
                                        { ctx := ctx_set, instrs := raw_set_instrs } =>
                                            let entry_instrs := List.cons raw_instr (List.append bool_instrs (List.cons raw_alloc_instr (List.append raw_set_instrs (List.cons (LLVMInstruction.ret (LLVMValue.var_ raw_io_temp)) List.empty)))) in
                                            let entry_block := LLVMBasicBlock.mk "entry" entry_instrs in
                                            let native_func := LLVMFunction.mk fn_name llvm_params LLVMType.i64_ (List.cons entry_block List.empty) Option.none in
                                            { ctx := ctx_set, funcs := (List.cons native_func List.empty), globals := List.empty, externs := List.empty },
                                    },
                            },
                    },
            },
    }

/// Emits the per-def LLVM wrapper for an `#[extern "c" ...]` def and
/// records its `ExternInfo` in the result. Two artifacts:
///
/// 1. The wrapper function (`define i64 @<fn>(i64, i64, ...)`) —
///    `i64`-returning to match Monad's uniform boxed-i64 caller
///    convention. Each `i64`-typed wrapper parameter is cast to the
///    extern's true ABI type before being passed to the inner `call`
///    (`inttoptr` for pointers, `trunc` for narrower ints, `bitcast`
///    for same-width floats), and the call's result is cast back to
///    `i64` for the wrapper's `ret` (`sext` for C's signed `i32`/`i8`,
///    `bitcast` for doubles, `ptrtoint` for pointers). The call uses
///    LLVM's platform-default C ABI, as every `define` now does. When the
///    def's declared return is `RawIO A` (`ext_wrap_raw_io`), the cast
///    result is boxed once via `monad_io_pure` before `ret`, so it matches
///    a `raw_io_passthrough` native and composes with `IO.mk`.
///
/// 2. An `ExternInfo` (returned via `DefResult.externs`) so
///    `compile_db_decls_ir`/`compile_db_module`
///    can emit per-def `declare <ret> @<link>(<params>)`
///    into the module's `declarations` field (which `emit_module` prints
///    in the `declare` block alongside the hard-coded `runtime_declarations`).
#[partial]
def compile_extern_def_wrapper_ir (c : CodegenCtx) (fn_name : String) (params : List Checked.Param) (llvm_params : List ParamPair) (ext : ExternInfo) : DefResult :=
    match ext {
        ExternInfo.mk link_name param_tys ret_ty wrap_raw_io ret_is_bool buf_payload =>
            // Each true-typed arg: cast the i64 param to the extern's
            // true ABI type in its OWN instruction(s), then call with the
            // cast temps. For the common case where true type IS i64
            // (strlen → i64), no cast is needed and the param passes
            // through directly. (An inline cast in a call argument
            // is invalid LLVM -- `llc: expected '(' after constantexpr
            // cast` -- so the casts must be separate instructions.)
            match extern_call_args c llvm_params (extern_param_extracts buf_payload params) param_tys 0 {
                CtxInstrsVals.mk ctx1 cast_instrs call_args =>
                    match fresh_temp ctx1 {
                        CtxStrPair.mk ctx2 call_temp =>
                            let call_val := LLVMValue.call link_name ret_ty call_args false in
                            let call_instr := LLVMInstruction.assign call_temp call_val in
                            match emit_extern_return_cast ctx2 (LLVMValue.var_ call_temp) ret_ty {
                                CtxInstrsVal.mk ctx3 ret_cast_instrs ret_val =>
                                    // `emit_extern_return_cast`'s `i1_` arm
                                    // zexts C's `bool` to a raw word: the
                                    // right ABI type and the WRONG Monad
                                    // value. A `Bool` is a tagged heap
                                    // constructor, so a bare 0/1 word makes
                                    // the first consumer read address 0/1 as
                                    // a tag header (see `return_is_bool`).
                                    // Materialize the real constructor here,
                                    // between the ABI cast and the `RawIO`
                                    // box -- `NativeWrapKind.bool_result`'s
                                    // `2 - raw` mapping, so a `Bool` from C
                                    // and a `Bool` from a `bool_result`
                                    // native end up the same value.
                                    match materialize_extern_bool ctx3 ret_val ret_is_bool {
                                        CtxInstrsVal.mk ctx_b bool_instrs bool_val =>
                                        // A `RawIO A` declaration (see
                                        // `ExternInfo.ext_wrap_raw_io`) gets
                                        // exactly one `RawIO.io` box here, so it
                                        // behaves like a `raw_io_passthrough`
                                        // native; a pure extern passes through.
                                        match emit_extern_raw_io_box ctx_b bool_val wrap_raw_io {
                                            CtxInstrsVal.mk ctx4 box_instrs boxed_val =>
                                            let ret_instr := LLVMInstruction.ret boxed_val in
                                            let entry_instrs := List.append cast_instrs (List.cons call_instr (List.append ret_cast_instrs (List.append bool_instrs (List.append box_instrs (List.cons ret_instr List.empty))))) in
                                            let entry_block := LLVMBasicBlock.mk "entry" entry_instrs in
                                            // The wrapper MUST NOT be named `fn_name` itself:
                                            // its inner `call @<link_name>` (which defaults to
                                            // `fn_name` when no `link_name :=` override is
                                            // given) would then collide with the wrapper's own
                                            // definition -- `llc: invalid redefinition of
                                            // function 'sin'`. `monad_extern_<fn_name>` keeps
                                            // the wrapper distinct from the C symbol; every
                                            // Monad call site reaches it via
                                            // `resolve_call_name`/`CodegenCtx.extern_wrappers`.
                                            let wrapper_name := String.concat "monad_extern_" fn_name in
                                            let wrapper := LLVMFunction.mk wrapper_name llvm_params LLVMType.i64_ (List.cons entry_block List.empty) Option.none in
                                            { ctx := ctx4, funcs := (List.cons wrapper List.empty), globals := List.empty, externs := (List.cons ext List.empty) }
                                        },
                                    },
                            },
                    },
            },
    }

/// `compile_extern_def_wrapper_ir`'s Bool step: turns `ret_val` (the
/// zext-widened word holding C's 0 or 1) into a genuine Monad `Bool`
/// constructor, or passes the value through untouched when the extern's
/// return type is not `Bool`. Exactly one of `instrs`/`val` changes: a
/// non-Bool extern returns an empty `instrs` and `v` itself, so the
/// wrapper's own instruction list is byte-for-byte what it was.
///
/// The tag arithmetic is `NativeWrapKind.bool_result`'s exactly -- `2 - raw`
/// maps C's 1 to tag 1 (`Bool.true`) and 0 to tag 2 (`Bool.false`), the
/// numbering `constructor_tag` assigns. `raw` is the widened word itself,
/// which a real `bool`-returning C function always leaves as 0 or 1; the
/// subtraction would be wrong for any other value, but so would the
/// declaration that produced it.
#[partial]
def materialize_extern_bool (c : CodegenCtx) (v : LLVMValue) (is_bool : Bool) : CtxInstrsVal :=
    match is_bool {
        false => CtxInstrsVal.mk c List.empty v,
        true => materialize_extern_bool_true c v,
    }

/// `materialize_extern_bool`'s allocating arm. `c` must be the context
/// that produced `v`'s own instructions, so `fresh_temp` cannot mint a
/// name an earlier instruction in the same entry block already used --
/// passing a stale context makes `%t1` appear twice and `llc` rejects the
/// function with `multiple definition of local value named 't1'`.
#[partial]
def materialize_extern_bool_true (c : CodegenCtx) (v : LLVMValue) : CtxInstrsVal :=
    match fresh_temp c {
        CtxStrPair.mk ctx1 tag_temp =>
            match fresh_temp ctx1 {
                CtxStrPair.mk ctx2 con_temp =>
                    let tag_val := LLVMValue.sub (LLVMValue.int_ 2) v in
                    let tag_instr := LLVMInstruction.assign tag_temp tag_val in
                    let con_val := LLVMValue.call "alloc_constructor" LLVMType.i64_ (List.cons (LLVMValue.var_ tag_temp) (List.cons (LLVMValue.int_ 0) List.empty)) false in
                    let con_instr := LLVMInstruction.assign con_temp con_val in
                    CtxInstrsVal.mk ctx2 (List.cons tag_instr (List.cons con_instr List.empty)) (LLVMValue.var_ con_temp),
            },
    }

/// Boxes an extern wrapper's i64 result as `RawIO.io` by calling the
/// runtime's `monad_io_pure` -- the same one-box shape
/// `raw_io_passthrough` gives a native. `wrap` is false for a pure
/// extern, whose wrapper returns the raw word unchanged.
#[partial]
def emit_extern_raw_io_box (c : CodegenCtx) (v : LLVMValue) (wrap : Bool) : CtxInstrsVal :=
    match wrap {
        false => CtxInstrsVal.mk c List.empty v,
        true =>
            match fresh_temp c {
                CtxStrPair.mk ctx1 temp =>
                    let call_val := LLVMValue.call "monad_io_pure" LLVMType.i64_ (List.cons v List.empty) false in
                    let box_instr := LLVMInstruction.assign temp call_val in
                    CtxInstrsVal.mk ctx1 (List.cons box_instr List.empty) (LLVMValue.var_ temp),
            },
    }

/// Builds the call-argument values AND the per-param ABI-cast
/// instructions for the inner `call <link_name>` of an extern wrapper —
/// pairs each `i64`-typed wrapper parameter (`%p0`, `%p1`, ...) with the
/// extern's true ABI type from `param_tys`. A param whose true type
/// differs (e.g. `double` for `sin`, `i8*` for `puts`, `i32` for `abs`)
/// is cast to that type in its OWN one-or-two instructions
/// (`emit_extern_param_cast`) and the final temp is the call argument —
/// an inline cast in a call argument is invalid LLVM (`llc:
/// expected '(' after constantexpr cast`). When the types already match
/// (the common case, e.g. `strlen`
/// → `i64`), the param passes through directly with no cast at all.
#[partial]
def extern_call_args (c : CodegenCtx) (llvm_params : List ParamPair) (extracts : List String) (param_tys : List LLVMType) (idx : I64) : CtxInstrsVals :=
    match llvm_params {
        List.empty => CtxInstrsVals.mk c List.empty List.empty,
        List.cons hd tl =>
            match hd {
                ParamPair.mk pname pty =>
                    let param_val := LLVMValue.parm_ idx in
                    let true_ty := nth_llvm_type param_tys idx in
                    let extract := nth_extract extracts idx in
                    match extern_arg_for c extract param_val pty true_ty {
                        CtxInstrsVal.mk ctx_arg arg_instrs arg =>
                            match extern_call_args ctx_arg tl extracts param_tys (idx + 1) {
                                CtxInstrsVals.mk ctx_rest instrs_rest vals_rest =>
                                    CtxInstrsVals.mk ctx_rest (List.append arg_instrs instrs_rest) (List.cons arg vals_rest),
                            },
                    },
            },
    }

/// One extern wrapper argument: a buffer's payload address (`extract` is
/// the runtime symbol), or the ordinary ABI cast of the wrapper's uniform
/// `i64` word to the extern's true type. Factored out of
/// `extern_call_args` so the buffer arm and the plain arm share the
/// recursive skeleton.
#[partial]
def extern_arg_for (c : CodegenCtx) (extract : String) (param_val : LLVMValue) (wrapper_ty : LLVMType) (true_ty : LLVMType) : CtxInstrsVal :=
    if String.is_empty extract
    then if llvm_type_eq wrapper_ty true_ty
        then CtxInstrsVal.mk c List.empty param_val
        else emit_extern_param_cast c param_val wrapper_ty true_ty
    else extern_buffer_arg c extract param_val

/// A buffer argument's address: `%t = call i64 @<extract>(i64 %param)` then
/// `%a = inttoptr i64 %t to i8*`, the same two-step `kernel_stub_arg`
/// emits. `extract` is `monad_buf_data_ptr` for `Buf E` and
/// `monad_bytebuf_ptr` for `ByteBuf`; both are already declared by
/// `runtime_declarations`, so an extern that passes a buffer needs no new
/// runtime symbol. The address is valid for the C call's duration and the
/// buffer is affine/linear, so the checker keeps it live across the call.
#[partial]
def extern_buffer_arg (c : CodegenCtx) (extract : String) (param_val : LLVMValue) : CtxInstrsVal :=
    match fresh_temp c {
        CtxStrPair.mk ctx1 t =>
            let get := LLVMInstruction.assign t (LLVMValue.call extract LLVMType.i64_ (List.cons param_val List.empty) false) in
            match emit_extern_param_cast ctx1 (LLVMValue.var_ t) LLVMType.i64_ (LLVMType.ptr LLVMType.i8_) {
                CtxInstrsVal.mk ctx2 casts cast_arg =>
                    CtxInstrsVal.mk ctx2 (List.append (List.cons get List.empty) casts) cast_arg,
            },
    }

/// Structural equality for `LLVMType` — used by `extern_call_args` to
/// decide whether a wrapper param needs an ABI bitcast at all (the
/// `i64`/`i64` case passes through directly).
#[partial]
def llvm_type_eq (a : LLVMType) (b : LLVMType) : Bool := match a {
    LLVMType.void => match b { LLVMType.void => true, _ => false },
    LLVMType.i1_ => match b { LLVMType.i1_ => true, _ => false },
    LLVMType.i8_ => match b { LLVMType.i8_ => true, _ => false },
    LLVMType.i32_ => match b { LLVMType.i32_ => true, _ => false },
    LLVMType.i64_ => match b { LLVMType.i64_ => true, _ => false },
    // `word` is its OWN constructor, not an alias for `i64_`: the two
    // render the same text at 64 bits and differ at 32, so an equality
    // that folded them would hide the difference exactly where it matters.
    // No width context here, so this is the strict reading.
    LLVMType.word => match b { LLVMType.word => true, _ => false },
    LLVMType.f32_ => match b { LLVMType.f32_ => true, _ => false },
    LLVMType.f64_ => match b { LLVMType.f64_ => true, _ => false },
    LLVMType.ptr inner_a => match b { LLVMType.ptr inner_b => llvm_type_eq inner_a inner_b, _ => false },
    LLVMType.fn_ params_a ret_a => match b { LLVMType.fn_ params_b ret_b => llvm_type_eq ret_a ret_b && list_llvm_type_eq params_a params_b, _ => false },
    LLVMType.struct_ name_a => match b { LLVMType.struct_ name_b => String.beq name_a name_b, _ => false },
}

#[partial]
def list_llvm_type_eq (a : List LLVMType) (b : List LLVMType) : Bool := match a {
    List.empty => match b { List.empty => true, _ => false },
    List.cons ha ta => match b { List.cons hb tb => llvm_type_eq ha hb && list_llvm_type_eq ta tb, _ => false },
}

/// `Option`-less nth for `List LLVMType` — `idx`-th element, defaulting
/// to `i64_` if the index is past the end (a malformed def's signature
/// would land here; matching `llvm_value_type`'s own i64 fallback).
#[partial]
def nth_llvm_type (xs : List LLVMType) (idx : I64) : LLVMType :=
    match xs {
        List.empty => LLVMType.i64_,
        List.cons hd tl => if I64.beq idx 0 then hd else nth_llvm_type tl (idx - 1),
    }

/// Emits the cast chain turning a wrapper parameter (always the uniform
/// boxed `i64`) into the extern's true ABI type, as one or two
/// instructions whose final temp is the call argument. `wrapper_ty` is
/// the source type; the true type picks the opcode:
///
/// - pointer (`i8*` for `String`) -> `inttoptr` — LLVM's `bitcast`
///   explicitly disallows ptr<->int
/// - `i32`/`i8`/`i1` -> `trunc` — `bitcast` requires equal bit widths,
///   so the old `%t = bitcast i64 %p0 to i32` was rejected outright by
///   `llc` (invalid cast opcode for cast from 'i64' to 'i32')
/// - `f64` -> `bitcast` (same 64 bits, same register)
/// - `f32` -> `trunc i64 -> i32` then `bitcast i32 -> float` — LLVM has
///   no direct int64-to-float bitcast, and the f32 rides in the low
///   32 bits of the boxed `i64`
///
/// The final value carries the cast temp's ACTUAL SSA type (`true_ty`,
/// e.g. `double` for `sin`) via `typed` so `show_args_typed` emits
/// `call double @sin(double %t3)` — a bare `var_` would hardcode `i64`
/// and `llc` would reject the mismatch.
/// The one-instruction cast tail shared by every ABI arm below: mint a
/// temp, assign it the already-built cast value, and hand back the value
/// (untyped -- the wrapper's uniform i64 word) plus the instruction.
#[partial]
def emit_cast_var (c : CodegenCtx) (cast_val : LLVMValue) : CtxInstrsVal :=
    match fresh_temp c {
        CtxStrPair.mk ctx1 temp =>
            let cast_instr := LLVMInstruction.assign temp cast_val in
            CtxInstrsVal.mk ctx1 (List.cons cast_instr List.empty) (LLVMValue.var_ temp),
    }

/// `emit_cast_var`'s typed sibling: the same instruction, but the value
/// carries `ty` (the ABI's true type, not the wrapper's i64 word).
#[partial]
def emit_cast_typed (c : CodegenCtx) (cast_val : LLVMValue) (ty : LLVMType) : CtxInstrsVal :=
    match fresh_temp c {
        CtxStrPair.mk ctx1 temp =>
            let cast_instr := LLVMInstruction.assign temp cast_val in
            CtxInstrsVal.mk ctx1 (List.cons cast_instr List.empty) (LLVMValue.typed (LLVMValue.var_ temp) ty),
    }

#[partial]
def emit_extern_param_cast (c : CodegenCtx) (param_val : LLVMValue) (wrapper_ty : LLVMType) (true_ty : LLVMType) : CtxInstrsVal :=
    match true_ty {
        LLVMType.f32_ =>
            match fresh_temp c {
                CtxStrPair.mk ctx1 t32 =>
                    let trunc_instr := LLVMInstruction.assign t32 (LLVMValue.trunc param_val wrapper_ty LLVMType.i32_) in
                    match fresh_temp ctx1 {
                        CtxStrPair.mk ctx2 t_f =>
                            let cast_instr := LLVMInstruction.assign t_f (LLVMValue.bitcast (LLVMValue.var_ t32) LLVMType.i32_ LLVMType.f32_) in
                            CtxInstrsVal.mk ctx2 (List.cons trunc_instr (List.cons cast_instr List.empty)) (LLVMValue.typed (LLVMValue.var_ t_f) LLVMType.f32_),
                    },
            },
        LLVMType.i32_ => emit_trunc_param c param_val wrapper_ty true_ty,
        LLVMType.i8_ => emit_trunc_param c param_val wrapper_ty true_ty,
        LLVMType.i1_ => emit_trunc_param c param_val wrapper_ty true_ty,
        LLVMType.ptr _ => emit_cast_typed c (LLVMValue.inttoptr param_val wrapper_ty true_ty) true_ty,
        _ => emit_cast_typed c (LLVMValue.bitcast param_val wrapper_ty true_ty) true_ty,
    }

/// `emit_extern_param_cast`'s one-step narrow-int arm — `trunc` picks up
/// whatever `i64`'s low bits hold. (`LLVMValue.trunc`'s own doc: LLVM's
/// textual casts carry the source type explicitly.)
#[partial]
def emit_trunc_param (c : CodegenCtx) (param_val : LLVMValue) (wrapper_ty : LLVMType) (true_ty : LLVMType) : CtxInstrsVal :=
    emit_cast_typed c (LLVMValue.trunc param_val wrapper_ty true_ty) true_ty

/// Emits the cast chain widening the extern call's raw result (typed as
/// the extern's `ret_ty`, e.g. `i32` for `puts`, `f64` for `sin`) back to
/// the wrapper's uniform `i64`, as zero-to-two instructions plus the
/// value the wrapper's `ret` should use:
///
/// - `i64` -> no-op `bitcast` (uniform emission; folded by `llc`)
/// - `i32`/`i8` -> `sext` — C integers are SIGNED (`puts` returns
///   EOF = -1 on error); `zext` would turn every negative value into a
///   huge positive one
/// - `i1` -> `zext` — a C `Bool` binds a 0/1 flag, never negative
/// - `f64` -> `bitcast` (the boxed-double convention: same 64 bits)
/// - `f32` -> `bitcast float -> i32` then `zext` to `i64` (the low
///   bits; a direct float-to-int64 bitcast does not exist)
/// - pointer/function/struct -> `ptrtoint` (`bitcast` disallows
///   ptr<->int)
/// - `void` -> the constant `0`, no instruction
#[partial]
def emit_extern_return_cast (c : CodegenCtx) (val : LLVMValue) (ret_ty : LLVMType) : CtxInstrsVal :=
    match ret_ty {
        LLVMType.i64_ => emit_cast_var c (LLVMValue.bitcast val ret_ty LLVMType.i64_),
        // The word arm: a C function returning a pointer-sized value
        // already IS the wrapper's word, so it takes the same bitcast the
        // i64_ arm does -- and on wasm32 the word is i32, which `ret_ty`
        // itself now carries.
        LLVMType.word => emit_cast_var c (LLVMValue.bitcast val ret_ty LLVMType.word),
        LLVMType.i32_ => emit_sext_return c val ret_ty,
        LLVMType.i8_ => emit_sext_return c val ret_ty,
        LLVMType.i1_ => emit_cast_var c (LLVMValue.zext val ret_ty LLVMType.i64_),
        LLVMType.f64_ => emit_cast_var c (LLVMValue.bitcast val ret_ty LLVMType.i64_),
        LLVMType.f32_ =>
            match fresh_temp c {
                CtxStrPair.mk ctx1 t32 =>
                    let cast_instr := LLVMInstruction.assign t32 (LLVMValue.bitcast val ret_ty LLVMType.i32_) in
                    match fresh_temp ctx1 {
                        CtxStrPair.mk ctx2 temp =>
                            let wide_instr := LLVMInstruction.assign temp (LLVMValue.zext (LLVMValue.var_ t32) LLVMType.i32_ LLVMType.i64_) in
                            CtxInstrsVal.mk ctx2 (List.cons cast_instr (List.cons wide_instr List.empty)) (LLVMValue.var_ temp),
                    },
            },
        LLVMType.ptr _ => emit_ptrtoint_return c val ret_ty,
        LLVMType.fn_ _ _ => emit_ptrtoint_return c val ret_ty,
        LLVMType.struct_ _ => emit_ptrtoint_return c val ret_ty,
        LLVMType.void => CtxInstrsVal.mk c List.empty (LLVMValue.int_ 0),
    }

/// `emit_extern_return_cast`'s signed-int arm — sign-extend `i32`/`i8`
/// C returns to the wrapper's `i64`.
#[partial]
def emit_sext_return (c : CodegenCtx) (val : LLVMValue) (ret_ty : LLVMType) : CtxInstrsVal :=
    emit_cast_var c (LLVMValue.sext val ret_ty LLVMType.i64_)

/// `emit_extern_return_cast`'s pointer arm — a pointer result
/// (`i8*` for `strlen`'s `String`-returning cousins) narrows to `i64`.
#[partial]
def emit_ptrtoint_return (c : CodegenCtx) (val : LLVMValue) (ret_ty : LLVMType) : CtxInstrsVal :=
    emit_cast_var c (LLVMValue.ptrtoint val ret_ty LLVMType.i64_)

#[partial]
def parm_values_for (params : List Checked.Param) : List LLVMValue := parm_values_for_go params 0

#[partial]
def parm_values_for_go (params : List Checked.Param) (idx : I64) : List LLVMValue :=
    match params {
        List.empty => List.empty,
        List.cons _ rest => List.cons (LLVMValue.parm_ idx) (parm_values_for_go rest (idx + 1)),
    }

pub struct TerminalBlocks {
    ctx : CodegenCtx,
    blocks : List LLVMBasicBlock,
    // Post-boxing value: the boxed Bool constructor when this call
    // rewrote the terminal block's `ret`, otherwise `val` handed in
    // unchanged. `lang.scope`'s match/if arms need this because their
    // value does NOT stay in the terminal block the way a def body's
    // does -- it becomes a `phi` operand in the enclosing merge block,
    // and a `phi i64` fed the RAW `icmp`-produced `i1` is rejected with
    // "'%tN' defined with type 'i1' but expected 'i64'".
    val : LLVMValue,
}

/// A def body whose final value lives inside its own merge/case block
/// (the `compose_seq` convention: a branching sub-term's LAST appended
/// block is closed with `ret <its own reported val>`) never reaches the
/// boxing `materialize_branch_val` gives the plain-`ret` path -- with the
/// entry instruction list already ending in a terminator,
/// `compile_db_def_ir_body` keeps the blocks as-is and that block's own
/// `ret` is the function's REAL return. When the body is a native Bool
/// comparison (`I64.beq`/`.lt`/...) composed after a BRANCHING operand --
/// a struct field access: `lang.types::parse_span_is_unknown :=
/// I64.beq sp.start_rem -1` is the live self-compile case, its field
/// access building the `entry`/`check`/`merge` block chain -- the
/// comparison's `icmp` was spliced into that very block and it re-closed
/// with `ret <raw i1>`, the ONE value position
/// `materialize_native_bool_arg` never sees. `llc` rejects the function:
/// `'%tN' defined with type 'i1' but expected 'i64'` (same class as the
/// call-argument hole documented at `materialize_native_bool_arg` above;
/// that fix's own repro had a PURE operand, so it missed this
/// branching-operand combination).
///
/// Fix: when `already_terminated`, box the tail exactly as call arguments
/// and phi operands already are, splicing the boxing into the terminal
/// block so its own `ret` closes with the boxed Bool constructor instead.
/// A total no-op (ctx/blocks/val returned unchanged) whenever the body is
/// not a native comparison, and a safe fallback too when no block ends in
/// `ret <val>` (that would violate `compile_db_if_ir`/`compile_case_arms_ir`'s
/// own closing invariant; kept non-crashing to match `compose_seq`'s
/// stance on the same impossibility).
///
/// The returned `val` is what makes this usable from the phi paths
/// (`build_match_case_block`, `build_db_if_blocks`) rather than only the
/// two `ret` paths (`compile_db_def_ir_body`, `compile_db_lam_ir`):
/// those need the boxing's RESULT to hand to `PhiPair`/`build_merge_
/// result`, since their value does not stay in the terminal block. Both
/// of them therefore call this BEFORE `retarget_terminal_ret`, which
/// must find (and rewrite) the post-boxing `ret <boxed>`.
///
/// That residual gap -- a body shaped `let x := <branching> in I64.beq
/// ...`, which `term_is_native_bool_op` answers `false` to -- is closed by
/// `terminal_ret_is_raw_i1` just below, which asks the emitted VALUE
/// instead of the term.

/// Does the block closing with `ret target_val` compute that value with an
/// i1-producing instruction?
///
/// This is the residual gap the comment above used to record as unfixable
/// without guessing: a body shaped `let x := <branching> in I64.beq ...`
/// is an application, not a comparison, so `term_is_native_bool_op` says
/// `false` and nothing boxes the raw `i1` the comparison still left in the
/// terminal block. Forge hit it (`I64.beq (archetype_count
/// fresh.storage.archetypes) 1`) and `llc` rejected it: `'%tN' defined
/// with type 'i1' but expected 'i64'`. The term shape cannot answer the
/// question; the VALUE can, and the value is the only thing `ret i64`
/// objects to.
#[partial]
def terminal_ret_is_raw_i1 (blocks : List LLVMBasicBlock) (target_val : LLVMValue) : Bool := match blocks {
    List.empty => false,
    List.cons b rest =>
        match b {
            LLVMBasicBlock.mk _label instrs =>
                if block_ends_with_ret_of instrs target_val
                then instrs_assign_raw_i1 instrs target_val
                else terminal_ret_is_raw_i1 rest target_val,
        },
}

#[partial]
def instrs_assign_raw_i1 (instrs : List LLVMInstruction) (target_val : LLVMValue) : Bool := match instrs {
    List.empty => false,
    List.cons i rest =>
        if instr_assigns_raw_i1 i target_val then true else instrs_assign_raw_i1 rest target_val,
}

#[partial]
def instr_assigns_raw_i1 (i : LLVMInstruction) (target_val : LLVMValue) : Bool := match i {
    LLVMInstruction.assign name v =>
        llvm_value_eq (LLVMValue.var_ name) target_val
            && String.beq (show_llvm_type (llvm_value_type v)) "i1",
    _ => false,
}

#[partial]
def materialize_terminal_ret (already_terminated : Bool) (ctx : CodegenCtx) (term_ : Term) (val : LLVMValue) (blocks : List LLVMBasicBlock) : TerminalBlocks :=
    if not already_terminated
    then { ctx := ctx, blocks := blocks, val := val }
    else
        match box_raw_i1_if ctx (term_is_native_bool_op term_ || terminal_ret_is_raw_i1 blocks val) val {
            { ctx := ctx1, instrs := box_instrs, val := boxed } =>
                match box_instrs {
                    List.empty => { ctx := ctx, blocks := blocks, val := val },
                    List.cons _ _ =>
                        match splice_into_terminal_block blocks val box_instrs boxed {
                            Option.some rewritten => { ctx := ctx1, blocks := rewritten, val := boxed },
                            Option.none => { ctx := ctx, blocks := blocks, val := val },
                        },
                },
        }

/// Compile a canonical Def (de Bruijn Term) to LLVM IR.
#[partial]
def compile_db_def_ir (c : CodegenCtx) (def_ : Checked.Def) : DefResult := match def_ {
    Checked.Def.mk {name, typ, term := term_, constraints, attrs, vis := _vis, ..} =>
        // Must match Term.var's call-site naming exactly -- both ends go
        // through the `def_symbol_name`/`ref_symbol_name` pair for
        // exactly that reason. The last time they diverged, a dotted
        // top-level name like "Option.get_or_default" defined itself as
        // LLVM function "Option.get_or_default" while every CALL to it
        // emitted "Option_get_or_default": an "undefined value" link
        // error the first time a real program called a dotted def name.
        // The call-target gate (`gate_result`, this file) now catches that
        // class before `llc` ever sees it.
        let fn_name := def_symbol_name name in
        let params := collect_db_params term_ in
        let llvm_params := build_llvm_params_db params in
        // A `#[kernel]` the driver compiled through MLIR (`c.kernels`) gets
        // its host stub; one it did not compile falls through to its body.
        match str_map_lookup fn_name c.kernels {
            Option.some abi => compile_kernel_def_ir c fn_name typ term_ params llvm_params abi,
            Option.none => compile_db_def_ir_plain c def_ fn_name typ term_ attrs params llvm_params,
        },
}

#[partial]
def compile_db_def_ir_plain (c : CodegenCtx) (def_ : Checked.Def) (fn_name : String) (typ : Term) (term_ : Term) (attrs : List Attribute) (params : List Checked.Param) (llvm_params : List ParamPair) : DefResult :=
    // `#[extern "c" ...]` takes precedence over `#[native ...]` -- a
    // def with both would be unambiguous (the C ABI is the one the
    // user explicitly named), and checking extern first keeps the
    // dispatch symmetric: native and extern are both "no body, real
    // wrapper" branches, and extern is the newer / more specific one.
    match extern_attr_info def_ params {
        Option.some ext => compile_extern_def_wrapper_ir c fn_name params llvm_params ext,
        Option.none =>
            match native_runtime_fn_name attrs {
                Option.some wrap_kind => compile_native_def_wrapper_ir c fn_name llvm_params wrap_kind params,
                Option.none => compile_db_def_ir_body c fn_name typ term_ params llvm_params,
            },
    }

/// A `#[kernel]` whose MLIR object the link supplies: the ordinary body
/// under `<name>__ref` (the differential oracle), plus the host stub
/// every Monad call site reaches (`ctx_with_kernels` routed it).
#[partial]
def compile_kernel_def_ir (c : CodegenCtx) (fn_name : String) (typ : Term) (term_ : Term) (params : List Checked.Param) (llvm_params : List ParamPair) (abi : KernelAbi) : DefResult :=
    let ref_ : DefResult := compile_db_def_ir_body c (String.concat fn_name "__ref") typ term_ params llvm_params in
    let stub : DefResult := compile_kernel_stub_ir ref_.ctx fn_name params llvm_params abi in
    { ctx := stub.ctx, funcs := List.append ref_.funcs stub.funcs,
        globals := List.append ref_.globals stub.globals,
        externs := List.append ref_.externs stub.externs }

/// `define i64 @monad_extern_<k>(i64 ...)`: casts each boxed argument to
/// the kernel's bare-pointer C ABI and calls `@<k>`. A `Buf` becomes its
/// payload address (`monad_buf_data_ptr`); a parameter the ABI omits (a
/// folded `dim_`) is not passed. A `void` kernel returns `Unit`.
#[partial]
def compile_kernel_stub_ir (c : CodegenCtx) (fn_name : String) (params : List Checked.Param) (llvm_params : List ParamPair) (abi : KernelAbi) : DefResult :=
    let ret_ty : LLVMType := match abi.ret {
        Option.none => LLVMType.void,
        Option.some r => kernel_c_llvm_type r.c_type,
    } in
    match kernel_stub_args c params abi.params 0 {
        { ctx := ctx1, instrs := arg_instrs, vals := call_args } =>
            let call_val := LLVMValue.call fn_name ret_ty call_args false in
            match kernel_stub_return ctx1 call_val ret_ty abi.io_result abi.ret_buffer {
                { ctx := ctx2, instrs := ret_instrs, val := ret_val } =>
                    let body := List.append arg_instrs (List.append ret_instrs [LLVMInstruction.ret ret_val]) in
                    let stub := LLVMFunction.mk (String.concat "monad_extern_" fn_name) llvm_params LLVMType.i64_
                        [LLVMBasicBlock.mk "entry" body] Option.none in
                    // A kernel stub's return is a raw C value the kernel itself
                    // produced (`i64`/`void`), never Monad's heap-tagged `Bool`, so
                    // there is nothing to materialize: `ext_ret_is_bool` is false.
                    let decl : ExternInfo := ExternInfo.mk fn_name (List.map (fn (p : KernelAbiParam) => kernel_c_llvm_type p.c_type) abi.params) ret_ty false false false in
                    { ctx := ctx2, funcs := [stub], globals := List.empty, externs := [decl] }
            },
    }

/// The call arguments, in parameter order. ABI entries are the def's
/// parameters minus the folded dims, in the same order, so a parameter
/// is passed exactly when its name heads the remaining ABI list.
#[partial]
def kernel_stub_args (c : CodegenCtx) (params : List Checked.Param) (abi : List KernelAbiParam) (idx : I64) : CtxInstrsVals := match params {
    List.empty => CtxInstrsVals.mk c List.empty List.empty,
    List.cons p rest => match abi {
        List.empty => CtxInstrsVals.mk c List.empty List.empty,
        List.cons a abi_rest =>
            if String.beq (id_text (param_name_db p)) a.name then
                match kernel_stub_arg c (LLVMValue.parm_ idx) a.c_type {
                    { ctx := ctx1, instrs := here, val := v } =>
                        match kernel_stub_args ctx1 rest abi_rest (idx + 1) {
                            { ctx := ctx2, instrs := later, vals := vs } =>
                                CtxInstrsVals.mk ctx2 (List.append here later) (List.cons v vs)
                        },
                }
            else kernel_stub_args c rest abi (idx + 1),
    },
}

/// One argument: a `Buf`'s payload address as `i8*`, or a scalar cast the
/// way an `#[extern "c"]` parameter of that width is.
#[partial]
def kernel_stub_arg (c : CodegenCtx) (param_val : LLVMValue) (c_type : String) : CtxInstrsVal :=
    if String.beq c_type "ptr" then
        match fresh_temp c {
            CtxStrPair.mk ctx1 t =>
                let get := LLVMInstruction.assign t (LLVMValue.call "monad_buf_data_ptr" LLVMType.i64_ [param_val] false) in
                match emit_extern_param_cast ctx1 (LLVMValue.var_ t) LLVMType.i64_ (LLVMType.ptr LLVMType.i8_) {
                    { ctx := ctx2, instrs := casts, val := v } => CtxInstrsVal.mk ctx2 (List.cons get casts) v
                },
        }
    else
        let true_ty : LLVMType := kernel_c_llvm_type c_type in
        if llvm_type_eq true_ty LLVMType.i64_ then CtxInstrsVal.mk c List.empty param_val
        else if llvm_type_eq true_ty LLVMType.f32_ then kernel_stub_f32_arg c param_val
        else emit_extern_param_cast c param_val LLVMType.i64_ true_ty

/// An `F32` parameter's word is the DOUBLE payload (an f32-rounded value in a
/// double's bits), so a C `float` needs the 4-byte f32 PATTERN:
/// `monad_f32_to_bits` extracts it. A raw low-half truncation returns zero for
/// `2.0` (its double low word is 0), which silently made every scalar F32
/// argument 0.0.
#[partial]
def kernel_stub_f32_arg (c : CodegenCtx) (param_val : LLVMValue) : CtxInstrsVal :=
    match fresh_temp c {
        CtxStrPair.mk ctx1 t =>
            let bits : LLVMInstruction :=
                LLVMInstruction.assign t (LLVMValue.call "monad_f32_to_bits" LLVMType.i64_ [param_val] false) in
            match emit_extern_param_cast ctx1 (LLVMValue.var_ t) LLVMType.i64_ LLVMType.f32_ {
                { ctx := ctx2, instrs := casts, val := v } =>
                    CtxInstrsVal.mk ctx2 (List.cons bits casts) v
            },
    }

/// An `F32` RESULT takes the reverse trip: widen the C `float`'s pattern to a
/// word and let `monad_f32_of_bits` rebuild the payload double.
#[partial]
def kernel_stub_f32_return (c : CodegenCtx) (call_val : LLVMValue) : CtxInstrsVal :=
    match fresh_temp c {
        CtxStrPair.mk ctx1 t_f =>
            let call_i : LLVMInstruction := LLVMInstruction.assign t_f call_val in
            match emit_extern_return_cast ctx1 (LLVMValue.var_ t_f) LLVMType.f32_ {
                { ctx := ctx2, instrs := casts, val := w } =>
                    match fresh_temp ctx2 {
                        CtxStrPair.mk ctx3 t_p =>
                            let payload : LLVMInstruction :=
                                LLVMInstruction.assign t_p
                                    (LLVMValue.call "monad_f32_of_bits" LLVMType.i64_ [w] false) in
                            CtxInstrsVal.mk ctx3
                                (List.cons call_i
                                    (List.append casts (List.cons payload List.empty)))
                                (LLVMValue.var_ t_p)
                    },
            },
    }

#[partial]
def kernel_stub_return (c : CodegenCtx) (call_val : LLVMValue) (ret_ty : LLVMType)
    (io_result : Bool) (ret_buffer : Option I64) : CtxInstrsVal := match ret_ty {
    LLVMType.void =>
        match ret_buffer {
            Option.some pos => kernel_stub_buffer_return c call_val pos,
            Option.none =>
                if io_result
                then kernel_stub_io_return c call_val
                else kernel_stub_unit_return c call_val,
        },
    _ =>
        if llvm_type_eq ret_ty LLVMType.f32_
        then kernel_stub_f32_return c call_val
        else match fresh_temp c {
            CtxStrPair.mk ctx1 t =>
                match emit_extern_return_cast ctx1 (LLVMValue.var_ t) ret_ty {
                    { ctx := ctx2, instrs := casts, val := v } =>
                        CtxInstrsVal.mk ctx2 (List.cons (LLVMInstruction.assign t call_val) casts) v
                },
        },
}

/// A `Unit` kernel's stub result: call the `void` kernel and return a `Unit`
/// box (the value a Monad `Unit`-returning call site expects).
#[partial]
def kernel_stub_unit_return (c : CodegenCtx) (call_val : LLVMValue) : CtxInstrsVal :=
    match fresh_temp c {
        CtxStrPair.mk ctx1 t =>
            CtxInstrsVal.mk ctx1
                [LLVMInstruction.call_void call_val,
                    LLVMInstruction.assign t (LLVMValue.alloc_constructor 0 List.empty)]
                (LLVMValue.var_ t)
    }

/// An `IO (Buf E)` kernel's stub result: call the `void` kernel, then wrap the
/// BOXED buffer parameter (the destination) as `IO.mk (RawIO.io buf)` -- the
/// caller's own ownership handed back, so the affine rule sees one use.
#[partial]
def kernel_stub_buffer_return (c : CodegenCtx) (call_val : LLVMValue) (pos : I64) : CtxInstrsVal :=
    let buf : LLVMValue := LLVMValue.parm_ pos in
    match fresh_temp c {
        CtxStrPair.mk ctx1 t_raw =>
            let raw_alloc : LLVMInstruction :=
                LLVMInstruction.assign t_raw
                    (LLVMValue.alloc_constructor (constructor_tag_at ctx1 "RawIO.io" 1) [buf]) in
            match build_set_field_instrs (LLVMValue.var_ t_raw) [buf] 0 ctx1 {
                { ctx := ctx2, instrs := raw_sets } =>
                    match fresh_temp ctx2 {
                        CtxStrPair.mk ctx3 t_io =>
                            let io_alloc : LLVMInstruction :=
                                LLVMInstruction.assign t_io
                                    (LLVMValue.alloc_constructor (constructor_tag_at ctx3 "IO.mk" 1)
                                        [LLVMValue.var_ t_raw]) in
                            match build_set_field_instrs (LLVMValue.var_ t_io) [LLVMValue.var_ t_raw] 0 ctx3 {
                                { ctx := ctx4, instrs := io_sets } =>
                                    CtxInstrsVal.mk ctx4
                                        (List.cons (LLVMInstruction.call_void call_val)
                                            (List.cons raw_alloc
                                                (List.append raw_sets
                                                    (List.cons io_alloc io_sets))))
                                        (LLVMValue.var_ t_io)
                            },
                    },
            },
    }

/// An `IO Unit` kernel's stub result: call the `void` kernel, then build
/// `IO.mk (RawIO.io Unit.unit)` -- the box a call site binding the action
/// expects. `alloc_constructor` writes only the tag and the field COUNT, so
/// each field is a `monad_set_field` call.
#[partial]
def kernel_stub_io_return (c : CodegenCtx) (call_val : LLVMValue) : CtxInstrsVal :=
    match fresh_temp c {
        CtxStrPair.mk ctx1 t_unit =>
            let unit_alloc : LLVMInstruction :=
                LLVMInstruction.assign t_unit
                    (LLVMValue.alloc_constructor (constructor_tag_at ctx1 "Unit.unit" 0) List.empty) in
            match fresh_temp ctx1 {
                CtxStrPair.mk ctx2 t_raw =>
                    let raw_alloc : LLVMInstruction :=
                        LLVMInstruction.assign t_raw
                            (LLVMValue.alloc_constructor (constructor_tag_at ctx2 "RawIO.io" 1)
                                [LLVMValue.int_ 0]) in
                    match build_set_field_instrs (LLVMValue.var_ t_raw) [LLVMValue.var_ t_unit] 0 ctx2 {
                        { ctx := ctx3, instrs := raw_sets } =>
                            match fresh_temp ctx3 {
                                CtxStrPair.mk ctx4 t_io =>
                                    let io_alloc : LLVMInstruction :=
                                        LLVMInstruction.assign t_io
                                            (LLVMValue.alloc_constructor (constructor_tag_at ctx4 "IO.mk" 1)
                                                [LLVMValue.int_ 0]) in
                                    match build_set_field_instrs (LLVMValue.var_ t_io) [LLVMValue.var_ t_raw] 0 ctx4 {
                                        { ctx := ctx5, instrs := io_sets } =>
                                            CtxInstrsVal.mk ctx5
                                                (List.cons (LLVMInstruction.call_void call_val)
                                                    (List.cons unit_alloc
                                                        (List.cons raw_alloc
                                                            (List.append raw_sets
                                                                (List.cons io_alloc io_sets)))))
                                                (LLVMValue.var_ t_io)
                                    },
                            },
                    },
            },
    }

/// `KernelAbiParam.c_type` (`host.mo`'s spelling) as an LLVM type.
#[partial]
def kernel_c_llvm_type (c_type : String) : LLVMType :=
    if String.beq c_type "f32" then LLVMType.f32_
    else if String.beq c_type "f64" then LLVMType.f64_
    else if String.beq c_type "i32" then LLVMType.i32_
    else if String.beq c_type "i8" then LLVMType.i8_
    else if String.beq c_type "i1" then LLVMType.i1_
    else if String.beq c_type "ptr" then LLVMType.ptr LLVMType.i8_
    else LLVMType.i64_

/// The def's OWN `!DISubprogram` location, from the position recorded on
/// its body's outermost term.
///
/// A decl-span entry would start at the declaration's ATTRIBUTES:
/// `factorial` would report line 3 (`#[terminating]`), not line 4
/// (`def factorial`). The body's wrapper position is the line a user
/// actually wants to land on, and it skips the attributes for free.
/// `strip_db_lams` (which produced `body`) keeps the wrapper on the
/// term it lands on -- see its own comment in
/// `codegen/validate.mo` -- so this reads the position directly.
///
/// `Option.none` when the body carries no wrapper -- only possible when
/// its module's located parse failed outright (`locate_module_info`
/// keeps the plain decls): the function then gets no line info, which
/// is the same best-effort behavior the v1 name-keyed table's miss
/// path had.
#[partial]
def dbg_loc_of_body (body : Term) : Option DbgLoc :=
    match body {
        Term.ctx loc _ => dbg_loc_of_location loc,
        _ => Option.none,
    }

/// Pair the leading lambda chain's names with the DECLARED parameter types
/// from a def's signature. `collect_db_params` takes each binder's type
/// from the `Term.lam` annotation, which elaboration frequently leaves as a
/// hole; the `Def.typ` pi chain has the written type. Non-explicit binders
/// (implicit/level) are skipped exactly as `collect_db_params` skips them.
#[partial]
def params_with_declared_types (params : List Checked.Param) (typ : Term) : List Checked.Param :=
    match term_peel typ {
        Term.pi b dom body =>
            if binder_is_explicit b then
                match params {
                    List.empty => params,
                    List.cons p rest =>
                        List.cons (Checked.Param.mk p.name dom p.mult p.default p.attrs)
                            (params_with_declared_types rest body),
                }
            else params_with_declared_types params body,
        _ => params,
    }

#[partial]
def compile_db_def_ir_body (c : CodegenCtx) (fn_name : String) (typ : Term) (term_ : Term) (params : List Checked.Param) (llvm_params : List ParamPair) : DefResult :=
    let body := strip_db_lams term_ in
    // The plan covers this def's declared binders (params and the
    // let/do-bind chain), computed from the UNSTRIPPED term because the
    // usage walker matches the leading lambda chain against `params`.
    // Elaboration often leaves the lambda annotations as holes, so the
    // parameter types are re-read from the declared signature (`typ`).
    let plan : DropPlan := match c.ownership {
        Option.none => drop_plan_empty,
        // `plan_def` takes checked params now; the emission core still
        // speaks `Checked.Param` (A4).
        Option.some tables => plan_def tables
            (params_with_declared_types params typ) term_,
    } in
    let c_reset : CodegenCtx := ctx_reset_locals c in
    let c_plan : CodegenCtx := { c_reset with drop_plan := Option.some plan } in
    let c0 := bind_params_with_idx_db c_plan params 0 in
    // See `unwrap_io_return_blocks`'s own doc comment: an `IO`-typed
    // `main` needs its returned value's payload unwrapped before it
    // reaches the C runtime's plain-`int`-returning `main()`.
    // `IO Unit` takes the `ret 0` route, every other `IO A` the unwrap
    // -- see `emit_type_is_io_unit`.
    let main_io_unit := ends_with_main fn_name && emit_type_is_io_unit typ in
    let needs_io_unwrap := ends_with_main fn_name && emit_type_head_is_io typ && Bool.not main_io_unit in
    match compile_db_term_ir c0 body {
        CompileResult.ok ctx_r instrs_r val_r blocks_r funcs_r globals_r =>
            match val_r {
                LLVMValue.void_val =>
                    match fresh_temp ctx_r {
                        CtxStrPair.mk ctx_t temp =>
                            // Create a call to alloc_constructor with tag 0 (Unit) and 0 fields
                            // This ensures we return a proper i64 value that represents Unit
                            let zero_val := LLVMValue.int_ 0 in
                            let unit_val := LLVMValue.alloc_constructor 0 List.empty in
                            let assign := LLVMInstruction.assign temp unit_val in
                            let new_instrs := List.append instrs_r (List.cons assign List.empty) in
                            let entry_instrs := List.append new_instrs (List.cons (LLVMInstruction.ret (LLVMValue.var_ temp)) List.empty) in
                            let entry_block := LLVMBasicBlock.mk "entry" entry_instrs in
                            let all_blocks_raw := append_blocks (List.cons entry_block List.empty) blocks_r in
                            let tco := apply_self_tco ctx_t fn_name (List.length llvm_params) all_blocks_raw in
                            // `tco.ctx`/`tco.blocks` bound ONCE here,
                            // not inlined into each if/else arm below
                            // -- a struct field access is itself a
                            // branching (single-constructor-match-
                            // shaped) sub-term, and evaluating it a
                            // SECOND time inside a sibling arm of the
                            // very `if` that consumes it (rather than
                            // once, before the `if`) hit a genuine,
                            // separate compose_seq-splicing gap here
                            // (confirmed live via a real self-compile:
                            // `llc`'s verifier rejected the result --
                            // "PHINode should have one entry for each
                            // predecessor", dead code stranded after
                            // an unrelated terminator). Binding once
                            // avoids the whole class, matching how
                            // every other multi-field struct result in
                            // this file (`bmr.val`/`bmr.instrs`, ...)
                            // is already used.
                            let tco_ctx := tco.ctx in
                            let tco_blocks := tco.blocks in
                            let all_blocks0 := if main_io_unit then zero_return_blocks tco_blocks else if needs_io_unwrap then unwrap_io_return_blocks tco_blocks 0 else tco_blocks in
                            // Drops run after every ret rewrite (TCO, the
                            // IO unwrap) so they land on real exits. A
                            // TCO-rewritten def emits none: the
                            // loop-carried value belongs to the next
                            // iteration.
                            let drops : List DropBinding := if tco.rewritten then List.empty else tco_ctx.drops in
                            let all_blocks := insert_drops_before_rets drops all_blocks0 in
                            let main_func := LLVMFunction.mk fn_name llvm_params LLVMType.i64_ all_blocks (dbg_loc_of_body body) in
                            { ctx := tco_ctx, funcs := (List.cons main_func funcs_r), globals := globals_r, externs := List.empty }
                    },
                _ =>
                    // A def whose whole (stripped-of-params) body is
                    // itself an if/match (e.g. List.last, List.is_empty,
                    // Option.get_or_default -- each just one top-level
                    // match) compiles `instrs_r` already ending in its
                    // OWN terminator (a jump/branch into the if/match's
                    // own block chain, which itself ends in `ret`).
                    // Unconditionally appending another `ret val_r`
                    // after that would put two terminators in one
                    // block (invalid LLVM IR) and reference `val_r`
                    // (e.g. a match's phi temp) outside the block it's
                    // actually defined in. Only append `ret` when the
                    // body is a plain, non-branching computation.
                    //
                    // A body that's a BARE native comparison (e.g.
                    // `String.is_empty s := I64.beq (String.length s)
                    // 0`) needs the same boxing `materialize_branch_
                    // val`/`materialize_native_bool_arg` already give
                    // call arguments/let-bindings/if-branches -- `ret`,
                    // like `phi` and an ordinary call argument, doesn't
                    // tolerate a raw `i1` declared as `i64` either.
                    // Confirmed via a direct repro (`line_col_scan_
                    // direct`'s own `String.is_empty` call):
                    // `llc: '%tN' defined with type 'i1' but expected
                    // 'i64'` at the `ret i64 %tN` itself.
                    let already_terminated := ends_with_terminator instrs_r in
                    let bmr := materialize_branch_val ctx_r body instrs_r val_r in
                    // With the value living in a terminal block,
                    // `materialize_branch_val` above short-circuited
                    // and never boxed -- box that block's own `ret`
                    // instead (see `materialize_terminal_ret`'s doc
                    // comment for the raw-i1 hole this closes).
                    let tb := materialize_terminal_ret already_terminated bmr.ctx body val_r blocks_r in
                    let entry_instrs :=
                        if already_terminated
                        then instrs_r
                        else List.append bmr.instrs (List.cons (LLVMInstruction.ret bmr.val) List.empty) in
                    let entry_block := LLVMBasicBlock.mk "entry" entry_instrs in
                    let all_blocks_raw := append_blocks (List.cons entry_block List.empty) tb.blocks in
                    let tco := apply_self_tco tb.ctx fn_name (List.length llvm_params) all_blocks_raw in
                    // See the `void_val` arm above for why `tco.ctx`/
                    // `tco.blocks` are bound once here rather than
                    // inlined into each `if`/else arm.
                    let tco_ctx := tco.ctx in
                    let tco_blocks := tco.blocks in
                    let all_blocks0 := if main_io_unit then zero_return_blocks tco_blocks else if needs_io_unwrap then unwrap_io_return_blocks tco_blocks 0 else tco_blocks in
                    // Drops run after every ret rewrite (TCO, the IO
                    // unwrap) so they land on real exits. A TCO-rewritten
                    // def emits none: the loop-carried value belongs to
                    // the next iteration.
                    let drops : List DropBinding := if tco.rewritten then List.empty else tco_ctx.drops in
                    let all_blocks := insert_drops_before_rets drops all_blocks0 in
                    let main_func := LLVMFunction.mk fn_name llvm_params LLVMType.i64_ all_blocks (dbg_loc_of_body body) in
                    { ctx := tco_ctx, funcs := (List.cons main_func funcs_r), globals := globals_r, externs := List.empty }
            },
    }

/// Compile a list of canonical Defs to LLVM functions.
#[partial]
def compile_db_def_list (c : CodegenCtx) (defs : List Checked.Def) : DefResult := match defs {
    // Trailing comma load-bearing -- see `build_get_env_instrs`'s doc
    // comment above for why.
    List.empty => { ctx := c, funcs := List.empty, globals := List.empty, externs := List.empty },
    List.cons d rest =>
        match compile_db_def_ir c d {
            { ctx := ctx_d, funcs := funcs_d, globals := globals_d, externs := externs_d } =>
                match compile_db_def_list ctx_d rest {
                    { ctx := ctx_rest, funcs := funcs_rest, globals := globals_rest, externs := externs_rest } =>
                        { ctx := ctx_rest, funcs := (List.append funcs_d funcs_rest), globals := (List.append globals_d globals_rest), externs := (List.append externs_d externs_rest) }
                },
        },
}

/// The triple a codegen entry point with no target to be told about writes
/// into the module header.
///
/// It reaches no artifact a user builds: every production path is told its
/// target by the CLI (`--target`, resolved by `llvm.target.TargetSpec`,
/// threaded through `compile_loaded_modules_to_ir_with_debug` and
/// `compile_db_module_with_debug`). What it does serve is the
/// arity-preserving wrappers below and their several hundred single-purpose
/// test call sites, none of which is about a target -- hence a constant
/// rather than a `clang -dumpmachine` fork per module.
def default_triple : String := "x86_64-unknown-linux-gnu"

/// Compile a list of canonical Defs to a complete LLVM module.
#[partial]
def compile_db_decls_ir (defs : List Checked.Def) : LLVMModule :=
    compile_db_decls_ir_with_debug defs Option.none List.empty

/// `compile_db_decls_ir`, with DWARF debug info (one location per
/// top-level def, from the `Term.ctx` wrapper on its body -- see
/// `dbg_loc_of_body`). A sibling function rather than new params on
/// `compile_db_decls_ir` itself: that function has ~90 existing
/// single-argument call sites across the test suite, all of which would
/// otherwise need updating for a feature they don't exercise.
/// `source_path` is the `.mo` file debug info is being generated for
/// (`Option.none` disables debug info entirely, matching plain
/// `compile_db_decls_ir` exactly); `debug_files` is the per-module file
/// table for `!DIFile` attribution (`LLVMModule.debug_files`).
#[partial]
def compile_db_decls_ir_with_debug (defs : List Checked.Def) (source_path : Option String) (debug_files : List (Pair String String)) : LLVMModule :=
    let arities := build_arity_table defs in
    let extern_wrappers := build_extern_wrapper_table defs in
    match compile_db_def_list (empty_ctx arities str_map_empty str_map_empty extern_wrappers str_map_empty) defs {
        { ctx := _, funcs := compiled_funcs, globals := compiled_globals, externs := compiled_exts } =>
            let funcs := ren_main_and_wrap compiled_funcs in
            let extra_decls := extern_declarations compiled_exts in
            let all_decls := List.append runtime_declarations extra_decls in
            LLVMModule.mk default_triple compiled_globals funcs all_decls source_path debug_files,
    }

/// Compile a list of Decl to a complete LLVM module.
/// Extracts def_d and inductive_d entries, compiles constructors and defs.
#[partial]
def compile_db_module (decl_list : List Checked.Decl) : LLVMModule :=
    compile_db_module_with_debug decl_list Option.none List.empty default_triple

/// `compile_db_module`, with DWARF debug info -- see
/// `compile_db_decls_ir_with_debug`'s own doc comment for why this is a
/// sibling function rather than new params on `compile_db_module`.
///
/// `triple` is what the module header records as its target. llc reads it
/// when no `-mtriple` is passed, so for a target whose spelling llc already
/// accepts the header IS the target selection -- see
/// `llvm/src/target.mo`.
#[partial]
pub def compile_db_module_with_debug (decl_list : List Checked.Decl) (source_path : Option String) (debug_files : List (Pair String String)) (triple : String) : LLVMModule :=
    compile_db_module_ownership decl_list Option.none List.empty source_path debug_files triple

/// `compile_db_module_with_debug` with a whole-program ownership verdict.
/// The default build passes `ownership_tables_empty` through the sibling
/// above; only an ownership build reaches `Option.some`, so no analysis or
/// drop emission happens on the default path.
#[partial]
pub def compile_db_module_with_ownership (decl_list : List Checked.Decl) (tables : OwnershipTables) (source_path : Option String) (debug_files : List (Pair String String)) (triple : String) : LLVMModule :=
    compile_db_module_ownership decl_list (Option.some tables) List.empty source_path debug_files triple

/// `compile_db_module_with_debug` for a program whose listed `#[kernel]`
/// defs were compiled through MLIR: each gets its host stub, and the link
/// must supply the kernel objects (`ctx_with_kernels`).
#[partial]
pub def compile_db_module_with_kernels (decl_list : List Checked.Decl) (kernels : List (Pair String KernelAbi)) (source_path : Option String) (debug_files : List (Pair String String)) (triple : String) : LLVMModule :=
    compile_db_module_ownership decl_list Option.none kernels source_path debug_files triple

#[partial]
def compile_db_module_ownership (decl_list : List Checked.Decl) (tables : Option OwnershipTables) (kernels : List (Pair String KernelAbi)) (source_path : Option String) (debug_files : List (Pair String String)) (triple : String) : LLVMModule :=
    let defs : List Checked.Def := extract_defs decl_list in
    let inds : List Checked.Inductive := extract_inductives decl_list in
    let structs : List Checked.Struct := extract_structs decl_list in
    // Structs feed the ARITY and TYPE-LEVEL tables only -- see
    // `collect_struct_ctor_claims`' own doc comment for why a struct's
    // `mk` must be arity-known (a value-position `Point.mk` reference)
    // while staying out of the tag map (its allocation's tag comes from
    // the bare-name tier, exactly as a struct literal's does).
    let ctor_tags := build_constructor_tag_map inds in
    let ctor_arities := build_constructor_arity_map_with_structs inds structs in
    let ctor_funcs := compile_db_inductive_decls inds ctor_tags in
    let arities := build_arity_table defs in
    let extern_wrappers := build_extern_wrapper_table defs in
    let type_levels := build_type_level_table inds structs in
    let plain_ctx : CodegenCtx := ctx_with_kernels (ctx_with_inductives (empty_ctx arities ctor_tags ctor_arities extern_wrappers type_levels) (elim_inductives decl_list)) kernels in
    let base_ctx : CodegenCtx := match tables {
        Option.none => plain_ctx,
        Option.some t => ctx_with_ownership plain_ctx t,
    } in
    let drop_funcs : List LLVMFunction := match tables {
        Option.none => List.empty,
        Option.some t => compile_drop_functions base_ctx (TargetKind.is_wasm (TargetKind.of_triple triple)) inds t,
    } in
    match compile_db_def_list base_ctx defs {
        { ctx := _, funcs := compiled_funcs, globals := compiled_globals, externs := compiled_exts } =>
            // Prepend the GENERATED runtime natives (`codegen/
            // runtime.mo`) -- ordinary `define`s in this same module,
            // called by the native wrappers `native_runtime_fn_name`
            // wires. They deliberately carry no matching `declare` (see
            // `runtime_declarations`' own note on the redefinition
            // error that would cause).
            let all_funcs := List.append runtime_native_functions (List.append ctor_funcs (List.append drop_funcs compiled_funcs)) in
            let funcs := ren_main_and_wrap all_funcs in
            let extra_decls := extern_declarations compiled_exts in
            let ownership_on : Bool := match tables {
                Option.none => false,
                Option.some _ => true,
            } in
            let all_decls := List.append (runtime_declarations_for_with_ownership (TargetKind.of_triple triple) ownership_on) extra_decls in
            LLVMModule.mk triple compiled_globals funcs all_decls source_path debug_files,
    }

/// Builds the per-extern `declare <ret> @<link>(<param types>)` entries
/// for every `ExternInfo` the per-def wrapper emitted. Each entry feeds
/// `LLVMModule.declarations`, which `emit_module` prints in the
/// `declare` block alongside the hard-coded `runtime_declarations`.
/// Defs whose true ABI matches `runtime.c`'s already-declared symbols
/// (e.g. `String.concat` → `monad_string_concat`) double-declare
/// harmlessly — `llc` accepts duplicate `declare`s and dedups them
/// during linking.
#[partial]
def extern_declarations (exts : List ExternInfo) : List LLVMDeclaration :=
    extern_declarations_dedup exts List.empty

/// Dedupe by C SYMBOL: two `#[extern "c"]` defs may bind one symbol (the
/// same libc function declared once with a `Ptr` and once with a buffer
/// type). `llc` rejects a repeated `declare` of the same name as an
/// "invalid redefinition", so emit each symbol once. C has one signature
/// per symbol, so keeping the first declaration is correct; a genuinely
/// incompatible second use is caught at the call, not here.
#[partial]
def extern_declarations_dedup (exts : List ExternInfo) (seen : List String) : List LLVMDeclaration :=
    match exts {
        List.empty => List.empty,
        List.cons hd tl =>
            match hd {
                ExternInfo.mk link_name _pt _rt _w _b _bp =>
                    if List.contains_by String.beq link_name seen
                    then extern_declarations_dedup tl seen
                    else List.cons (extern_declaration_one hd) (extern_declarations_dedup tl (List.cons link_name seen)),
            },
    }

#[partial]
def extern_declaration_one (ext : ExternInfo) : LLVMDeclaration :=
    match ext {
        ExternInfo.mk link_name param_tys ret_ty _wrap_raw_io _ret_is_bool _buf_payload =>
            let ret_str := show_llvm_type ret_ty in
            let param_strs := List.map show_llvm_type param_tys in
            LLVMDeclaration.mk link_name param_strs ret_str,
    }

/// Compile a list of canonical InductConstructors to LLVM constructor wrapper functions.
/// `ctor_tags` -- see `build_constructor_tag_map`'s own doc comment;
/// looked up by the constructor's composite bare#arity key (the
/// wrapper's own param count is the constructor's field count) -- falls
/// back to tag 0 for anything not found (shouldn't happen for a real
/// reachable inductive, since `ctor_tags` is built from this exact same
/// `List Inductive`; matches this file's other "absent from the table"
/// fallbacks, e.g. `ctx_lookup_arity`'s own doc comment).
#[partial]
def compile_db_inductive_constructors (type_name : String) (constructors : List Checked.InductConstructor) (ctor_tags : HashMap String I64) : List LLVMFunction := match constructors {
    List.empty => List.empty,
    List.cons c rest =>
        match c {
            Checked.InductConstructor.mk name params typ =>
                // `name` is only ever the constructor's own bare name
                // (e.g. "of_bytes"), not qualified with its enclosing
                // type -- two unrelated Inductives whose constructors
                // happen to share a name (common across a big prelude:
                // "of_bytes", "of_list", ...) previously compiled to the
                // exact same LLVM function name
                // ("monad_ctor_of_bytes"), an "invalid redefinition of
                // function" link error the moment more than one such
                // type was compiled into the same module (e.g. compiling
                // any real file, which always pulls in every loaded
                // module's declarations via compile_loaded_modules_to_ir,
                // not just the ones actually used).
                let name_str := name_path_to_str name in
                let qualified_name := type_name ++ "_" ++ name_str in
                let field_count := count_db_params params 0 in
                // Composite bare#arity key -- this wrapper's own param
                // count is exactly the constructor's field count, so the
                // tag embedded here agrees with what saturated
                // allocations and match dispatch compute for the same
                // constructor (see `constructor_tag_at`). The bare tier
                // underneath only answers a single-arity bare name; its
                // -1 ambiguity sentinel degrades to 0 (these wrappers
                // are vestigial -- nothing in codegen calls them -- so
                // the tag is documentation, kept consistent anyway).
                let tag := match str_map_lookup (ctor_composite_key name_str field_count) ctor_tags {
                    Option.some t => t,
                    Option.none =>
                        match str_map_lookup name_str ctor_tags {
                            Option.some t => if I64.gt t (-1) then t else 0,
                            Option.none => 0,
                        },
                } in
                let func := compile_constructor_decl qualified_name field_count tag in
                List.cons func (compile_db_inductive_constructors type_name rest ctor_tags)
        }
}

/// Compile a single canonical Inductive to LLVM constructor wrapper functions.
#[partial]
def compile_db_inductive (ind : Checked.Inductive) (ctor_tags : HashMap String I64) : List LLVMFunction := match ind {
    Checked.Inductive.mk name params typ constructors attrs _vis =>
        compile_db_inductive_constructors (name_path_to_str name) constructors ctor_tags
}

/// Compile a list of canonical Inductives to LLVM constructor wrapper functions.
#[partial]
def compile_db_inductive_decls (ind_decls : List Checked.Inductive) (ctor_tags : HashMap String I64) : List LLVMFunction := match ind_decls {
    List.empty => List.empty,
    List.cons ind rest =>
        let funcs := compile_db_inductive ind ctor_tags in
        List.append funcs (compile_db_inductive_decls rest ctor_tags)
}

/// One `drop_<T>(i64 %obj)` per Owned inductive (ownership-regions-memory
/// O4). Tag dispatch is an `icmp_eq`/`branch` chain (the IR has no
/// `switch`); every field whose type is Owned is dropped recursively,
/// `Copy`/Region/opaque fields are skipped (they leak, which is safe while
/// Boehm is linked), and the cell itself is freed last.
///
/// A nullary constructor -- which the verdict excludes from Owned types as
/// its own defence -- jumps straight to `ret void`: those values are
/// `g_nullary` singletons and must never reach `monad_owned_free`.
#[partial]
///
/// `wasm` picks the free's IR return type: `monad_owned_free` is `rt_void`,
/// which is `void` natively and the i64 word on the wasm profiles.
pub def compile_drop_functions (c : CodegenCtx) (wasm : Bool) (inds : List Checked.Inductive) (tables : OwnershipTables) : List LLVMFunction := match inds {
    List.empty => List.empty,
    List.cons ind rest =>
        let here := compile_drop_function c wasm ind tables in
        List.append here (compile_drop_functions c wasm rest tables)
}

def compile_drop_function (c : CodegenCtx) (wasm : Bool) (ind : Checked.Inductive) (tables : OwnershipTables) : List LLVMFunction := match ind {
    Checked.Inductive.mk name _params _typ ctors _attrs _vis =>
        let full : String := show_name_path name in
        match str_map_lookup full tables.owned {
            Option.none => List.empty,
            Option.some drop_name => List.cons (build_drop_function c wasm drop_name name ctors tables) List.empty,
        },
}

#[partial]
def build_drop_function (c : CodegenCtx) (wasm : Bool) (drop_name : String) (ind_name : NamePath) (ctors : List Checked.InductConstructor) (tables : OwnershipTables) : LLVMFunction :=
    if List.is_empty ctors then
        let empty_fn : LLVMBasicBlock := LLVMBasicBlock.mk "entry" [LLVMInstruction.ret LLVMValue.void_val] in
        LLVMFunction.mk drop_name [ParamPair.mk "p0" LLVMType.i64_] LLVMType.void [empty_fn] Option.none
    else
        let entry : LLVMBasicBlock := LLVMBasicBlock.mk "entry" [
            LLVMInstruction.assign "dtag" (LLVMValue.call "monad_get_tag" LLVMType.i64_ [LLVMValue.parm_ 0] false),
            LLVMInstruction.jump "check_0",
        ] in
        let checks : List LLVMBasicBlock := build_drop_checks c ind_name ctors tables 0 List.empty in
        let tails : List LLVMBasicBlock := [
            LLVMBasicBlock.mk "drop_default" [LLVMInstruction.jump "drop_cell"],
            LLVMBasicBlock.mk "drop_cell" [
                owned_free_call wasm,
                LLVMInstruction.ret LLVMValue.void_val,
            ],
            LLVMBasicBlock.mk "drop_void" [LLVMInstruction.ret LLVMValue.void_val],
        ] in
        let blocks : List LLVMBasicBlock := List.append [entry] (List.append checks tails) in
        LLVMFunction.mk drop_name [ParamPair.mk "p0" LLVMType.i64_] LLVMType.void blocks Option.none

/// The drop glue's `monad_owned_free(%p0)`, typed as the runtime declares it.
def owned_free_call (wasm : Bool) : LLVMInstruction :=
    if wasm
    then LLVMInstruction.assign "freed" (LLVMValue.call "monad_owned_free" LLVMType.i64_ [LLVMValue.parm_ 0] false)
    else LLVMInstruction.call_void (LLVMValue.call "monad_owned_free" LLVMType.void [LLVMValue.parm_ 0] false)

#[partial]
def build_drop_checks (c : CodegenCtx) (ind_name : NamePath) (ctors : List Checked.InductConstructor) (tables : OwnershipTables) (i : I64) (acc : List LLVMBasicBlock) : List LLVMBasicBlock :=
    match ctors {
        List.empty => acc,
        List.cons ctor rest =>
            let check_label := String.concat "check_" (I64.to_string i) in
            let free_label := String.concat "free_" (I64.to_string i) in
            let cmp_temp := String.concat "dcmp" (I64.to_string i) in
            let next_label := if List.is_empty rest then "drop_default" else String.concat "check_" (I64.to_string (i + 1)) in
            let tag := ctor_tag_of c ind_name ctor in
            let check_block : LLVMBasicBlock := LLVMBasicBlock.mk check_label [
                LLVMInstruction.assign cmp_temp (LLVMValue.icmp_eq (LLVMValue.var_ "dtag") (LLVMValue.int_ tag)),
                LLVMInstruction.branch (LLVMValue.var_ cmp_temp) free_label next_label,
            ] in
            let free_block := build_drop_free_block free_label ctor tables in
            build_drop_checks c ind_name rest tables (i + 1) (List.append acc [check_block, free_block]),
    }

#[partial]
def build_drop_free_block (label : String) (c : Checked.InductConstructor) (tables : OwnershipTables) : LLVMBasicBlock :=
    match c {
        Checked.InductConstructor.mk _name params _typ =>
            if List.is_empty params then LLVMBasicBlock.mk label [LLVMInstruction.jump "drop_void"]
            else LLVMBasicBlock.mk label (List.append (build_drop_field_instrs params tables 0 List.empty) [LLVMInstruction.jump "drop_cell"]),
    }

#[partial]
def build_drop_field_instrs (ps : List Checked.Param) (tables : OwnershipTables) (idx : I64) (acc : List LLVMInstruction) : List LLVMInstruction :=
    match ps {
        List.empty => acc,
        List.cons p rest =>
            match drop_fn_for_type tables p.type_ {
                Option.none => build_drop_field_instrs rest tables (idx + 1) acc,
                Option.some field_drop =>
                    let field_temp := String.concat "dfl" (I64.to_string idx) in
                    let get_instr := LLVMInstruction.assign field_temp
                        (LLVMValue.call "monad_get_field" LLVMType.i64_ [LLVMValue.parm_ 0, LLVMValue.int_ idx] false) in
                    let drop_instr := LLVMInstruction.call_void
                        (LLVMValue.call field_drop LLVMType.void [LLVMValue.var_ field_temp] false) in
                    build_drop_field_instrs rest tables (idx + 1) (List.append acc [get_instr, drop_instr]),
            },
    }

#[partial]
def ctor_tag_of (c : CodegenCtx) (ind_name : NamePath) (ctor : Checked.InductConstructor) : I64 :=
    match ctor {
        Checked.InductConstructor.mk name params _typ =>
            // The SAME tier order the allocation site uses
            // (`constructor_tag_owned`), so a constructor whose bare name
            // shadows a builtin (`pair`, `cons`, ...) gets the identical
            // tag here. A plain per-type map lookup would disagree with the
            // builtin override and make every drop of that constructor take
            // the `drop_default` arm (free the cell, skip its fields).
            let bare : String := bare_name_string (show_name_path name) in
            let arity := count_db_params params 0 in
            constructor_tag_owned c bare (Option.some ind_name) arity,
    }

/// Compile an inductive type constructor to an LLVM wrapper function.
/// Generates: define i64 @monad_ctor_<name>(i64 %p0, i64 %p1, ...) {
///   entry:
///     %ctemp = alloc_constructor(%p0, %p1, ...)
///     ret i64 %ctemp
/// }
/// Matches Rust reference: llvm-codegen/src/codegen/constructors.rs:38-82
#[partial]
def compile_constructor_decl (con_name : String) (field_count : I64) (tag : I64) : LLVMFunction :=
    let params := build_constructor_params field_count in
    let fields := build_param_fields field_count in
    let alloc_val := LLVMValue.alloc_constructor tag fields in
    let assign_instr := LLVMInstruction.assign "ctemp" alloc_val in
    let ret_instr := LLVMInstruction.ret (LLVMValue.var_ "ctemp") in
    let entry_block := LLVMBasicBlock.mk "entry" (List.cons assign_instr (List.cons ret_instr List.empty)) in
    let func_name := String.concat "monad_ctor_" con_name in
    LLVMFunction.mk func_name params LLVMType.i64_ (List.cons entry_block List.empty) Option.none

#[partial]
def build_constructor_params (count : I64) : List ParamPair :=
    build_params_from count 0

#[partial]
def build_params_from (count : I64) (idx : I64) : List ParamPair :=
    if idx == count then List.empty
    else
        let name := String.concat "p" (I64.to_string idx) in
        List.cons (ParamPair.mk name LLVMType.i64_) (build_params_from count (idx + 1))

#[partial]
def build_param_fields (count : I64) : List LLVMValue :=
    build_fields_from count 0

#[partial]
def build_fields_from (count : I64) (idx : I64) : List LLVMValue :=
    if idx == count then List.empty
    else List.cons (LLVMValue.parm_ idx) (build_fields_from count (idx + 1))

/// The allocator symbol a constructor allocation must use: the owned path
/// when the whole-program verdict says Owned, the GC/region path otherwise.
/// One helper for every constructor-allocation site, so a value can never be
/// allocated by one path and freed by the other.
def ctor_alloc_fn (c : CodegenCtx) (name : Identifier) (owner : Option NamePath) (arity : I64) : String :=
    match c.ownership {
        Option.none => "alloc_constructor",
        Option.some tables => alloc_fn_for_ctor tables name owner arity,
    }

/// Bind a parameter, attaching a drop when the current def's plan names it.
/// Params are always bound in the entry block, so they dominate every exit.
def bind_param_with_plan (c : CodegenCtx) (name : Identifier) (val : LLVMValue) : CodegenCtx :=
    match c.drop_plan {
        Option.none => ctx_bind_local c name val,
        Option.some plan =>
            match drop_plan_for plan name {
                Option.some drop_fn => ctx_bind_local_drop c name val drop_fn,
                Option.none => ctx_bind_local c name val,
            },
    }

/// The same decision for a `let` binder, gated on the binding being in the
/// entry block (`branch_depth == 0`) and the initializer being a FRESH
/// constructor allocation. An alias `let y := x` must never be dropped: the
/// source binder still owns the value, and freeing it through `y` would be a
/// double free.
def bind_let_with_plan (c : CodegenCtx) (name : Identifier) (val : LLVMValue) (fresh_ctor : Bool) : CodegenCtx :=
    if Bool.not fresh_ctor || Bool.not (I64.beq c.branch_depth 0) then ctx_bind_local c name val
    else
        match c.drop_plan {
            Option.none => ctx_bind_local c name val,
            Option.some plan =>
                match drop_plan_for plan name {
                    Option.some drop_fn => ctx_bind_local_drop c name val drop_fn,
                    Option.none => ctx_bind_local c name val,
                },
        }

/// Is this initializer a fresh constructor allocation (as opposed to a
/// variable alias or a call result)? `Term.con`, or an application spine
/// headed by a constructor name that is not shadowed by a local.
#[partial]
def term_is_fresh_ctor (c : CodegenCtx) (t : Term) : Bool :=
    match t {
        Term.con _ => true,
        Term.ctx _ inner => term_is_fresh_ctor c inner,
        Term.app _ _ =>
            match spine_head_name t {
                Option.none => false,
                Option.some s =>
                    let nm : Identifier := Identifier.id s in
                    is_constructor_var c s && not_a_local c nm,
            },
        _ => false,
    }

def not_a_local (c : CodegenCtx) (nm : Identifier) : Bool :=
    match ctx_lookup_local c nm {
        Option.none => true,
        Option.some _ => false,
    }

/// Starts a fresh top-level def's own body with an EMPTY `locals` list
/// (`ctx_reset_locals`) before binding its params -- the SAME
/// cross-function-leak protection `compile_db_lam_ir` already has for a
/// lifted lambda's own body, just missing here at the TOP-LEVEL DEF
/// boundary. Without this, `locals` accumulates every param/match-field/
/// let-binding name from EVERY previously-compiled def in the same
/// `compile_db_def_list` pass, forever -- `ctx_lookup_local` is checked
/// BEFORE `is_constructor_var` in `compile_db_term_ir`'s `Term.var` arm,
/// so a later def whose body happens to reference an identifier with
/// the SAME NAME as some ancient, unrelated local (any single-letter
/// param name, or a constructor name like `none` that also happens to
/// be some earlier def's OWN pattern-bound field name) silently resolves
/// to that stale, cross-function SSA value instead of its own intended
/// meaning. Confirmed as a real, previously-undiagnosed bug via
/// `bootstrap compile cli/src/main.mo monad`'s own self-compile
/// (`init/lib.mo`'s `List.get`, ~1700 defs into the reachable set):
/// its own `empty => none` match arm resolved to a `%tN` SSA value left
/// over from an entirely different, much-earlier-compiled def
/// (`params_for_names_attrs`) -- `llc: use of undefined value '%tN'`
/// (a cross-function reference, always invalid). No `ctx_restore_locals`
/// counterpart needed here (unlike the lambda case): each top-level def
/// in `compile_db_def_list`'s sequence is independent, not nested inside
/// another's compilation, so there's no "outer" locals to restore
/// afterward -- the NEXT def's own `bind_params_in_ctx_db` call resets
/// again before adding its own params.
#[partial]
def bind_params_in_ctx_db (c : CodegenCtx) (params : List Checked.Param) : CodegenCtx :=
    bind_params_with_idx_db (ctx_reset_locals c) params 0

#[partial]
def bind_params_with_idx_db (c : CodegenCtx) (params : List Checked.Param) (idx : I64) : CodegenCtx := match params {
    List.empty => c,
    List.cons p rest =>
        let c1 := bind_param_with_plan c (param_name_db p) (LLVMValue.parm_ idx) in
        bind_params_with_idx_db c1 rest (idx + 1),
}

/// Count the number of fields in a Checked.Param list.
#[partial]
def count_db_params (params : List Checked.Param) (n : I64) : I64 := match params {
    List.empty => n,
    List.cons p rest => count_db_params rest (n + 1),
}

/// Collapses functions with a duplicate NAME to their first occurrence
/// -- needed because `build_closure_shim_func` (above) is a pure,
/// deterministic function of `(real_name, arity)`, so every call site
/// that boxes the SAME top-level def as a first-class value emits a
/// byte-identical shim, which would otherwise be a duplicate LLVM
/// symbol definition (`llc`/`clang` link error). Run once, over the
/// WHOLE module's assembled function list, rather than tracking "have I
/// already emitted a shim for X" through `CodegenCtx` (which would
/// touch every one of the dozens of call sites that construct/pattern-
/// match it) -- the cost is a negligible amount of duplicate (never-
/// emitted-to-`.ll`) shim generation during compilation; shims are
/// single-block, 2-instruction functions, cheap to regenerate.
/// `seen` is a `str_map` set, not a `List` scanned with
/// `list_contains_str`. The list form was O(F^2) `String.beq` over the
/// WHOLE module's function list, and F counts every shim, not just the
/// 3004 functions that survive dedup in a self-compile. The comment above
/// calls the cost negligible -- that judgement is about regenerating
/// duplicate shims, which is cheap, not about finding them, which was not.
/// Same shape and same cure as `names_of_decls` (`2c87e87`, -65%).
///
/// First occurrence still wins and order is still preserved, which is the
/// property `validate_no_colliding_def_symbols` and `build_def_name_map`
/// are reasoning about. `str_map_lookup`/`str_map_insert` compare with
/// `bucket_lookup_str`'s native `String.beq`, exactly what
/// `list_contains_str` used, so no comparison semantics change.
#[partial]
def dedup_funcs_by_name (funcs : List LLVMFunction) : List LLVMFunction :=
    dedup_funcs_by_name_go funcs str_map_empty

#[partial]
def dedup_funcs_by_name_go (funcs : List LLVMFunction) (seen : HashMap String Bool) : List LLVMFunction := match funcs {
    List.empty => List.empty,
    List.cons f rest =>
        match f {
            LLVMFunction.mk name params ret_ty blocks dbg_loc =>
                match str_map_lookup name seen {
                    Option.some _ => dedup_funcs_by_name_go rest seen,
                    Option.none =>
                        List.cons f (dedup_funcs_by_name_go rest (str_map_insert name true seen)),
                },
        },
}

// --- Gate: no two definitions may share one LLVM symbol -------------
//
// `dedup_funcs_by_name` (below) exists to collapse byte-identical
// closure shims, and it cannot tell one of those from two genuinely
// different defs -- it keeps the first and drops the rest, silently.
// `build_def_name_map` does the same thing one stage earlier, keeping
// the last. Qualification makes a collision between two SOURCE defs
// impossible; this gate is what makes that a checked property rather
// than an argument, and it also catches the cases qualification does
// not cover on its own: a synthesized name clashing with a source one,
// or either clashing with a runtime symbol.
//
// Structurally identical definitions are rejected too. One of them is
// still being dropped, and "identical today" is not a property anything
// maintains.

// --- Gate: every called symbol must actually exist -----------------
//
// A reference that resolves to no `define`/`declare` is not caught
// anywhere in this pipeline: it renders happily into the `.ll` and dies
// at `llc` with `undefined value '@x'` -- at the END of a 15-25 minute
// self-compile, naming one symbol and no call site. Since every name
// this backend emits now goes through `def_symbol_name`/`ref_symbol_
// name`, a single mismatch between those two ends does exactly that,
// which makes this the difference between a seconds-long iteration and
// a half-hour one.

/// When the user's main has no params, add an `args` param so the C runtime
/// can pass the command-line argument list. If main already has params (e.g.,
/// `def main (args : List String) : I64`), keep them as-is.
#[partial]
def ren_main_and_wrap (funcs : List LLVMFunction) : List LLVMFunction :=
    rename_main (dedup_funcs_by_name funcs)

#[partial]
def has_main (funcs : List LLVMFunction) : Bool := match funcs {
    List.empty => false,
    List.cons f rest =>
        match f {
            LLVMFunction.mk name params ret_ty blocks dbg_loc =>
                if String.beq name "main" then true
                else has_main rest,
        },
}

/// When the user's main has no params, add an `args` param (List String from C runtime).
/// If main already has params (user wrote `def main (args : List String)`), keep them.
/// `dbg_loc` (main's own debug-info location, if any) is threaded through
/// unchanged into the renamed function -- the rename must not silently
/// drop it, since `main`/`main_monad` is exactly the function a user is
/// most likely to want a real source line for.
#[partial]
def rename_main (funcs : List LLVMFunction) : List LLVMFunction := match funcs {
    List.empty => List.empty,
    List.cons f rest =>
        match f {
            LLVMFunction.mk name params ret_ty blocks dbg_loc =>
                if String.beq name "main"
                then
                    let main_params := ensure_main_params params in
                    List.cons (LLVMFunction.mk "main_monad" main_params ret_ty blocks dbg_loc) (rename_main rest)
                else if ends_with_main name then
                    // For module-qualified main functions, always rename to just "main_monad"
                    // The runtime expects this exact name
                    let main_params := ensure_main_params params in
                    List.cons (LLVMFunction.mk "main_monad" main_params ret_ty blocks dbg_loc) (rename_main rest)
                else
                    List.cons f (rename_main rest),
        },
}

/// If main has no params, add a synthetic `args` param (List String from C runtime).
/// If main already has params (user wrote `def main (args : List String)`), keep them.
#[partial]
def ensure_main_params (params : List ParamPair) : List ParamPair := match params {
    List.empty => List.cons (ParamPair.mk "args" LLVMType.i64_) List.empty,
    List.cons x y => params,
}

// === De Bruijn (canonical) def compilation ===

/// `test_runtime_decls_i64_convention`'s data-level half: no
/// declaration's parameter or return type string is `i8*`. Walks the
/// `LLVMDeclaration` values directly rather than scanning rendered
/// text -- `emit_module`'s type-definitions block (`%Closure = type {
/// %Header, i8*, ... }`) and function bodies (`inttoptr ... to i8*`,
/// `load i8, i8* ...`) legitimately contain `i8*` and would make a
/// whole-module text scan false-positive.
#[partial]
def decls_have_no_i8_star (ds : List LLVMDeclaration) : Bool :=
    match ds {
        List.empty => true,
        List.cons d rest =>
            match d {
                LLVMDeclaration.mk _name params ret_ty =>
                    if String.beq ret_ty "i8*" then false
                    else if strs_have_no_i8_star params then decls_have_no_i8_star rest
                    else false,
            },
    }

#[partial]
def strs_have_no_i8_star (ss : List String) : Bool :=
    match ss {
        List.empty => true,
        List.cons s rest =>
            if String.beq s "i8*" then false else strs_have_no_i8_star rest,
    }

/// A hand-built single-field Checked.Param -- the fixture shape for the
/// composite-keying test below (see `point_ind` in lang/tests/infer_tests.mo
/// for the source of the pattern).
// === Multi-module compilation ===

/// Compile all loaded modules to a single LLVM module.
/// All declarations from all modules are compiled together with fully qualified names.
///
/// `verbose` (passed through from `compile_file`'s own `--verbose`/`-v`
/// flag) gates the per-stage progress printlns inside this function —
/// the module-count / def-count / reachable-count numbers were
/// unconditionally printed on every compile before, drowning real output
/// (`cli/src/main.mo`'s own compile-file progress markers, link failures,
/// the user's program output) in low-value noise.
#[partial]
pub def compile_loaded_modules_to_ir (loaded : LoadedModules) (verbose : Bool) : IO (Result CodegenError LLVMModule) :=
    compile_loaded_modules_to_ir_with_debug loaded verbose Option.none default_triple

/// One `(module path string, file path)` pair per loaded module -- the
/// `!DIFile` attribution table (`LLVMModule.debug_files`). Keyed by the
/// same `show_module_path` string a function name's `<module>::<def>`
/// prefix uses, which is what `llvm.ir`'s `module_file_ref`
/// looks up. Built in module order so `!DIFile` id assignment is
/// reproducible run to run.
///
/// `root` is the resolved toolchain root, and every path under it loses
/// that prefix (`drop_root_prefix` below). Without it the path reaches the
/// IR -- `llvm_split_path` (llvm/src/ir.mo) takes it verbatim into
/// `!DIFile(directory: ...)` -- so two byte-identical toolchain roots, which
/// share one cache key because they are the same bytes, would still write
/// two different artifacts for it.
#[partial]
def module_file_pairs (root : Option String) (mods : List ModuleInfo) (acc : List (Pair String String)) : List (Pair String String) := match mods {
    List.empty => acc,
    List.cons m rest => module_file_pairs root rest (List.append acc (List.cons (Pair.pair (show_module_path m.path) (drop_root_prefix root (Path.to_string m.file_path))) List.empty)),
}

/// `p` with the toolchain root's prefix removed, and unchanged when it is
/// not under that root -- which is every path in a checkout, so this is
/// the identity for a local build and changes only the installed case.
///
/// Relative-to-the-root is deliberately not spelled as a `../`-style
/// rebase: the goal is a path that is the same string on two machines, not
/// one that resolves.
def drop_root_prefix (root : Option String) (p : String) : String :=
    match root {
        Option.none => p,
        Option.some r => drop_prefix (String.concat r "/") p
    }

def drop_prefix (prefix : String) (p : String) : String :=
    if String.starts_with prefix p
    then String.slice p (String.length prefix) (String.length p - String.length prefix)
    else p

/// Post-load Term→Term pass: rewrite every ANNOTATED
/// `Literal.struct_lit` (`{ field := value, ... : StructName }`) whose
/// annotation resolves to a registered inductive into a real `Term.con`
/// BEFORE elaboration. This is the same rewrite
/// `type_check_struct_lit` (`lang/typecheck/infer.mo`) performs on its
/// success path -- and it still will, for every def elaboration
/// succeeds on. This pass exists for the defs elaboration FAILS on:
/// `elaborate_module_decls_best_effort` (`lang/module.mo`) keeps the
/// ORIGINAL un-desugared decl on failure, and `compile`/`check` only
/// typecheck the TARGET file, so an annotated literal in a DEPENDENCY
/// module whose def fails elaborate for an unrelated reason survives
/// all the way to codegen, where `compile_lit_ir`'s struct arm is (at
/// best) a fail-fast crash and (at worst, historically) a silent
/// `void_val` miscompile. Un-annotated literals are LEFT alone (no way
/// to know the struct without an expected type) and stay caught by
/// `validate_no_surface_forms` with its actionable message;
/// `struct_update` is left too (it needs the base's type, which only
/// the checker's expected-type context supplies).
///
/// Runs on def BODIES only (`Decl.def_d`), mirroring exactly what
/// `validate_no_surface_forms` walks (`extract_defs`) -- the
/// gate this pass feeds. Scope rebuild afterwards is unnecessary: the
/// pass rewrites only term bodies, never decl shapes, so the scope
/// built from the pre-pass decls is bit-identical.
#[partial]
def desugar_struct_lits_decls (scope : Scope) (decl_list : List Decl) : List Decl := match decl_list {
    List.empty => List.empty,
    List.cons d rest =>
        List.cons (desugar_struct_lit_decl scope d) (desugar_struct_lits_decls scope rest),
}

#[partial]
def desugar_struct_lit_decl (scope : Scope) (d : Decl) : Decl := match d {
    Decl.def_d def_ => Decl.def_d (desugar_struct_lit_def scope def_),
    _ => d,
}

#[partial]
def desugar_struct_lit_def (scope : Scope) (d : Def) : Def := match d {
    Def.mk {name, typ, term := term_, constraints, attrs, vis, params, ..} =>
        Def.mk name typ (desugar_struct_lit_term scope term_) constraints attrs vis params,
}

/// The term-level rewrite. Structural traversal mirrors
/// `term_has_surface_form` (`codegen/validate.mo`) -- the same
/// positions, but rebuilding instead of probing. `Term.ctx` wrappers
/// are recursed into and PRESERVED (located `--debug` decls are
/// wrapped; "every site that rebuilds preserves", per Term.ctx's own
/// doc comment). Replacing a `Term.lit (Literal.struct_lit ...)`
/// node with `Term.con` moves the field-value terms in place inside
/// the same binder context, so de Bruijn indices are untouched -- no
/// shifting.
#[partial]
def desugar_struct_lit_term (scope : Scope) (t : Term) : Term := match t {
    Term.lam dbg typ body => Term.lam dbg (desugar_struct_lit_term scope typ) (desugar_struct_lit_term scope body),
    Term.pi b arg_ ret_ => Term.pi b (desugar_struct_lit_term scope arg_) (desugar_struct_lit_term scope ret_),
    Term.app fun_ arg_ => Term.app (desugar_struct_lit_term scope fun_) (desugar_struct_lit_term scope arg_),
    Term.ntv native => Term.ntv (desugar_struct_lit_native scope native),
    Term.con con_ => Term.con (desugar_struct_lit_con_node scope con_),
    Term.lit lit_ => desugar_struct_lit_lit scope lit_,
    Term.ctx loc inner => Term.ctx loc (desugar_struct_lit_term scope inner),
    _ => t,
}

/// The literal-level rewrite. Returns a `Term` (not a `Literal`)
/// because the whole point is that a resolvable struct literal stops
/// being a literal: `Term.lit (Literal.struct_lit ...)` in, `Term.con`
/// out. Non-struct literals recurse into their term children and are
/// rewrapped unchanged. A literal this pass can't resolve is rewrapped
/// too -- but its FIELD VALUES are still walked, so a resolvable
/// nested literal never rides an unresolvable outer one into codegen.
#[partial]
def desugar_struct_lit_lit (scope : Scope) (l : Literal) : Term := match l {
    Literal.struct_lit fields type_name =>
        match type_name {
            Option.some tn =>
                match desugar_struct_lit_con scope fields tn {
                    Option.some c => Term.con c,
                    Option.none => Term.lit (Literal.struct_lit (desugar_struct_lit_fields scope fields) type_name),
                },
            Option.none => Term.lit (Literal.struct_lit (desugar_struct_lit_fields scope fields) type_name),
        },
    Literal.struct_update base fields =>
        Term.lit (Literal.struct_update (desugar_struct_lit_term scope base) (desugar_struct_lit_fields scope fields)),
    Literal.if_ cond then_ else_ =>
        Term.lit (Literal.if_ (desugar_struct_lit_term scope cond) (desugar_struct_lit_term scope then_) (desugar_struct_lit_term scope else_)),
    Literal.match_ value cases =>
        Term.lit (Literal.match_ (desugar_struct_lit_term scope value) (desugar_struct_lit_cases scope cases)),
    _ => Term.lit l,
}

/// Try to resolve one annotated struct literal to its `Con`: head name
/// from the annotation, `scope_find_inductive`, first constructor's
/// params, `struct_lit_build_args` (which also substitutes declared
/// Checked.Param DEFAULTS for omitted fields), `Con.mk` -- mirroring
/// `type_check_struct_lit`'s success path minus the per-arg type
/// CHECK, which the subsequent elaborate pass performs on the Con
/// exactly as it would for a hand-written `Point.mk 1 2`.
/// `Option.none` = unresolvable (no head name / not registered / no
/// constructors): leave the literal for the checker and the
/// `validate_no_surface_forms` gate. Under `--debug` the located
/// parser wraps the annotation in `Term.ctx`; `type_head_name` peels that
/// itself since R10, so this call site no longer has to -- the peel that
/// used to sit here was the per-site obligation R10 removes.
#[partial]
def desugar_struct_lit_con (scope : Scope) (fields : List StructLitField) (tn : Term) : Option Con :=
    match type_head_name tn {
        Option.none => Option.none,
        Option.some sname =>
            let typ_np : NamePath := NamePath.mk (List.cons sname List.empty) in
            match scope_find_inductive typ_np scope {
                Result.err _ => Option.none,
                Result.ok ind =>
                    match ind {
                        Checked.Inductive.mk _ _ _ ctors _ _ =>
                            match ctors {
                                List.empty => Option.none,
                                List.cons ctor _ =>
                                    match ctor {
                                        Checked.InductConstructor.mk con_name params _ =>
                                            let args : List (Option Term) := struct_lit_build_args params fields in
                                            Option.some (Con.mk (struct_lit_con_name con_name) typ_np (List.length params) (desugar_opt_terms scope args)),
                                    },
                            },
                    },
            },
    }

/// A struct literal's own FIELD VALUES may themselves hold struct
/// literals -- always walk them, even on the leave-the-literal-alone
/// fallback paths.
#[partial]
def desugar_struct_lit_fields (scope : Scope) (fields : List StructLitField) : List StructLitField := match fields {
    List.empty => List.empty,
    List.cons f rest =>
        match f {
            StructLitField.mk fname fvalue =>
                List.cons (StructLitField.mk fname (desugar_struct_lit_term scope fvalue)) (desugar_struct_lit_fields scope rest),
        },
}

#[partial]
def desugar_struct_lit_cases (scope : Scope) (cases : List MatchCase) : List MatchCase := match cases {
    List.empty => List.empty,
    List.cons c rest =>
        match c {
            MatchCase.mk cname cargs cbody cfp ctn =>
                List.cons (MatchCase.mk cname cargs (desugar_struct_lit_term scope cbody) cfp ctn) (desugar_struct_lit_cases scope rest),
        },
}

#[partial]
def desugar_struct_lit_native (scope : Scope) (n : Native) : Native := match n {
    Native.mk native_name num_args args => Native.mk native_name num_args (desugar_opt_terms scope args),
}

/// A `Con`'s own args can hold struct literals (a literal nested as
/// one ctor argument of another) -- walk filled slots, keep holes.
#[partial]
def desugar_struct_lit_con_node (scope : Scope) (c : Con) : Con := match c {
    Con.mk cname ctyp_name cnum_args cargs =>
        Con.mk cname ctyp_name cnum_args (desugar_opt_terms scope cargs),
}

#[partial]
def desugar_opt_terms (scope : Scope) (args : List (Option Term)) : List (Option Term) := match args {
    List.empty => List.empty,
    List.cons opt_ rest =>
        match opt_ {
            Option.some t => List.cons (Option.some (desugar_struct_lit_term scope t)) (desugar_opt_terms scope rest),
            Option.none => List.cons Option.none (desugar_opt_terms scope rest),
        },
}

/// The call-target gate's verdict, from the `missing` list the sub-timed
/// steps above already computed. (This gate used to live in
/// `validate_all_call_targets_defined`, `codegen/validate.mo`, whose
/// second call re-walked the whole module and re-probed every target --
/// running the gate TWICE, visible as a 314280ms self-compile.)
#[partial]
def gate_result (missing : List String) (m : LLVMModule) : Result CodegenError LLVMModule :=
    match missing {
        List.empty => Result.ok m,
        List.cons _ _ =>
            Result.err (CodegenError.undefined_symbols
                (String.concat "call to undefined symbol(s): "
                    (String.concat (join_semicolon_msgs (List.dedup_by (fn a b => String.beq a b) missing) "")
                        " -- a reference resolved to a name nothing defines; def_symbol_name and ref_symbol_name must agree"))),
    }

/// One `--verbose` line naming how many decls best-effort elaboration left
/// un-elaborated, plus the first few. Silent when there are none, so a clean
/// graph adds no noise.
#[partial]
def report_elab_failures (failed : List String) : IO Unit :=
    match failed {
        List.empty => return unit,
        List.cons _ _ =>
            println (String.concat "  elaborate_class: "
                (String.concat (I64.to_string (List.length failed))
                    (String.concat " decl(s) did not elaborate (kept un-elaborated): "
                        (List.intercalate ", " (take_first_n failed 5))))),
    }

/// Decl-name set of `decls`, for `reachable_elab_failures`.
#[partial]
def decl_name_set (decls : List Checked.Decl) (acc : HashMap String Bool) : HashMap String Bool :=
    match decls {
        List.empty => acc,
        List.cons d rest => decl_name_set rest (str_map_insert (checked_decl_display_name d) true acc),
    }

/// `name: message` for each decl in `failed`/`errors` (parallel lists, see
/// `BestEffortElab`) that elaboration gave up on and the program still
/// reaches. A failed decl codegen never reaches cannot affect the output, so
/// it does not block the build; one it does reach has fallen back to the
/// syntactic passes, which is where the silent miscompiles came from.
#[partial]
def reachable_elab_failures_go (failed : List String) (errors : List String) (names : HashMap String Bool) : List String :=
    match failed {
        List.empty => List.empty,
        List.cons f frest => match errors {
            List.empty => List.empty,
            List.cons e erest =>
                let rest : List String := reachable_elab_failures_go frest erest names in
                match str_map_lookup f names {
                    Option.some _ => List.cons e rest,
                    Option.none => rest,
                },
        },
    }

/// Hard error (no fallback) when a reachable decl did not elaborate.
///
/// UNCONDITIONAL since 2026-10-25 (standing checker-gaps Item 11): the
/// `strict`/`MONAD_STRICT_ELAB` switch this used to carry existed only
/// while the self-compile still had reachable decls failing on bare-name
/// collisions (55 swallowed, 34 reachable, per `codegen/validate.mo`'s
/// retired switch comment). Qualified-name resolution removed them, and the
/// re-measure reports `swallowed=0`; a swallowed decl is now a build error
/// on every pipeline that runs this gate (codegen, the test driver, `eval`).
#[partial]
pub def validate_reachable_elaborated (report : BestEffortElab) (reachable : List Checked.Decl) : Result CodegenError (List Checked.Decl) :=
    let bad : List String := reachable_elab_failures_go (best_effort_failed report) (best_effort_errors report) (decl_name_set reachable str_map_empty) in
    match bad {
        List.empty => Result.ok reachable,
        List.cons _ _ =>
            Result.err (CodegenError.elaboration (List.length bad)
                (List.intercalate "; " (take_first_n bad 5))),
    }

/// The first failing gate's result, else the second's.
#[partial]
pub def gate_then (first : Result CodegenError (List Checked.Decl)) (second : Result CodegenError (List Checked.Decl)) : Result CodegenError (List Checked.Decl) :=
    match first {
        Result.err _ => first,
        Result.ok _ => second,
    }

/// Three-gate form, for the native-table family: all three read the same
/// reachable decls and guard the same invariant (a runtime symbol has one
/// owner), so they belong on one rung rather than deepening the chain
/// further.
#[partial]
pub def gate_then3 (first : Result CodegenError (List Checked.Decl)) (second : Result CodegenError (List Checked.Decl)) (third : Result CodegenError (List Checked.Decl)) : Result CodegenError (List Checked.Decl) :=
    gate_then (gate_then first second) third

/// `lang`'s unresolved-class gate still reports text (the front end may not
/// name a codegen type); cross the mote boundary here.
#[partial]
def class_gate_result (r : Result String (List Checked.Decl)) : Result CodegenError (List Checked.Decl) :=
    match r {
        Result.ok ds => Result.ok ds,
        Result.err msg => Result.err (CodegenError.of_message msg),
    }

/// First `n`, for a report that must not print 4000 names.
#[partial]
def take_first_n (xs : List String) (n : I64) : List String :=
    if I64.lt n 1 then List.empty
    else match xs {
        List.empty => List.empty,
        List.cons x rest => List.cons x (take_first_n rest (n - 1)),
    }

/// Whether this build must emit a PLAIN-NAME symbol for each `#[export "c"]`
/// def.
///
/// Two conditions, one question: web has always needed the plain name for
/// `wasm-ld --export=`, and a cdylib needs it because `dlsym` finds only the
/// plain name. A native `bin` keeps the historical behaviour, so a library
/// declaring exports stays testable natively.
///
/// One predicate rather than the inline expression at each of the three sites
/// that ask (the reachability roots, the shim pairs and the ABI decisions):
/// the three must agree, and when they were three copies of one expression a
/// change to one was a silent mismatch between what was compiled and what was
/// exported.
#[partial]
def exports_plain_names (triple : String) (crate : CrateType) : Bool :=
    Bool.or (String.beq (TargetKind.name (TargetKind.of_triple triple)) "web")
        (Bool.not (CrateType.is_bin crate))

/// Emit the plain-name thunks behind `#[export "c"]`.
///
/// Every def is emitted under its module-qualified symbol
/// (`app.main::oak_mount`), but a wasm export has to carry the SOURCE name
/// the loader calls (`oak_mount`), and `wasm-ld --export=` cannot rename a
/// symbol. Each export therefore gets a shim under the export's own name that
/// forwards to the qualified def with the def's own parameter list -- the same
/// shape `compile_extern_def_wrapper_ir` uses for the import side, only in the
/// other direction.
///
/// WHAT the shim does with the returned word is `ExportReturn`'s decision
/// (`contract_emit.mo`), and it is passed in rather than re-derived here: the
/// contract is rendered from the SAME value, so the word a loader receives and
/// the shape the contract promises cannot disagree. They did, and the bug was
/// invisible to `monad check`: an `IO I64` export handed over its `IO.mk` box
/// pointer where the contract said `i64` (see `export_shim`).
///
/// Total by construction: `validate_export_defs` has already rejected a
/// duplicate name, an export named `main` (which `ren_main_and_wrap`
/// renames) and a def with no body, and every export is a reachability
/// root, so its qualified symbol is in the module. A pair whose target is
/// somehow absent emits no shim; the `--export=` flag then fails at link
/// naming the missing symbol rather than silently exporting nothing.
#[partial]
def add_export_shims (pairs : List (Pair String String))
    (returns : List (Pair String ExportReturn)) (m : LLVMModule) : LLVMModule :=
    let funcs : List LLVMFunction := module_funcs m in
    let shims : List LLVMFunction := export_shim_funcs pairs returns funcs List.empty in
    match m {
        LLVMModule.mk triple globals all_funcs decls src files =>
            LLVMModule.mk triple globals (List.append all_funcs shims) decls src files,
    }

#[partial]
def export_shim_funcs (pairs : List (Pair String String))
    (returns : List (Pair String ExportReturn))
    (funcs : List LLVMFunction) (acc : List LLVMFunction) : List LLVMFunction := match pairs {
    List.empty => List.reverse acc,
    List.cons p rest =>
        match p {
            Pair.pair plain qualified =>
                match find_llvm_function qualified funcs {
                    Option.none => export_shim_funcs rest returns funcs acc,
                    Option.some target =>
                        match target {
                            LLVMFunction.mk _name params ret_ty _blocks _dbg =>
                                export_shim_funcs rest returns funcs
                                    (List.cons (export_shim plain qualified params ret_ty
                                        (export_return_for qualified returns)) acc),
                        },
                },
        },
}

/// The recorded ABI decision for `qualified`, or `export_return_value` when the
/// pair list carries none. The fallback is the identity, which is exactly what
/// every export got before `ExportReturn` existed -- so a missing entry
/// degrades to the old behaviour rather than to a guess about a box.
#[partial]
def export_return_for (qualified : String) (returns : List (Pair String ExportReturn)) : ExportReturn := match returns {
    List.empty => ExportReturn.export_return_value,
    List.cons r rest =>
        match r {
            Pair.pair key decision =>
                if String.beq key qualified then decision else export_return_for qualified rest,
        },
}

/// One `monad_get_field(v, 0)` per monadic layer, as instructions plus the
/// temporary the payload ends up in.
///
/// `monad_get_field` is the reader `match` and `IO.bind` already use, so nothing
/// new is assumed about the box's representation, and its own NULL guard means a
/// zero word reads as 0 instead of faulting
/// (`monad_get_field_impl`, `runtime_core.c`). `RawIO.io` is one field; `IO.mk`
/// wraps another; two layers is the `IO A` case and one is a bare `RawIO A`.
#[partial]
def peel_monadic_layers (layers : I64) (from : String) : Pair (List LLVMInstruction) String :=
    peel_layers_go layers from 0 List.empty

#[partial]
def peel_layers_go (layers : I64) (from : String) (idx : I64) (acc : List LLVMInstruction)
    : Pair (List LLVMInstruction) String :=
    if Bool.not (I64.lt idx layers) then Pair.pair (List.reverse acc) (peel_temp from idx)
    else
        let src : String := peel_temp from idx in
        let target : String := peel_temp from (I64.add idx 1) in
        let args : List LLVMValue := [LLVMValue.var_ src, LLVMValue.int_ 0] in
        let instr : LLVMInstruction :=
            LLVMInstruction.assign target (LLVMValue.call "monad_get_field" LLVMType.i64_ args false) in
        peel_layers_go layers from (I64.add idx 1) (List.cons instr acc)

/// Layer `idx`'s temporary: layer 0 IS the value the def returned (`from`), and
/// each peel writes `from` with the layer number appended, so a shim with two
/// peels uses `<from>1` and `<from>2` and never collides with the `te`/`t0`
/// names the rest of the shim uses.
#[partial]
def peel_temp (from : String) (idx : I64) : String :=
    if I64.beq idx 0 then from else String.concat from (I64.to_string idx)

/// The shim itself: call the qualified def, then hand the loader the word its
/// CONTRACT describes.
///
/// The three `ExportReturn` cases are the whole point of the type:
///
///   * `export_return_value` -- pass the def's value through;
///   * `export_return_payload n` -- peel `n` one-field boxes with
///     `monad_get_field(v, 0)`;
///   * `export_return_unit` -- return 0, because the contract says `unit` and a
///     `Unit` box's payload is a heap address with no meaning.
///
/// The peel happens BEFORE `monad_export_leave`, and the order matters: `leave`
/// is what roots the word it is handed (the web runtime collects there when the
/// depth returns to 0), so handing it the PAYLOAD is what keeps the payload
/// alive -- peeling afterwards would read a field of a box nothing had rooted.
#[partial]
def export_shim (plain : String) (qualified : String) (params : List ParamPair)
    (ret_ty : LLVMType) (decision : ExportReturn) : LLVMFunction :=
    let args : List LLVMValue := export_shim_args params List.empty in
    let call_ : LLVMValue := LLVMValue.call qualified ret_ty args false in
    // The depth hooks bracket every export: the web runtime collects when
    // the depth returns to 0, rooting the result `monad_export_leave` gets.
    let enter : LLVMInstruction := LLVMInstruction.assign "te" (LLVMValue.call "monad_export_enter" LLVMType.i64_ List.empty false) in
    let ty : String := show_llvm_type ret_ty in
    let instrs : List LLVMInstruction :=
        if String.beq ty "void"
        then [enter, LLVMInstruction.call_void call_,
            leave_and_return_zero,
            LLVMInstruction.ret (LLVMValue.int_ (0i64))]
        // A return type that is neither `void` nor `i64` cannot carry the depth
        // hook's own `i64` result, so it gets the historical shape: root nothing,
        // and hand back the def's value unchanged. Every `#[export "c"]` def
        // compiles to `i64` (`build_llvm_params_db`), so this arm is a guard
        // against a future type rather than a path in use.
        else if Bool.not (String.beq ty "i64")
        then [enter, LLVMInstruction.assign "t0" call_,
            leave_and_return_zero,
            LLVMInstruction.ret (LLVMValue.var_ "t0")]
        else
            match decision {
                ExportReturn.export_return_unit =>
                    [enter, LLVMInstruction.assign "t0" call_, leave_and_return_zero,
                        LLVMInstruction.ret (LLVMValue.int_ (0i64))],
                ExportReturn.export_return_value =>
                    [enter, LLVMInstruction.assign "t0" call_,
                        leave_word "t0",
                        LLVMInstruction.ret (LLVMValue.var_ "tl")],
                ExportReturn.export_return_payload layers =>
                    export_shim_peeled enter call_ layers,
            } in
    let block : LLVMBasicBlock := LLVMBasicBlock.mk "entry" instrs in
    LLVMFunction.mk plain params ret_ty (List.cons block List.empty) Option.none

/// `tl = monad_export_leave(<word>)`: hand `word` to the depth hook, which is
/// what roots it on a target that collects there.
#[partial]
def leave_word (word : String) : LLVMInstruction :=
    LLVMInstruction.assign "tl" (LLVMValue.call "monad_export_leave" LLVMType.i64_ [LLVMValue.var_ word] false)

/// `tl = monad_export_leave(0)`: balance the depth when there is no word worth
/// rooting.
#[partial]
def leave_and_return_zero : LLVMInstruction :=
    LLVMInstruction.assign "tl" (LLVMValue.call "monad_export_leave" LLVMType.i64_ [LLVMValue.int_ (0i64)] false)

/// The `export_return_payload` shape: call, peel, then root and return the
/// payload.
#[partial]
def export_shim_peeled (enter : LLVMInstruction) (call_ : LLVMValue) (layers : I64) : List LLVMInstruction :=
    let peeled : Pair (List LLVMInstruction) String := peel_monadic_layers layers "t0" in
    let ret_name : String := match peeled { Pair.pair _ name => name } in
    let body : List LLVMInstruction := match peeled { Pair.pair instrs _ => instrs } in
    let tail : List LLVMInstruction := [
        leave_word ret_name,
        LLVMInstruction.ret (LLVMValue.var_ "tl"),
    ] in
    List.cons enter (List.append (List.cons (LLVMInstruction.assign "t0" call_) body) tail)

#[partial]
def export_shim_args (params : List ParamPair) (acc : List LLVMValue) : List LLVMValue := match params {
    List.empty => List.reverse acc,
    List.cons p rest =>
        match p {
            ParamPair.mk name _ty => export_shim_args rest (List.cons (LLVMValue.var_ name) acc),
        },
}

#[partial]
def find_llvm_function (name : String) (funcs : List LLVMFunction) : Option LLVMFunction := match funcs {
    List.empty => Option.none,
    List.cons f rest =>
        match f {
            LLVMFunction.mk fname _params _ret _blocks _dbg =>
                if String.beq fname name then Option.some f else find_llvm_function name rest,
        },
}

/// Field accessors for the sub-timing of the call-target gate below --
/// `LLVMModule` is matched positionally elsewhere in this file, and a
/// `match` cannot be spliced into a `let` chain.
#[partial]
def module_funcs (m : LLVMModule) : List LLVMFunction := match m {
    LLVMModule.mk _triple _globals funcs _decls _src _files => funcs,
}

#[partial]
def module_decls (m : LLVMModule) : List LLVMDeclaration := match m {
    LLVMModule.mk _triple _globals _funcs decls _src _files => decls,
}

/// A `HashMap` has no cheap size, so force it with a one-key probe -- the
/// same trick `qualify_modules`' own sub-timing uses.
#[partial]
def gate_set_probe (m : HashMap String Bool) : I64 :=
    match str_map_lookup "" m {
        Option.some _ => 1,
        Option.none => 0,
    }

/// Forces the call-target gate's (`gate_result`) result inside its own
/// `bench_step` span -- the `forced` argument's whole purpose (see
/// `bench_step`, `lang/module.mo`). Its own declared parameter type is what
/// pins `Result.ok`/`Result.err` here: this file also exports an `ok`
/// (`CompileResult`), and a bare match on an un-annotated binder is exactly
/// the ambiguity that bit `aa3c9b3`'s qualify sub-timing.
#[partial]
def call_target_gate_probe (r : Result CodegenError LLVMModule) : I64 := match r {
    Result.err _ => 0,
    Result.ok _ => 1,
}

/// What the front end hands codegen: the whole-program scope and every decl
/// after the checker's elaboration, plus the elaboration report. `build` and
/// `test` both reach codegen through this one value.
pub struct CompileInput {
    scope : Scope,
    /// The program's post-check declarations: codegen's input. Their names
    /// are qualified and every pre-check form is gone, so no declaration
    /// pass runs here.
    checked : List Checked.Decl,
    report : BestEffortElab,
    /// The post-check table (S5.1): the checked decls converted to the five
    /// resolved forms and indexed once. `Result.err` means a qualified
    /// declaration was duplicated or left unqualified -- an internal bug
    /// the build reports rather than a user error.
    table : Result String Checked.Table,
}

/// The shared front end for `build` and `test`, from already-qualified
/// modules to elaborated decls: flatten, infix resolution, instance
/// promotion, dictionary parameters, scope, struct-literal desugaring,
/// elaboration.
#[partial]
pub def compile_input_of_modules (target_mp : ModulePath) (qualified_mods : List ModuleInfo) (verbose : Bool) : IO CompileInput := do {
    // S5.2/S5.6: the pre-check chain and the scope build run on the tree the
    // modules carry. Every loaded module is the surface tree Stages 0b/0c
    // produced, so both run on `DeclS` and the list is embedded once, per
    // declaration, inside `prepare_decl_groups`.
    let groups := module_decl_groups_unfiltered qualified_mods;
    let t_scope : I64 <- Bench.now;
    let prepared : PreparedDecls := prepare_decl_groups target_mp groups;
    let dict_param_decls : List Decl := prepared.decls;
    let scope : Scope := prepared.scope;
    let t_desugar : I64 <- bench_step verbose "  front end: build_scope_from_decls" t_scope (List.length scope.scope.classes);
    let empty_locs : LocalScope := { vars := List.empty, parent := Option.none };
    let desugared_decls := elaborate_def_typs (desugar_struct_lits_decls scope dict_param_decls) (names_of_decls dict_param_decls);
    let t_elab : I64 <- bench_step verbose "  front end: desugar_struct_lits" t_desugar (List.length desugared_decls);
    let report : BestEffortElab := elaborate_module_decls_reporting scope desugared_decls empty_locs;
    let elaborated : List Decl := best_effort_decls report;
    let _t_done : I64 <- bench_step verbose "  front end: elaborate_module_decls" t_elab (List.length elaborated);
    // S5.1: build the post-check table from the SAME elaborated decls the
    // backend emits from, and let the build path validate it. The table is
    // not consumed yet (S5.6); building it here is what keeps its
    // invariants true of every real program instead of only of fixtures.
    // S5.5: the post-check program is the pipeline's output; the table is
    // built from it directly (nothing is converted or dropped a second
    // time), and `decls` is its legacy projection for the consumers S5.6
    // has not flipped yet.
    let checked : List Checked.Decl := Checked.decls_of_decls elaborated;
    let table : Result String Checked.Table := Checked.table_of_decls checked;
    let input : CompileInput :=
        { scope := scope, checked := checked, report := report, table := table };
    return input
}

/// The S5.1 gate: the elaborated program's post-check table must build and
/// be self-consistent. A builder error is an unqualified or duplicated
/// declaration; a non-empty validate list is an index that lost entries.
/// Both are compiler bugs, so they fail the build loudly rather than let
/// codegen emit from a table no consumer could trust.
///
/// Returns a (empty) checked list so it composes with `gate_then`'s other
/// gates; the value is discarded.
def checked_table_gate (table : Result String Checked.Table) : Result CodegenError (List Checked.Decl) :=
    match table {
        Result.err e => Result.err (CodegenError.internal (String.concat "checked table: " e)),
        Result.ok t =>
            let problems : List String := Checked.validate_table t in
            match problems {
                List.cons _ _ =>
                    Result.err (CodegenError.internal
                        (String.concat "checked table: " (join_semicolon_msgs problems ""))),
                List.empty => Result.ok List.empty,
            },
    }

/// `compile_loaded_modules_to_ir`, with DWARF debug info (one location
/// per top-level def, from the `Term.ctx` wrapper on its body).
/// `source_path` is passed straight through to
/// `compile_db_module_with_debug` at the very end of this function --
/// everything else is identical to the plain version. A sibling
/// function (like `compile_db_decls_ir_with_debug`) rather than new
/// params on `compile_loaded_modules_to_ir` itself, so its existing
/// callers (`main.mo`, `test_closure_capture_e2e.mo`) don't need to
/// change for a feature they don't exercise.
///
/// `triple` is the build's target, passed straight to
/// `compile_db_module_with_debug` at the end: it is what the emitted module
/// header records and therefore what llc compiles for when the caller
/// passes no `-mtriple`.
#[partial]
pub def compile_loaded_modules_to_ir_with_debug (loaded : LoadedModules) (verbose : Bool)
    (source_path : Option String) (triple : String) : IO (Result CodegenError LLVMModule) :=
    compile_loaded_modules_to_ir_for_crate loaded verbose source_path triple CrateType.bin

/// `compile_loaded_modules_to_ir_with_debug` for a build whose crate type
/// is not `bin`. The crate type reaches codegen for exactly one decision:
/// whether an `#[export "c"]` def is a reachability ROOT and gets a
/// plain-name thunk (`compile_loaded_program`'s `export_roots_`/
/// `shim_pairs`). A `cdylib` needs both or `dlsym` finds nothing; a `bin`
/// keeps the historical behaviour, so this is the only caller that passes
/// anything but `CrateType.bin`.
#[partial]
pub def compile_loaded_modules_to_ir_for_crate (loaded : LoadedModules) (verbose : Bool)
    (source_path : Option String) (triple : String) (crate : CrateType)
    : IO (Result CodegenError LLVMModule) := do {
    let r <- compile_loaded_program loaded verbose source_path triple Option.none Option.none true crate;
    return (match r {
        Result.ok prog => Result.ok prog.module_,
        Result.err e => Result.err e,
    })
}

/// Every `#[kernel]` in a loaded program, planned over the same elaborated
/// decls the build compiles (`compile_input_of_modules`), without compiling
/// anything: what `monad kernels` prints.
#[partial]
pub def plan_loaded_kernels (loaded : LoadedModules) (verbose : Bool) : IO (Result CodegenError (List KernelPlan)) := do {
    let aliased_mods := resolve_open_aliases_in_modules (get_loaded_all loaded);
    let qualify_result <- qualify_modules verbose aliased_mods;
    match qualify_result {
        Result.err e => return (Result.err e),
        Result.ok qualified_mods => do {
            let target_mp : ModulePath := match get_loaded_main loaded { ModuleInfo.mk mp_ _ _ => mp_ };
            let input : CompileInput <- compile_input_of_modules target_mp qualified_mods verbose;
            match checked_table_gate input.table {
                Result.err e => return (Result.err e),
                Result.ok _ => return (Result.ok (plan_kernels input.checked)),
            }
        },
    }
}

/// The contract a cdylib states about itself, built from the decls the build is
/// about to emit.
///
/// `mote` is the MAIN MODULE's own name -- `fixture_lib` for a mote of that name,
/// not the file it lives in -- because that is the prefix every def's qualified
/// symbol carries, and a contract's `identity.mote` should name the thing the
/// export set belongs to. It comes from the loaded main module rather than a
/// re-read manifest: `Identity` is outside the interface hash by design, so a
/// manifest read here would be work no consumer can observe, and `version` is
/// therefore empty rather than invented.
///
/// `pointer_bits` is derived from the triple with the SAME `llvm::target` table
/// the emitter and the linker read, so the recorded assumption cannot disagree
/// with the code it describes.
#[partial]
def cdylib_contract (decls : List Checked.Decl) (triple : String) (mode : OwnershipMode)
    (mote : String) : Contract :=
    contract_of decls mote ""
        triple (OwnershipMode.name mode) (pointer_bits_of triple)

/// The loaded main module's own name: the last segment of its module path, which
/// is the mote's name for a module declared in that mote (`fixture_lib`).
#[partial]
def main_module_name (mi : ModuleInfo) : String :=
    show_module_path mi.path

/// A compiled program: its module, and the `#[kernel]` objects the link
/// must take beside it (empty unless kernels were compiled).
pub struct CompiledProgram {
    module_ : LLVMModule,
    kernel_objects : List Path,
    /// True when at least one kernel object launches through a driver shim.
    /// The link compiles and appends the shim object only then, so a CPU
    /// program never carries a `dlopen`.
    cuda : Bool,
    /// True when that shim is `rocm_shim.c` (AMD) rather than `cuda_shim.c`.
    /// Phase 7 A4: the two shims are separate files with separate callee
    /// symbols, and the link picks one. Meaningless unless `cuda`.
    amd : Bool,
}

/// Every link-input object: each kernel's primary object plus its companion,
/// when it has one.
#[terminating]
def companion_appended (ks : List CompiledKernel) : List Path := match ks {
    List.empty => List.empty,
    List.cons k_raw rest =>
        // A `match` binder carries no written type, so field projection on it
        // does not resolve; re-bind with the annotation.
        let k : CompiledKernel := k_raw in
        let own : List Path := [k.object] in
        let comp : List Path := match k.companion {
            Option.none => List.empty,
            Option.some p => [p],
        } in
        List.append own (List.append comp (companion_appended rest)),
}

def program_of (closed : Result CodegenError LLVMModule) (objects : List Path)
    (cuda : Bool) (amd : Bool) : Result CodegenError CompiledProgram :=
    match closed {
        Result.ok m =>
            let prog : CompiledProgram := { module_ := m, kernel_objects := objects, cuda := cuda, amd := amd } in
            Result.ok prog,
        Result.err e => Result.err e,
    }

/// The chip a GPU build selected: the explicit `--gpu-chip` flag, else the
/// `MONAD_GPU_CHIP` environment variable. Only a native target qualifies --
/// the PTX is compiled at build time and the launch wrapper's `llc` object is
/// host code, so a cross build has no device or host to pair.
def gpu_choice (flag : Option String) (env : Option String) (triple : String) : Option String :=
    match chosen_chip flag env {
        Option.none => Option.none,
        Option.some chip =>
            if native_triple triple && valid_chip chip
            then Option.some chip
            else Option.none,
    }

/// A named chip that cannot be used, or `none`. Printed rather than silently
/// dropped: a typo that quietly disabled GPU codegen would show up only as
/// kernels running on the CPU.
def gpu_chip_problem (flag : Option String) (env : Option String) (triple : String) : Option String :=
    match chosen_chip flag env {
        Option.none => Option.none,
        Option.some chip =>
            if Bool.not (valid_chip chip) then Option.some (String.concat
                "gpu: ignoring chip '"
                (String.concat chip "'; expected sm_<digits> (NVIDIA) or gfx<model> (AMD)"))
            else if Bool.not (native_triple triple) then Option.some (String.concat
                "gpu: ignoring chip '"
                (String.concat chip "'; GPU kernels are native-target only"))
            else Option.none,
    }

/// The flag wins over the environment; either may be absent or blank.
def chosen_chip (flag : Option String) (env : Option String) : Option String := match flag {
    Option.some c => non_blank c,
    Option.none => match env {
        Option.none => Option.none,
        Option.some c => non_blank c,
    },
}

def non_blank (s : String) : Option String :=
    let t : String := String.trim s in
    if String.is_empty t then Option.none else Option.some t

/// A device chip spelling, for EITHER vendor (Phase 7 A2).
///
/// NVIDIA: `sm_` then at least one decimal digit (`sm_80`, `sm_90`).
/// AMD: `gfx` then a lowercase alphanumeric model (`gfx1100`, `gfx90a`) --
/// AMD's own spellings include letters, so `all_digits` would reject `gfx90a`,
/// which is a real and common part.
///
/// The check exists because the attach pass takes the chip VERBATIM: a
/// malformed one fails deep in a pass pipeline with a message about an unknown
/// target, which reads as a toolchain problem rather than a typo. It is a
/// spelling check, not a whitelist -- the set of chips is large and grows, and
/// a build must not be refused because this compiler has not heard of a
/// device its toolchain supports.
pub def valid_chip (chip : String) : Bool :=
    if String.starts_with "gfx" chip
    then I64.gt (String.length chip) 3 && all_alnum chip 3
    else String.starts_with "sm_" chip
        && I64.gt (String.length chip) 3
        && all_digits chip 3

/// Lowercase letters or digits, for an AMD model suffix (`1100`, `90a`).
#[terminating]
def all_alnum (s : String) (i : I64) : Bool :=
    if I64.lt i (String.length s)
    then
        let c : String := String.slice s i 1 in
        Bool.and (String.contains "0123456789" c || String.contains "abcdef" c)
            (all_alnum s (i + 1))
    else true

/// Which vendor a chip spelling names, for a diagnostic. `""` when it is
/// neither vendor's shape -- `valid_chip` has already refused it by then, so
/// this is only ever used on a chip that failed.
pub def chip_vendor (chip : String) : String :=
    if String.starts_with "gfx" chip then "amd"
    else if String.starts_with "sm_" chip then "nvidia"
    else ""

#[terminating]
def all_digits (s : String) (i : I64) : Bool :=
    if I64.lt i (String.length s)
    then String.contains "0123456789" (String.slice s i 1) && all_digits s (i + 1)
    else true

def native_triple (triple : String) : Bool :=
    String.beq (TargetKind.name (TargetKind.of_triple triple)) "native"

/// `compile_loaded_modules_to_ir_with_debug`, compiling each ready
/// `#[kernel]` through MLIR into `kernel_dir` first (`kernel/build.mo`).
/// `none` skips kernel planning entirely: every kernel is its ordinary body.
/// `gpu_chip_flag` is the explicit CLI chip; the environment is consulted
/// when it is `none` (see `gpu_choice`).
#[partial]
pub def compile_loaded_program (loaded : LoadedModules) (verbose : Bool)
    (source_path : Option String) (triple : String) (kernel_dir : Option Path)
    (gpu_chip_flag : Option String) (no_kernel_cache : Bool) (crate : CrateType)
    : IO (Result CodegenError CompiledProgram) := do {
    let total_start : I64 <- Bench.now;

    let all_mods := get_loaded_all loaded;

    // Per-function `!DIFile` attribution: one pair per loaded module.
    // Bound ONCE here, before the whole stage pipeline -- it only feeds
    // the final `compile_db_module_with_debug` call, but computing it
    // per-module list walk at the point of use would read structurally
    // like it belongs to a stage it doesn't.
    let tc_root <- Mote.toolchain_root;
    let debug_files : List (Pair String String) := module_file_pairs tc_root all_mods List.empty;

    // Debug: log loaded modules count
    let module_count := List.length all_mods;
    if verbose then println ("Loaded " ++ I64.to_string module_count ++ " modules") else return unit;

    // Stage 0b: resolve every `open`/`use`-brought bare-name alias
    // (`open IO {file_exists}`, `use std.io {file_exists}`) to its real,
    // fully qualified target -- MUST run per-module, on each module's
    // own `decl_list`, BEFORE `collect_all_decls_from_modules` flattens
    // everything into one global list just below. Applying this AFTER
    // flattening (an earlier version of this fix) let one module's own
    // alias shadow an unrelated LOCAL variable of the same bare name in
    // a completely different module -- see `lang.module`'s own
    // `resolve_open_aliases_in_module_info` doc comment for the
    // confirmed regression (`Reachable decl_list` collapsing from 1925
    // to 181) this fixes.
    stage verbose "resolve open aliases";
    let t_open_alias : I64 <- Bench.now;
    let aliased_mods := resolve_open_aliases_in_modules all_mods;
    if verbose then do {
        Bench.report_since "open_alias_resolve" t_open_alias;
        return unit
    } else return unit;

    // Stage 0c: give every source def its module-qualified name and
    // re-point every reference at the module that owns it. MUST run
    // here, before Stage 1 -- `ModuleInfo.path` is the only record of
    // which module a decl came from, and flattening discards it.
    stage verbose "qualify modules";
    let t_qualify : I64 <- Bench.now;
    // Bound before the match: `qualify_modules` is IO now (it carries the
    // stage sub-timing), and matching the ACTION itself instead of its
    // bound result is a match on `IO` naming none of its constructors --
    // a compile error since Phase 1 (strict-exhaustiveness.md), a runtime
    // death before that.
    let qualify_result <- qualify_modules verbose aliased_mods;
    match qualify_result {
        Result.err e => do {
            if verbose then do { fail_line ("FAILED at stage: qualify_modules (" ++ CodegenError.render e ++ ")"); return unit } else return unit;
            return (Result.err e)
        },
        Result.ok qualified_mods => do {
            if verbose then do {
                Bench.report_since "qualify_modules" t_qualify;
                return unit
            } else return unit;

            // The shared front end (`compile_input_of_modules`), then the syntactic
            // class-call pass over its elaborated decls.
            stage verbose "front end";
            let t_elab : I64 <- Bench.now;
            let target_mp : ModulePath := match get_loaded_main loaded { ModuleInfo.mk mp_ _ _ => mp_ };
            let input : CompileInput <- compile_input_of_modules target_mp qualified_mods verbose;
            let elab_report : BestEffortElab := input.report;
            let dispatched_decls : List Checked.Decl := input.checked;
            // Ownership (ownership-regions-memory O3/O4): one whole-program
            // verdict, computed from the FULL elaborated decl set (not the
            // reachability-filtered subset -- the verdict is a property of
            // every type the program can construct). Unset means no tables
            // and a byte-identical default build.
            let own_env <- get_env "MONAD_OWNERSHIP";
            let own_mode : OwnershipMode := ownership_mode_of_env own_env;
            let ownership : Option OwnershipTables :=
                if ownership_mode_on own_mode
                then Option.some (classify_program input.scope input.checked)
                else Option.none;
            if verbose then report_elab_failures (best_effort_failed elab_report) else return unit;
            // The checker's elaboration IS the dispatch now: the old syntactic
            // `resolve_class_calls_decls` pass is retired (a no-op probe produced
            // byte-identical IR for the whole golden corpus and a clean full-corpus
            // `check` before it was deleted). Codegen consumes the post-check
            // family; the legacy list survives only at the module entry points
            // the emission core has not flipped yet.
            let _t_dispatch : I64 <- bench_step verbose "  front end: elaborated decls" t_elab (List.length dispatched_decls);
            if verbose then do {
                Bench.report_since "elaborate_class" t_elab;
                return unit
            } else return unit;

            // Stage 5: only compile Defs actually reachable (transitively) from `main` --
            // compiling the FULL 264-def loaded set unconditionally meant any
            // codegen bug anywhere in the whole standard library, reached or
            // not, blocked compiling any program at all. See
            // filter_reachable_decls's own doc comment.
            stage verbose "filter reachable decls";
            let t_reach : I64 <- Bench.now;
            // Bound to a local first: field access lowers only on a plain
            // identifier, not on a parenthesised call result.
            let main_mi : ModuleInfo := get_loaded_main loaded;
            let main_root : String := qualified_def_name_str main_mi.path (bare_npath "main");
            // `#[export "c"]` defs are entered from OUTSIDE, never from
            // `main`, so they are extra reachability roots. `main` does not
            // call an export, so without this the def is filtered out before
            // codegen and the export does not exist at all.
            //
            // Two conditions, not one. The web profile has always needed
            // it; a `cdylib` needs it for the same reason and its absence
            // was a measured gap -- an exported def in a native build was
            // both filtered out here AND emitted only under its qualified
            // symbol, so `nm` found nothing a `dlsym` could use.
            let export_roots_ : List String :=
            if exports_plain_names triple crate
            then export_roots dispatched_decls
            else List.empty;
            let root_list : List String := List.cons main_root export_roots_;
            let reachable_decls := filter_reachable_decls root_list dispatched_decls;
            report_elab_stats verbose (best_effort_errors elab_report) dispatched_decls reachable_decls;
            if verbose then do {
                let reachable_count := List.length reachable_decls;
                Bench.report_since "filter_reachable" t_reach;
                println ("Reachable decl_list: " ++ I64.to_string reachable_count)
            } else return unit;

            // `resolve_class_calls_decls` can leave a `ClassName.method` call
            // unresolved with no matching instance (its own doc comment) -- check
            // the REACHABLE decls (not the full loaded graph: a bug in dead code
            // the program never uses must not block a compile that otherwise
            // works, see `validate_no_unresolved_class_calls`'s own doc comment
            // for the direct repro that found this the hard way) and fail here,
            // with a precise message, instead of proceeding to codegen/`llc` and
            // surfacing it many stages later as an undefined-symbol error.
            let dispatched_classes : List Checked.Class := extract_classes dispatched_decls;
            // THESE gates can fail here, and `gate_then` returns whichever did
            // first (the elaboration gate is unconditional since Item 11), so the
            // stage line names them all -- same convention as the
            // unwired-native/monad-extern pair below. The message itself says
            // which condition tripped. The S5.1 checked-table gate joins the
            // chain here: it is a whole-program invariant, and it is still
            // ahead of every emit.
            match gate_then (checked_table_gate input.table)
                (gate_then (validate_reachable_elaborated elab_report reachable_decls) (class_gate_result (validate_no_unresolved_class_calls dispatched_classes reachable_decls))) {
                Result.err e => do {
                    if verbose then do { fail_line ("FAILED at stage: checked_table/validate_reachable_elaborated/validate_no_unresolved_class_calls (" ++ CodegenError.render e ++ ")"); return unit } else return unit;
                    return (Result.err e)
                },
                Result.ok _ =>
                // Same fail-fast reasoning as `validate_no_unresolved_class_calls`
                // just above, for the silent-"return Unit"-stub bug family --
                // a reachable bodyless `#[native X]` def wired nowhere would
                // otherwise compile to a stub only discovered as a runtime
                // SIGSEGV in the resulting binary (`String_to_list`'s v25
                // crash; see `validate_no_unwired_natives`'s own doc comment).
                match gate_then3 (validate_no_unwired_natives reachable_decls)
                (validate_no_monad_externs reachable_decls)
                (validate_native_declaration_scope reachable_decls) {
                    Result.err e => do {
                        if verbose then do { fail_line ("FAILED at stage: validate_no_unwired_natives/validate_no_monad_externs/validate_native_declaration_scope (" ++ CodegenError.render e ++ ")"); return unit } else return unit;
                        return (Result.err e)
                    },
                    Result.ok _ =>
                    // A program needs an entry point, and only a BUILD has one to
                    // require: the test driver synthesizes its own `main`, so it
                    // runs its own gate chain (`codegen/src/test_driver.mo`) and
                    // never reaches here. The requirement is TARGET-aware: a WEB
                    // module may legitimately be exports-only (its runtime links
                    // the entry weakly), while every other target -- native,
                    // windows and wasi alike -- has no such shape
                    // (`validate_has_main`'s own doc comment). Chained through
                    // `gate_then` rather than nested, to keep this already-deep
                    // chain flat.
                    match gate_then
                        (validate_has_main (TargetKind.of_triple triple) crate reachable_decls)
                        (validate_native_target_availability (TargetKind.of_triple triple) triple reachable_decls) {
                        Result.err e => do {
                            if verbose then do { fail_line ("FAILED at stage: validate_has_main/validate_native_target_availability (" ++ CodegenError.render e ++ ")"); return unit } else return unit;
                            return (Result.err e)
                        },
                        Result.ok _ =>
                        match validate_export_defs (TargetKind.of_triple triple) crate triple reachable_decls {
                            Result.err e => do {
                                if verbose then do { fail_line ("FAILED at stage: validate_export_defs (" ++ CodegenError.render e ++ ")"); return unit } else return unit;
                                return (Result.err e)
                            },
                            Result.ok _ =>
                            // And once more for the OTHER silent-placeholder path
                            // codegen has: a struct literal that best-effort
                            // elaboration never desugared still compiles to
                            // `void_val` (see `validate_no_surface_forms`).
                            match gate_then
                            (validate_no_surface_forms reachable_decls)
                            (validate_elims_well_formed (elim_inductives reachable_decls) reachable_decls) {
                                Result.err e => do {
                                    if verbose then do { fail_line ("FAILED at stage: validate_no_surface_forms/validate_elims_well_formed (" ++ CodegenError.render e ++ ")"); return unit } else return unit;
                                    return (Result.err e)
                                },
                                Result.ok _ =>
                                // And the collision gate: after qualification no two
                                // SOURCE defs can share a symbol, so anything this
                                // finds is a synthesized or runtime-symbol clash.
                                match validate_no_colliding_def_symbols reachable_decls {
                                    Result.err e => do {
                                        if verbose then do { fail_line ("FAILED at stage: validate_no_colliding_def_symbols (" ++ CodegenError.render e ++ ")"); return unit } else return unit;
                                        return (Result.err e)
                                    },
                                    Result.ok _ => do {
                                        // Stage 6: compile the reachable, infix-resolved declarations to LLVM IR
                                        stage verbose "emit LLVM IR";
                                        let t_llvm : I64 <- Bench.now;
                                        let gpu_env <- IO.get_env "MONAD_GPU_CHIP";
                                        let gpu : Option String := gpu_choice gpu_chip_flag gpu_env triple;
                                        let _note <- match gpu_chip_problem gpu_chip_flag gpu_env triple {
                                            Option.some msg => fail_line msg,
                                            Option.none => IO.pure Unit.unit,
                                        };
                                        let kernels : List CompiledKernel <- match kernel_dir {
                                            Option.none => IO.pure List.empty,
                                            Option.some dir => compile_kernels (plan_kernels reachable_decls) dir
                                                (default_kernel_build_options verbose
                                                    (Bool.not no_kernel_cache) triple gpu),
                                        };
                                        // Kernels are planned from reachable_decls above,
                                        // so kernel bodies keep dictionary dispatch; the
                                        // fold only covers the plain defs emitted here.
                                        let emit_decls <- maybe_fold_static_dicts reachable_decls;
                                        let emit_decls_inline <- maybe_embed_inline emit_decls;
                                        let mod_raw : LLVMModule :=
                                            compile_db_module_ownership emit_decls_inline ownership
                                                (List.map (fn (k : CompiledKernel) => CompiledKernel.entry k) kernels)
                                                source_path debug_files triple;
                                        // The thunks an exporter names: the SAME two
                                        // conditions the reachability roots above use, so a
                                        // def that survived the filter always gets its plain
                                        // symbol. On web it is `--export=`; on a cdylib it is
                                        // what `dlsym` finds, since an exported def otherwise
                                        // emits only under `module::name`.
                                        let shim_pairs : List (Pair String String) :=
                                        if exports_plain_names triple crate
                                        then export_pairs dispatched_decls
                                        else List.empty;
                                        // What each thunk above must do with the word its def
                                        // returns. Computed from the SAME `ExportReturn` the
                                        // contract's return shape is rendered from
                                        // (`contract_emit.export_return_text`), so the shape a
                                        // loader compares against and the word it receives cannot
                                        // describe different things -- they did, and it was
                                        // invisible to `monad check`: an `IO I64` export handed over
                                        // its `IO.mk` box pointer where the contract promised `i64`.
                                        let export_returns_ : List (Pair String ExportReturn) :=
                                        if exports_plain_names triple crate
                                        then export_returns dispatched_decls
                                        else List.empty;
                                        // A cdylib must state its own contract: `Dl.mount`
                                        // resolves `monad_contract_v1` FIRST and refuses a
                                        // library that reports no contract or a different one
                                        // (`plans/implementations/pure-libdl.md` Phase 2), so a
                                        // plugin that does not export it can never be loaded by
                                        // a Monad host. Emitted HERE, after the shims and before
                                        // the call-target gate, because the gate must see the
                                        // thunk's own call target (`monad::contract_v1_text`)
                                        // as defined -- and it does, since `add_contract_export`
                                        // appends both functions to the module.
                                        //
                                        // Only for a cdylib: a `bin` is run, not loaded, and
                                        // emitting the entry point there would export a symbol
                                        // no loader will ever ask it for.
                                        let mod_shimmed : LLVMModule :=
                                            add_export_shims shim_pairs export_returns_ mod_raw;
                                        let mod_ : LLVMModule :=
                                        if CrateType.is_bin crate then mod_shimmed
                                        else add_contract_export
                                            (Contract.render (cdylib_contract dispatched_decls triple
                                                own_mode (main_module_name main_mi))) mod_shimmed;
                                        if verbose then do {
                                            Bench.report_since "compile_db_module" t_llvm;
                                            return unit
                                        } else return unit;

                                        // Stage 7: the emitted module must not call a symbol
                                        // nothing defines. Nothing else in this pipeline
                                        // catches that -- it renders happily into the `.ll`
                                        // and dies at `llc` as `undefined value '@x'`, at the
                                        // END of a 15-25 minute self-compile, naming one
                                        // symbol and no call site.
                                        // Timed, and the enclosing total moved BELOW it: the
                                        // total used to print at the end of stage 6, so stage 7
                                        // fell outside both it and `link_ir`'s own spans -- part
                                        // of the 52189ms of a 275424ms self-compile (19%) that
                                        // was attributed nowhere. It walks every instruction in
                                        // the module, so it is not free by inspection.
                                        // Sub-timed in the two halves that could own it: the
                                        // total walk of every `LLVMValue` node in the module
                                        // (`collect_call_targets`), versus building the defined
                                        // set and probing it once per target. 47800ms of a
                                        // 266178ms compile (18%) is worth knowing the shape of
                                        // before deciding whether to make it cheap or to defer
                                        // it to llc's own failure path.
                                        //
                                        // `#[extern "c"]` targets need no special case here:
                                        // each one emits a `declare <ret> @<link>(...)` into
                                        // `module_decls`, and `build_defined_symbol_set` folds
                                        // those in (`add_decl_symbols`, `codegen/validate.mo`),
                                        // so an extern call is already a defined symbol.
                                        let t_closed : I64 <- Bench.now;
                                        let gate_targets : List String := collect_call_targets (module_funcs mod_);
                                        let t_gate_walk : I64 <- bench_step verbose "  gate: collect_call_targets" t_closed (List.length gate_targets);
                                        let gate_defined : HashMap String Bool := build_defined_symbol_set (module_funcs mod_) (module_decls mod_);
                                        let t_gate_set : I64 <- bench_step verbose "  gate: build_defined_symbol_set" t_gate_walk (gate_set_probe gate_defined);
                                        let gate_missing : List String := missing_call_targets gate_targets gate_defined;
                                        let _t_gate_probe : I64 <- bench_step verbose "  gate: missing_call_targets" t_gate_set (List.length gate_missing);
                                        let closed : Result CodegenError LLVMModule := gate_result gate_missing mod_;
                                        let _t_closed : I64 <- bench_step verbose "call-target gate" t_closed (call_target_gate_probe closed);
                                        if verbose then do {
                                            Bench.report_since "compile_loaded_modules_to_ir total" total_start;
                                            return unit
                                        } else return unit;
                                        // The primary object defines each kernel's C
                                        // symbol. An AMD kernel's HSACO embed is a second
                                        // link input; see `CompiledKernel.companion`.
                                        let objects : List Path := companion_appended kernels;
                                        let cuda : Bool := List.any (fn (k : CompiledKernel) => k.gpu) kernels;
                                        let amd : Bool := List.any (fn (k : CompiledKernel) => k.amd) kernels;
                                        return (program_of closed objects cuda amd)
                                    },
                                },
                            },
                        },
                    },
                },
            }
        },
    }
}

// ─── Module-qualified symbols ────────────────────────────────────────
//
// Every top-level `def` is emitted under its module-qualified name
// (`lang.typecheck.infer.inductive_bare_name`), and every reference to
// one is re-pointed at the module that actually owns it.
//
// Without this the whole program is a single flat namespace -- Stage 1
// below flattens every module's decls with no prefixing, and both
// `build_def_name_map` (reachability) and `dedup_funcs_by_name` (shim
// collapsing) then silently keep exactly ONE of any same-named pair.
// 19 top-level names are declared by two or more non-test modules in
// this corpus; 16 are live in `cli/src/main.mo`'s own closure. One of them
// crashed the self-compiled compiler: `inductive_bare_name` exists in
// both `lang/typecheck/meta_reflect.mo` (`-> String`) and
// `lang/typecheck/infer.mo` (`-> Identifier`), the String one won, and
// `con_result_type` stored a raw `char*` into a `DebugName.named`
// slot -- read back later as an `Identifier` by
// `Similar_Identifier_similar`, whose single-constructor match reads
// field 0 with no tag check, giving `strcmp("List", 0x1)`.
// See AGENTS.md items 18/19, which name this exact fix as the
// principled one.
