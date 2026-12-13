/// The fail-fast gates.
///
/// Codegen has several ways to produce a silently WRONG program rather
/// than an error, and each of these exists because one of them actually
/// shipped:
///
/// * an unwired `#[native]` compiles to a "return Unit" stub -- a
///   runtime SIGSEGV, discovered only in the built binary;
/// * a struct literal that best-effort elaboration never desugared
///   compiles to a void placeholder;
/// * two defs sharing an LLVM symbol means one is silently dropped and
///   its callers re-pointed at the other -- the collision that crashed
///   the self-compiled compiler inside `strcmp`;
/// * a call to a symbol nothing defines surfaces only as `llc:
///   undefined value` at the END of a 15-25 minute self-compile, naming
///   one symbol and no call site.
///
/// All four run on the REACHABLE decls, so a bug in dead code cannot
/// block a build that never touches it.
use llvm::strmap {str_map_empty, str_map_insert, str_map_lookup}
use lang::types {Minor,
    AttrArg, Attribute, Con, Identifier, Literal, MatchCase, NamePath, Native,
    StructLitField, Term, binder_is_explicit, has_attr, id_eq, show_identifier, show_name_path, term_peel,
}
use lang::checked {
    Checked.Decl, Checked.Def, Checked.Inductive, Checked.inductive_to_inductive,
}
use lang::scope {find_unresolved_class_calls_decls}
use lib::ctors {CtorClaim, collect_ctor_claims_inds}
use std::list {List.contains_by}
use lib::errors {CodegenDiagnostic, CodegenError}
// The ONE spelling of the cdylib contract entry point: `contract_emit` emits it
// and this gate refuses a source def that claims it, so both read one def rather
// than two literals that could drift.
use lib::contract_emit {contract_export_name}
open IO {get_env, println}
use llvm::ir {
    LLVMBasicBlock, LLVMDeclaration, LLVMFunction, LLVMInstruction, LLVMModule,
    LLVMValue, PhiPair,
}
use lib::decls {
    elim_inductive_find, elim_inductive_table, extract_classes, extract_defs,
    extract_inductives,
}
use lang::elim_lower {elim_arms}
use lang::typecheck::traverse {term_children}
use runtime::natives {runtime_native_functions}
use lib::natives {
    lookup_native_any, native_runtime_fn_name,
    runtime_declarations, NativeAvailability, native_target_availability,
}
use lib::attrs {attr_target}
use llvm::target {TargetKind, CrateType}
use lib::symbols {def_symbol_name, ends_with_main, name_path_to_str}
use lang::name_text {unqualify_def_name, global_key_module_text}
use lib::util {
    join_semicolon_msgs
}
use std::map {HashMap}

/// The shared fail-fast result shape for the validators: no messages is
/// success, otherwise the messages become one `; `-joined diagnostic. The
/// whole family used to repeat this match by hand.
#[partial]
def validate_with (decl_list : List Checked.Decl) (issues : List CodegenDiagnostic) : Result CodegenError (List Checked.Decl) :=
    match issues {
        List.empty => Result.ok decl_list,
        List.cons _ _ =>
            Result.err (CodegenError.diagnostics (join_semicolon_msgs (List.map CodegenDiagnostic.render issues) "")),
    }

/// A `#[native]` names a symbol in the compiler's own, SHARED runtime
/// table: `codegen/src/natives.mo` decides how every build calls it, and
/// `runtime/src/*.c` / `rust/core/src/core_native.rs` implement it. That
/// table is global -- one program's native is every program's native -- so
/// a declaration is a claim on shared ABI vocabulary, not a local choice.
/// Only the motes that own the table may make that claim: `init`, `std`,
/// `sys`, and the compiler's own motes (`lang`, `codegen`, `cli`, `llvm`,
/// `eval`, `build`, `runtime`).
///
/// The complement of `validate_no_monad_externs` directly above: that gate
/// stops an `#[extern "c"]` from binding a `monad_*` runtime symbol, and
/// this one stops a non-core mote from declaring a `#[native]` of its own.
/// Between them, the runtime table has exactly one owner and one vocabulary.
///
/// The remedy for a library mote is one of two, and the message names both:
/// import the declaration the core already provides (`init`/`std`/`sys`
/// are ambient, so this needs no manifest change), or -- if the symbol
/// really lives in a FOREIGN library -- bind it with `#[extern "c"]`, which
/// resolves at LINK time from `link_name` and needs no compiler table entry
/// (see `motes/ffi_example/src/libc.mo`'s own header). `term_ctl` is the
/// worked example of the first: it began in `motes/tui`, where it was the
/// mote's only native, and moved to `sys/src/term.mo` because `sys` is the
/// honest owner of a POSIX terminal call.
///
/// Only BODYLESS `#[native]` defs are judged, exactly like
/// `find_unwired_native_defs`: a real-bodied def compiles a real function
/// whatever its attributes, so it claims no table entry. Checked over the
/// reachable decls, like the other gates, so dead code cannot fail a build.
#[partial]
pub def validate_native_declaration_scope (decl_list : List Checked.Decl) : Result CodegenError (List Checked.Decl) :=
    validate_with decl_list (find_non_core_natives (extract_defs decl_list) List.empty)

/// The motes that own the runtime table.
def is_core_mote (m : String) : Bool :=
    List.contains_by String.beq m native_core_motes

/// Note `main`: a SINGLE-FILE program's module text is its file stem, not
/// its mote. The compiler binary is `cli/src/main.mo`, compiled on its own,
/// so its decls are `main::build_commit` -- and `bootstrap-next` builds
/// exactly that. A lone file is not a mote at all, so it is outside the
/// population this gate governs; the stems that DO name a mote's library
/// module (`motes/tui/src/terminal.mo` -> `terminal`) are still judged.
///
/// Note `prelude`: the AMBIENT prelude (`init/src/prelude.mo`) is loaded as
/// a single file with the module text `prelude`, not `init`, yet it is the
/// most core module there is -- `Ptr.null`/`Ptr.minus_one` there are
/// `#[native]` and reachable from every program. Excluding it made the gate
/// reject `motes/sqlite`, which is exactly backwards.
def native_core_motes : List String := [
    "init", "std", "sys",
    "lang", "codegen", "cli", "llvm", "eval", "build", "runtime",
    "main", "prelude",
]

/// The mote a qualified module text names -- its FIRST `::`/`.` segment.
///
/// Module texts arrive either bare (`cli`) or qualified (`init.string`,
/// `codegen.natives`), and either separator may appear; `::` cannot occur
/// inside an identifier, and a module path's own dots are part of the
/// text. Returns "" when there is no text at all, which is not core.
def mote_of_module_text (s : String) : String :=
    let idx := first_path_sep s 0 (String.length s) in
    if I64.beq idx (0 - 1) then s else String.slice s 0 idx

#[terminating]
def first_path_sep (s : String) (i : I64) (n : I64) : I64 :=
    if I64.gt (i + 1) n then 0 - 1
    else
        match String.get s i {
            Option.some b =>
                // 46 is '.', 58 is ':'; `::` is two of the latter, and
                // stopping at the first is what we want either way.
                if U8.beq b 46u8 || U8.beq b 58u8 then i else first_path_sep s (i + 1) n,
            Option.none => 0 - 1,
        }

#[partial]
def find_non_core_natives (defs : List Checked.Def) (acc : List CodegenDiagnostic) : List CodegenDiagnostic :=
    match defs {
        List.empty => acc,
        List.cons d rest =>
            match non_core_native_message d {
                Option.none => find_non_core_natives rest acc,
                Option.some m => find_non_core_natives rest (List.cons m acc),
            },
    }

/// The diagnostic for one def, or none when it is not a bodyless
/// `#[native]` reaching out of a core mote.
def non_core_native_message (d : Checked.Def) : Option CodegenDiagnostic :=
    match d {
        Checked.Def.mk {name, term := term_, attrs, ..} => native_scope_issue name term_ attrs,
    }

/// Staged in three small defs on purpose: `if ... then ... else` and the
/// nested `match` must each fit one line for the checker's surface forms
/// to elaborate (`validate.mo`'s own `#![partial]` note covers the same
/// limitation from the other side).
def native_scope_issue (name : NamePath) (term_ : Term) (attrs : List Attribute) : Option CodegenDiagnostic :=
    match strip_db_lams term_ {
        // A body -- even a partial one -- is a real function, not a table
        // claim.
        Term.hole => native_scope_issue_attrs name attrs,
        _ => Option.none,
    }

def native_scope_issue_attrs (name : NamePath) (attrs : List Attribute) : Option CodegenDiagnostic :=
    match attr_target "native" attrs {
        Option.none => Option.none,
        Option.some target => native_scope_issue_name name target,
    }

def native_scope_issue_name (name : NamePath) (target : String) : Option CodegenDiagnostic :=
    match name_module_text name {
        Option.none => Option.none,
        Option.some mp => native_scope_issue_mote name target (mote_of_module_text mp),
    }

def native_scope_issue_mote (name : NamePath) (target : String) (mote : String) : Option CodegenDiagnostic :=
    // An empty mote text means the name carried no module (a synthesized
    // or pre-qualification decl). It is not a claim on the table, so there
    // is nothing to judge -- and reporting "in mote ``" would be noise.
    if String.beq mote "" then Option.none
    else if is_core_mote mote then Option.none
    else Option.some (CodegenDiagnostic.non_core_native target (name_path_to_str name) mote)

/// The module text of a `NamePath`, from its first segment.
///
/// After qualification a def's name is `module::Name` (or
/// `module.sub::Name`), and `global_key_module_text` splits at the LAST
/// `::`, which is exactly the module/name boundary. An unqualified name
/// (a synthesized one) has no separator and yields none.
def name_module_text (name : NamePath) : Option String :=
    global_key_module_text (name_path_to_str name)

/// An `#[extern "c"]` declaration names a symbol in a FOREIGN library. It
/// must not bind a Monad runtime symbol (the `monad_*` functions in
/// runtime/src/): those have the uniform i64 native ABI and a safe
/// `#[native]` wrapper, which an extern call bypasses. If a mote needs
/// runtime functionality, add a `#[native]` in init/std with the full
/// wiring instead. This is checked over the reachable decls, like the
/// other gates.
#[partial]
pub def validate_no_monad_externs (decl_list : List Checked.Decl) : Result CodegenError (List Checked.Decl) :=
    validate_with decl_list (find_monad_externs (extract_defs decl_list) List.empty)

#[partial]
def find_monad_externs (defs : List Checked.Def) (acc : List CodegenDiagnostic) : List CodegenDiagnostic :=
    match defs {
        List.empty => acc,
        List.cons d rest =>
            match monad_extern_message d {
                Option.none => find_monad_externs rest acc,
                Option.some m => find_monad_externs rest (List.cons m acc),
            }
    }

def monad_extern_message (d : Checked.Def) : Option CodegenDiagnostic :=
    match d {
        Checked.Def.mk {name, attrs, ..} =>
            match has_attr (Identifier.id "extern") attrs {
                false => Option.none,
                true =>
                    match extern_link_name attrs {
                        Option.some link => monad_extern_check name link,
                        Option.none =>
                            // No explicit link_name: the C symbol defaults
                            // to the def's last name segment. After
                            // qualification that segment may carry a
                            // `modpath::` or `modpath.` prefix, so check
                            // all three spellings.
                            match name_path_last name {
                                Option.none => Option.none,
                                Option.some segment =>
                                    if String.starts_with "monad_" segment
                                        || String.contains segment "::monad_"
                                        || String.contains segment ".monad_"
                                    then Option.some (extern_message name segment)
                                    else Option.none,
                            },
                    },
            }
    }

def extern_message (name : NamePath) (link : String) : CodegenDiagnostic :=
    CodegenDiagnostic.monad_extern link (name_path_to_str name)

def monad_extern_check (name : NamePath) (link : String) : Option CodegenDiagnostic :=
    if String.starts_with "monad_" link
    then Option.some (extern_message name link)
    else Option.none

/// The last identifier of a name path, as written. Qualification may pack
/// `modpath::name` into a single segment, which is why the caller also
/// checks for a `::monad_` substring.
def last_identifier_name (ids : List Identifier) : Option String :=
    match ids {
        List.empty => Option.none,
        List.cons id rest =>
            match rest {
                List.empty => Option.some (show_identifier id),
                List.cons _ _ => last_identifier_name rest,
            }
    }

def name_path_last (name : NamePath) : Option String :=
    match name {
        NamePath.mk ids => last_identifier_name ids
    }

/// The explicit `link_name := "..."` of an `#[extern ...]` attribute, if
/// any. The fallback symbol (the def's own last name segment) is checked
/// in `monad_extern_message`.
def extern_link_name (attrs : List Attribute) : Option String :=
    match attrs {
        List.empty => Option.none,
        List.cons a rest =>
            match a {
                Attribute.mk aname aargs =>
                    if id_eq aname (Identifier.id "extern")
                    then find_link_name_arg aargs
                    else extern_link_name rest,
            }
    }

def link_name_value (v : AttrArg) : Option String :=
    match v {
        AttrArg.str s => Option.some s,
        _ => Option.none,
    }

def find_link_name_arg (args : List AttrArg) : Option String :=
    match args {
        List.empty => Option.none,
        List.cons a rest =>
            match a {
                AttrArg.named n v =>
                    if id_eq n (Identifier.id "link_name")
                    then link_name_value v
                    else find_link_name_arg rest,
                AttrArg.group group_args => find_link_name_arg group_args,
                _ => find_link_name_arg rest,
            }
    }

/// A bodyless `#[native X]` def compiles to a "return Unit" stub unless
/// X is wired into the native backend somewhere -- a
/// `native_runtime_fn_name` entry (the def compiles to a real wrapper
/// calling a runtime `monad_*` function) or an inline `native_op_table`
/// key (`lookup_native_any` on the def's own name, the same lookup every
/// direct call site's own fast path uses). This exact gap has now cost
/// two multi-hour runtime-debugging sessions: `String.length`'s "printed
/// a garbage heap address instead of `3`" repro (see its own doc comment
/// above) and the self-compiled v25 binary's SIGSEGV deep inside
/// `List_reverse_append` -- `String_to_list` stubbed to Unit,
/// `String.ends_with`/`String.reverse` then pattern-matching that Unit
/// object and walking a wild pointer out of `monad_get_field`. In both
/// cases the miscompile was silent and structural: `llc`'s IR verifier
/// passes it, only running the binary finds it. Fail fast instead, over
/// the REACHABLE decls (same reasoning as
/// `validate_no_unresolved_class_calls`'s own doc comment: a bug in dead
/// code the program never uses must not block a compile that works),
/// with the native target and enclosing def named directly.
///
/// Deliberately NOT covered: a native that IS in `native_op_table` but has
/// no `native_runtime_fn_name` entry still has its stub def emitted (direct
/// calls inline, but a VALUE-position reference -- `List.map I64.to_string
/// ids`, a class-instance method binding -- calls the stub global). That
/// narrower gap needs the def itself to compile a wrapper, not a validator;
/// left alone here rather than false-positive-ing every program that only
/// ever calls it directly.
///
/// That carve-out is now nearly empty, and the exception that ate it is
/// worth recording: the `I64_*` keys were the one group in
/// `native_op_table` with no runtime backing at all, and the missing half
/// was NOT benign. The stub's `alloc_constructor(0, 0)` result, applied
/// through `apply_closure*`, comes back as a constructor whose tag is
/// never `Bool.true`'s -- so a value-position `I64.beq`/`I64.lt` consumed
/// as a `Bool` answered FALSE for every operand pair, and it did so
/// silently (no crash, no link error). It stayed invisible until
/// `lang/src/core_eval.mo`'s `basic_native_table` passed `I64.beq` into
/// `native_i64_bool_binop`, which made the self-hosted meta-evaluator
/// compute `0 == 0` as false and quietly broke every `#[derive]`d
/// `BEq`/`BOrd` body. The family is wired now
/// (`native_runtime_fn_name`'s own `i64_*` group); `I64_ne` remains the
/// sole unwired key and is unreachable dead code.
#[partial]
pub def validate_no_unwired_natives (decl_list : List Checked.Decl) : Result CodegenError (List Checked.Decl) :=
    validate_with decl_list (find_unwired_native_defs (extract_defs decl_list))

/// One error message per reachable bodyless `#[native X]` def whose X is
/// wired nowhere -- see `validate_no_unwired_natives`'s own doc comment
/// for the fail-fast contract. Only BODYLESS natives are checked: a
/// real-bodied def compiles a real function whatever its attributes.
#[partial]
def find_unwired_native_defs (defs : List Checked.Def) : List CodegenDiagnostic :=
    List.reverse (find_unwired_native_defs_go defs List.empty)

#[partial]
def find_unwired_native_defs_go (defs : List Checked.Def) (acc : List CodegenDiagnostic) : List CodegenDiagnostic :=
    match defs {
        List.empty => acc,
        List.cons d rest =>
            match d {
                Checked.Def.mk {name, typ := _typ, term := term_, constraints := _constraints, attrs, vis := _vis, ..} =>
                    match strip_db_lams term_ {
                        Term.hole =>
                            match attr_target "native" attrs {
                                Option.some target =>
                                    match native_runtime_fn_name attrs {
                                        Option.some _ => find_unwired_native_defs_go rest acc,
                                        Option.none =>
                                            match lookup_native_any (def_symbol_name name) {
                                                Option.some _ => find_unwired_native_defs_go rest acc,
                                                Option.none =>
                                                    let def_name := name_path_to_str name in
                                                    find_unwired_native_defs_go rest (List.cons (CodegenDiagnostic.unwired_native target def_name) acc),
                                            },
                                    },
                                Option.none => find_unwired_native_defs_go rest acc,
                            },
                        _ => find_unwired_native_defs_go rest acc,
                    },
            },
    }

/// A reachable bodyless native the selected target cannot serve is a
/// compile error naming the native and the target, not a link failure or a
/// run-time trap. Runs on the REACHABLE decls, like the unwired check.
#[partial]
pub def validate_native_target_availability (kind : TargetKind) (triple : String) (decl_list : List Checked.Decl) : Result CodegenError (List Checked.Decl) :=
    validate_with decl_list (find_unavailable_native_defs kind triple (extract_defs decl_list))

#[partial]
def find_unavailable_native_defs (kind : TargetKind) (triple : String) (defs : List Checked.Def) : List CodegenDiagnostic :=
    List.reverse (find_unavailable_native_defs_go kind triple defs List.empty)

#[partial]
def find_unavailable_native_defs_go (kind : TargetKind) (triple : String) (defs : List Checked.Def) (acc : List CodegenDiagnostic) : List CodegenDiagnostic :=
    match defs {
        List.empty => acc,
        List.cons d rest =>
            match d {
                Checked.Def.mk {name, typ := _typ, term := term_, constraints := _constraints, attrs, vis := _vis, ..} =>
                    match strip_db_lams term_ {
                        Term.hole =>
                            match attr_target "native" attrs {
                                Option.none =>
                                    match extern_target_problem kind triple name attrs {
                                        Option.none => find_unavailable_native_defs_go kind triple rest acc,
                                        Option.some msg => find_unavailable_native_defs_go kind triple rest (List.cons msg acc),
                                    },
                                Option.some target =>
                                    match native_target_availability kind target {
                                        NativeAvailability.available =>
                                            find_unavailable_native_defs_go kind triple rest acc,
                                        NativeAvailability.unavailable reason =>
                                            let def_name := name_path_to_str name in
                                            find_unavailable_native_defs_go kind triple rest
                                                (List.cons (CodegenDiagnostic.unavailable_native target def_name triple (TargetKind.name kind) reason) acc),
                                    },
                            },
                        _ => find_unavailable_native_defs_go kind triple rest acc,
                    },
            },
    }

/// A `#[extern "c"]` binding that only exists on the web profile.
///
/// `motes/web_wasm` owns every browser extern and names each one `web_*`
/// (the prefix is also what keeps `validate_no_monad_externs` from treating
/// a browser import as a runtime symbol). On native/wasi the symbol has no
/// implementation at all, so a REACHABLE one is a compile error naming the
/// extern and the target instead of an `undefined symbol` at link -- the
/// same shape `native_target_availability` gives an unsupported native.
///
/// The check is reachability-based, not mote-based: `web_wasm`'s PURE parts
/// (`WebAbi`, `Glue.loader`) must keep running on every target, including
/// the golden and drift tests, so a whole-mote "web only" gate would be
/// wrong.
#[partial]
def extern_target_problem (kind : TargetKind) (triple : String) (name : NamePath) (attrs : List Attribute) : Option CodegenDiagnostic :=
    match kind {
        TargetKind.web => Option.none,
        _ =>
            match extern_link_name attrs {
                Option.none => Option.none,
                Option.some link =>
                    if String.starts_with "web_" link
                    then
                        let def_name := name_path_to_str name in
                        Option.some (CodegenDiagnostic.unavailable_extern link def_name triple (TargetKind.name kind)
                            "it is part of the browser boundary (motes/web_wasm), which only the web profile implements")
                    else Option.none,
            },
    }

/// `#[export "c"]` shape checks. Run only on the web profile: every other
/// target ignores the attribute (a library that declares exports must stay
/// testable natively), so there is nothing to enforce there.
///
/// What a web export must be, and why:
/// * a real def with a body -- the compiler exports the def's own code, it
///   does not synthesize a foreign binding;
/// * a single identifier segment -- the name becomes a JS property
///   (`instance.exports.oak_mount`), so a dotted `with`-block name or a
///   path is not addressable;
/// * not `main` -- `ren_main_and_wrap` renames that symbol, so the export
///   would point at nothing;
/// * monomorphic and constraint-free -- the exported symbol has the
///   uniform i64 ABI with no dictionary arguments, so a caller in JS could
///   not supply them;
/// * unique -- two exports on one name would collide at link.
/// Every program needs an entry point -- though on a wasm target the
/// entry may be `#[export]`ed defs rather than `main` (see
/// `empty_entry_is_legitimate` below).
///
/// Without this gate a file with no `main` compiled all the way to a
/// perfectly good `.ll` and then died in `ld` with
///
///     undefined reference to `main_monad'
///
/// -- a C symbol the user never wrote, reported by the linker at the end of
/// a full compile, naming nothing about the source. The shape that found this
/// is a proof-only module (`#[proof]` decls and nothing else): it has no
/// runtime representation at all, so it correctly emits no functions, and it
/// is meant to be IMPORTED rather than built on its own. `has_main`
/// (`codegen/src/emit.mo`) already asked the question -- it had simply never
/// been called; `rename_main` renames whatever it finds to `main_monad`, and
/// with nothing to rename the runtime's trampoline had no callee.
///
/// The test driver synthesizes its own entry point, so it never reaches
/// this; only a real build does.
#[partial]
def any_def_is_main (defs : List Checked.Def) : Bool :=
    match defs {
        List.empty => false,
        List.cons d rest =>
            match d {
                Checked.Def.mk {name, ..} => if ends_with_main (def_symbol_name name) then true else any_def_is_main rest,
            },
    }

/// A def whose name a wasm target EXPORTS: `#[export "c"]`.
///
/// The export attribute is the marker the build itself already trusts for
/// "this module is driven from outside, not through the runtime's entry".
/// Codegen turns each into a `wasm-ld --export`, and `platform_web.c`
/// reaches the runtime entry through a WEAK `main_monad` precisely so an
/// exports-only module can resolve it to 0 and return without calling.
#[partial]
def any_def_is_export (defs : List Checked.Def) : Bool :=
    match defs {
        List.empty => false,
        List.cons d rest =>
            match d {
                Checked.Def.mk {attrs, ..} => if has_attr (Identifier.id "export") attrs then true else any_def_is_export rest,
            },
    }

/// Whether `kind` links an entry that is legitimately EMPTY.
///
/// A program still needs an entry point, but on the `web` target the point
/// may be `#[export]`ed defs rather than `main`: `monad_main` calls the WEAK
/// `main_monad`, which `wasm-ld` resolves to 0 when no `main` was compiled,
/// and then returns without calling (`runtime/src/platform_web.c`). That is
/// the SPA shape -- JS drives the exports. `fixtures/wasm/export_only.mo` is
/// the standing proof, and `wasm/web/smoke/export_smoke.mjs` asserts the
/// module both exports `only_add` and tolerates `monad_main`.
///
/// `web` is the ONLY kind here, because it is the only one whose runtime
/// links the entry weakly. Every other kind declares `main_monad` STRONGLY,
/// so an exports-only module has nothing to resolve it with:
///
/// * `native` / `windows` -- `platform_posix.c` and `platform_win32.c` call
///   it directly, so such a module can only die in `ld` as `undefined
///   reference to 'main_monad'`: a C symbol the user never wrote, reported
///   at the end of a full compile. Reporting it up front is this gate's
///   whole purpose.
/// * `wasi` -- `platform_wasi.c`'s `main` calls it the same way, so a wasi
///   module with exports and no `main` is NOT linkable either. It looks
///   like the reactor shape but is not one: the runtime there is a command,
///   not a reactor, and nothing weakens the reference.
///
/// Excluding the three by NAME matters: `TargetKind.of_triple` falls back to
/// `native` for anything it does not recognise, so defaulting the other way
/// would silence the gate for every unknown triple.
#[partial]
def empty_entry_is_legitimate (kind : TargetKind) : Bool := match kind {
    TargetKind.native => false,
    TargetKind.windows => false,
    TargetKind.wasi => false,
    TargetKind.web => true,
}

/// `kind`'s entry gate: a build needs a `main`, unless the target can link
/// an exports-only module (see `empty_entry_is_legitimate`), or unless the
/// crate type has no entry point at all.
///
/// A `cdylib` is the second case: it is LOADED, not run, so demanding a
/// `main` in it is the wrong question. It still has to export something
/// (`any_def_is_export` below), because a shared object nothing can enter
/// is not a library, it is a mistake.
#[partial]
pub def validate_has_main (kind : TargetKind) (crate : CrateType)
    (decl_list : List Checked.Decl) : Result CodegenError (List Checked.Decl) :=
    let defs := extract_defs decl_list in
    if any_def_is_main defs
    then Result.ok decl_list
    else if Bool.and (Bool.or (empty_entry_is_legitimate kind)
        (Bool.not (CrateType.is_bin crate))) (any_def_is_export defs)
    then Result.ok decl_list
    else Result.err CodegenError.no_main

#[partial]
pub def validate_export_defs (kind : TargetKind) (crate : CrateType) (triple : String)
    (decl_list : List Checked.Decl) : Result CodegenError (List Checked.Decl) :=
    match kind {
        // A cdylib's exports ARE its surface -- that is what `dlsym` finds
        // -- so the duplicate and dotted-name rules apply to it exactly as
        // they do on web. A plain native `bin` keeps the historical
        // "ignored attribute" behaviour, which is what makes a library
        // declaring exports still testable natively.
        TargetKind.native =>
            if CrateType.is_bin crate then Result.ok decl_list
            else export_check triple decl_list,
        TargetKind.wasi => Result.ok decl_list,
        TargetKind.web => export_check triple decl_list,
        // Windows exports a def's own code through the native path exactly as
        // the host does, so the web profile's JS-addressing rules (single
        // identifier segment, no dots, no `main`) do not apply.
        TargetKind.windows =>
            if CrateType.is_bin crate then Result.ok decl_list
            else export_check triple decl_list,
    }

/// `export_check` takes a `triple` but does not read it: every rule it
/// enforces (duplicate names, a dotted name, an export called `main`, a
/// bodyless export, an implicit parameter, a constraint) is
/// ABI-independent, and the JS-single-segment concern lives in the wasm
/// path elsewhere. Kept in the signature so a future target-specific rule
/// has a place to key on without a second function.
#[partial]
def export_check (triple : String) (decl_list : List Checked.Decl) : Result CodegenError (List Checked.Decl) :=
    validate_with decl_list (find_export_msgs (extract_defs decl_list) List.empty List.empty)

#[partial]
def find_export_msgs (defs : List Checked.Def) (seen : List String) (acc : List CodegenDiagnostic) : List CodegenDiagnostic := match defs {
    List.empty => List.reverse acc,
    List.cons d rest => find_export_msgs_one d rest seen acc,
}

/// One def's contribution, split out of the list walk: a `let` bound to an
/// `if` inside a `match` arm is a shape the Rust host's checker rejects
/// ("expected a function type, found `String`"), while the self-hosted
/// checker accepts it -- so the shared code keeps the conservative shape.
#[partial]
def find_export_msgs_one (d : Checked.Def) (rest : List Checked.Def) (seen : List String) (acc : List CodegenDiagnostic) : List CodegenDiagnostic :=
    match export_def_name d {
        Option.none => find_export_msgs rest seen acc,
        Option.some plain =>
            find_export_msgs rest (List.cons plain seen) (export_msgs_for plain d seen acc),
    }

#[partial]
def export_msgs_for (plain : String) (d : Checked.Def) (seen : List String) (acc : List CodegenDiagnostic) : List CodegenDiagnostic :=
    let dup := export_dup_msg plain seen in
    let problems := List.append dup (export_def_problems plain d) in
    List.append (List.reverse problems) acc

#[partial]
def export_dup_msg (plain : String) (seen : List String) : List CodegenDiagnostic :=
    if List.contains_by (fn a b => String.beq a b) plain seen
    then List.cons (CodegenDiagnostic.duplicate_export plain) List.empty
    else List.empty

/// The JS-visible name of an `#[export "c"]` def, or `none` for every other
/// def.
#[partial]
def export_def_name (d : Checked.Def) : Option String :=
    match d {
        Checked.Def.mk {name, typ := _typ, term := _term, constraints := _constraints, attrs, vis := _vis, ..} =>
            if has_attr (Identifier.id "export") attrs then Option.some (unqualify_def_name (def_symbol_name name)) else Option.none,
    }

#[partial]
def export_def_problems (plain : String) (d : Checked.Def) : List CodegenDiagnostic :=
    match d {
        Checked.Def.mk {name, typ, term := term_, constraints, attrs, vis := _vis, ..} =>
            // `rename_main` renames the entry symbol (`ends_with_main`,
            // i.e. source name exactly `main`), so that export would leave
            // its thunk with no target.
            let main_problem := if ends_with_main (def_symbol_name name)
                then List.cons (CodegenDiagnostic.export_main plain) List.empty
                else List.empty in
            let shape_problem := if String.contains plain "."
                then List.cons (CodegenDiagnostic.export_dotted plain) List.empty
                else List.empty in
            let abi_problem := if export_abi_is_c attrs
                then List.empty
                else List.cons (CodegenDiagnostic.export_abi plain) List.empty in
            let body_problem := match strip_db_lams term_ {
                Term.hole => List.cons (CodegenDiagnostic.export_no_body plain) List.empty,
                _ => List.empty,
            } in
            let implicit_problem := if export_has_implicit_param typ
                then List.cons (CodegenDiagnostic.export_implicit plain) List.empty
                else List.empty in
            let constraint_problem := if List.is_empty constraints
                then List.empty
                else List.cons (CodegenDiagnostic.export_constraints plain) List.empty in
            // A cdylib's contract entry point is EMITTED (`contract_emit.mo`), so a
            // source def of that name would silently replace the artifact's own
            // contract with whatever the def returns -- and a loader would compare
            // against text no one rendered. Rejected for every non-`bin` target,
            // which is exactly the set the emitter runs for.
            let reserved_problem := if String.beq plain contract_export_name
                then List.cons (CodegenDiagnostic.export_reserved plain contract_export_name) List.empty
                else List.empty in
            List.append main_problem
                (List.append shape_problem
                    (List.append abi_problem
                        (List.append body_problem
                            (List.append implicit_problem
                                (List.append constraint_problem reserved_problem))))),
    }

/// Whether the def's `#[export ...]` attribute names the C ABI. Mirrors the
/// `#[extern]` check (`build_extern_info`), which requires a positional
/// `"c"`: an unknown ABI string is a diagnostic, never silently treated as
/// C.
#[partial]
def export_abi_is_c (attrs : List Attribute) : Bool := match attrs {
    List.empty => false,
    List.cons a rest =>
        match a {
            Attribute.mk aname aargs =>
                if id_eq aname (Identifier.id "export")
                then export_args_have_c aargs
                else export_abi_is_c rest,
        },
}

#[partial]
def export_args_have_c (args : List AttrArg) : Bool := match args {
    List.empty => false,
    List.cons a rest =>
        match a {
            AttrArg.str s => if String.beq s "c" then true else export_args_have_c rest,
            _ => export_args_have_c rest,
        },
}

#[partial]
def export_has_implicit_param (typ : Term) : Bool := match term_peel typ {
    Term.pi b _ body => if binder_is_explicit b then export_has_implicit_param body else true,
    _ => false,
}

/// Fail fast on a SURFACE form (`Literal.match_`, `if_`, `struct_lit`,
/// `struct_update`) that reached codegen: the checker's job is to turn every
/// one of them into `Term.elim`/`Term.con` before this pipeline sees it, and
/// what is left here is the evidence that it did not.
///
/// The struct half is the older rule. `compile_lit_ir` compiles
/// `struct_lit`/`struct_update` to `void_val` -- a silent placeholder written
/// on the assumption that `lang/typecheck/infer.mo`'s
/// `type_check_struct_lit` ALWAYS desugars them first (see its own doc
/// comment there). That assumption holds
/// only for a def that elaboration actually SUCCEEDED on:
/// `elaborate_module_decls_best_effort` is best-effort by design, and
/// when `type_check` fails for a def it keeps the ORIGINAL, un-desugared
/// decl and codegen proceeds anyway. A bare struct literal with no
/// `: StructName` annotation and no expected type from context (the
/// literal `type_check_struct_lit` rejects with "cannot infer struct
/// type for struct literal") is exactly such a def, and `compile`/
/// `check` typecheck only the TARGET file -- so one written in a
/// DEPENDENCY module is never diagnosed anywhere and goes straight to
/// `void_val`.
///
/// That cost a full ladder rung. `check_file_cached` (lang/module.mo)
/// returned `{ result := { path := ..., diagnostics := ... }, cache :=
/// ... }` under a `return`; the self-compiled binary printed
/// `FAIL   (0 error(s))` -- empty path, and a `diagnostics` value that
/// answered "cons" to `run_check_loop`'s match while `List.length` read
/// it as empty -- then `print_diagnostics` recursed on its garbage tail
/// until the 16MB stack was gone (SIGSEGV, no output, frame-pointer
/// chain destroyed). Same silent-structural-miscompile shape as the
/// unwired-native stubs above: `llc` verifies it, only running the
/// binary finds it.
///
/// Reachable decls only, same reasoning as
/// `validate_no_unwired_natives`. For a struct literal the fix at the
/// reported site is to bind it to a local with an explicit type annotation
/// first (AGENTS.md's rule-1 pitfall); a surviving `match_`/`if_` is always
/// a checker bug.
#[partial]
def validate_no_surface_forms (decl_list : List Checked.Decl) : Result CodegenError (List Checked.Decl) :=
    validate_with decl_list (find_surface_form_defs (extract_defs decl_list))

/// One message per reachable def whose body still contains a surface form
/// -- see `validate_no_surface_forms`'s own doc comment.
#[partial]
def find_surface_form_defs (defs : List Checked.Def) : List CodegenDiagnostic :=
    List.reverse (find_surface_form_defs_go defs List.empty)

#[partial]
def find_surface_form_defs_go (defs : List Checked.Def) (acc : List CodegenDiagnostic) : List CodegenDiagnostic :=
    match defs {
        List.empty => acc,
        List.cons d rest =>
            match d {
                Checked.Def.mk {name, typ := _typ, term := term_, constraints := _constraints, attrs := _attrs, vis := _vis, ..} =>
                    if term_has_surface_form term_
                    then
                        let def_name := name_path_to_str name in
                        find_surface_form_defs_go rest
                            (List.cons (CodegenDiagnostic.surface_form_survived def_name) acc)
                    else find_surface_form_defs_go rest acc,
            },
    }

/// Structural walk for a surviving surface form anywhere inside `t`. This gate's whole reason
/// for existing is that its caller runs on BEST-EFFORT decls -- a def
/// `type_check` rejected is left un-elaborated and codegen proceeds on it
/// anyway (see this file's own doc comment above on the SIGSEGV that
/// shape caused) -- so, unlike a gate that only ever sees type-checked
/// terms, this one is exactly where a leftover `Term.quote_`/`var_macro`
/// is most likely to still be sitting; it must cover them for real.
def term_has_surface_form (t : Term) : Bool := match t {
    Term.var _idx _dbg => false,
    Term.lam _dbg typ body => term_has_surface_form typ || term_has_surface_form body,
    // Merged; inert on the folded flavour -- a quantifier's domain is a
    // sort, and a sort carries no struct literal.
    Term.pi _b arg ret => term_has_surface_form arg || term_has_surface_form ret,
    Term.app fun_ arg_ => term_has_surface_form fun_ || term_has_surface_form arg_,
    Term.ntv native => native_has_surface_form native,
    Term.con con_ => con_has_surface_form con_,
    Term.lit lit_ => lit_has_surface_form lit_,
    // A sort carries no struct literal.
    Term.sort _level => false,
    Term.hole => false,
    // A bare macro-template var carries no struct literal, same as `var`.
    Term.var_macro _idx _dbg => false,
    // Must recurse, mirroring the `ctx` arm below: a struct literal can sit
    // under an unexpanded quote.
    Term.quote_ inner => term_has_surface_form inner,
    // Must recurse, or a struct literal under a located term passes the
    // gate and later compiles to a `void_val` placeholder.
    Term.ctx _loc inner => term_has_surface_form inner,
    // Must recurse: once `PathP` takes type arguments a struct literal can
    // sit under one, and this gate is what keeps it from reaching the
    // `void_val` placeholder.
    Term.cubical c => match c { { prim := _, args := args } => terms_have_surface_form args },
    // Must recurse into all five term-bearing fields, same reason as
    // `ctx`/`cubical` above. Destructured, not projected through `e.`,
    // like the `cubical` arm just above -- the termination checker's
    // structural-decrease proof needs the pattern-bound form.
    Term.elim e =>
        match e {
            { inductive := _,
                levels := _,
                params := params,
                indices := indices,
                motive := motive,
                minors := minors,
                scrutinee := scrutinee } =>
                    terms_have_surface_form params
                        || terms_have_surface_form indices
                        || term_has_surface_form motive
                        || minors_have_surface_form minors
                        || term_has_surface_form scrutinee,
        },
    // A projection is a legitimate surface form all the way through (it is
    // what `a.f` now elaborates to), so it recurses rather than reporting:
    // only a `quote_`/`var_macro` reaching here is a diagnostic.
    Term.proj _ctor _idx inner => term_has_surface_form inner,
}

def terms_have_surface_form (ts : List Term) : Bool := match ts {
    List.empty => false,
    List.cons x rest => term_has_surface_form x || terms_have_surface_form rest,
}

def minors_have_surface_form (ms : List Minor) : Bool := match ms {
    List.empty => false,
    List.cons m rest =>
        match m {
            Minor.case body => term_has_surface_form body || minors_have_surface_form rest,
            Minor.impossible => minors_have_surface_form rest,
        },
}

/// The four SURFACE constructors the checker must have turned into
/// `Term.elim`/`Term.con` before codegen sees them. Their arguments are not
/// walked: whether they are well-formed is irrelevant once the form itself
/// is a survivor.
def lit_has_surface_form (l : Literal) : Bool := match l {
    Literal.num _n _suffix => false,
    Literal.flt _text _suffix => false,
    Literal.str _s => false,
    Literal.char _c => false,
    Literal.if_ _cond _then_ _else_ => true,
    Literal.match_ _scrutinee _cases => true,
    Literal.struct_lit _fields _type_name => true,
    Literal.struct_update _base _fields => true,
}

#[partial]
def native_has_surface_form (n : Native) : Bool := match n {
    Native.mk _name _num_args args => opt_terms_have_surface_form args,
}

#[partial]
def con_has_surface_form (c : Con) : Bool := match c {
    Con.mk _name _typ_name _num_args args => opt_terms_have_surface_form args,
}

#[partial]
def opt_terms_have_surface_form (args : List (Option Term)) : Bool := match args {
    List.empty => false,
    List.cons opt_ rest =>
        match opt_ {
            Option.some t => term_has_surface_form t || opt_terms_have_surface_form rest,
            Option.none => opt_terms_have_surface_form rest,
        },
}

/// Fail-fast gate for a `Term.elim` codegen cannot compile: its inductive is
/// not among the program's decls, or its minors do not line up with that
/// inductive's constructors (`elim_arms`). `compile_elim_ir` would otherwise
/// reach `crash_elim_reached_codegen` with no def name. Reachable defs, body
/// and declared type.
#[partial]
pub def validate_elims_well_formed (inds : List Checked.Inductive) (decl_list : List Checked.Decl) : Result CodegenError (List Checked.Decl) :=
    validate_with decl_list (ill_formed_elim_defs (elim_inductive_table inds) (extract_defs decl_list) List.empty)

#[partial]
def ill_formed_elim_defs (inds : HashMap String Checked.Inductive) (defs : List Checked.Def) (acc : List CodegenDiagnostic)
    : List CodegenDiagnostic :=
    match defs {
        List.empty => List.reverse acc,
        List.cons d rest =>
            match first_ill_formed_elim inds [d.typ, d.term] {
                Option.none => ill_formed_elim_defs inds rest acc,
                Option.some reason =>
                    ill_formed_elim_defs inds rest
                        (List.cons (CodegenDiagnostic.ill_formed_elim (name_path_to_str d.name) reason) acc),
            },
    }

/// The first ill-formed `Elim` in `ts`, depth first, as a reason.
#[partial]
def first_ill_formed_elim (inds : HashMap String Checked.Inductive) (ts : List Term) : Option String :=
    match ts {
        List.empty => Option.none,
        List.cons t rest =>
            match elim_problem inds t {
                Option.some reason => Option.some reason,
                Option.none =>
                    match first_ill_formed_elim inds (term_children t) {
                        Option.some reason => Option.some reason,
                        Option.none => first_ill_formed_elim inds rest,
                    },
            },
    }

def elim_problem (inds : HashMap String Checked.Inductive) (t : Term) : Option String :=
    match t {
        Term.elim e =>
            match elim_inductive_find inds e.inductive {
                Option.none => Option.some (String.concat "unknown inductive " (show_name_path e.inductive)),
                Option.some ind =>
                    // `elim_lower`'s arm API still speaks the legacy
                    // `Inductive`; delete this bridge when it moves (S5.7).
                    match elim_arms (Checked.inductive_to_inductive ind) e {
                        Result.err reason => Option.some reason,
                        Result.ok _ => Option.none,
                    },
            },
        _ => Option.none,
    }

/// One message per LLVM symbol claimed by two or more reachable defs.
#[partial]
def validate_no_colliding_def_symbols (decl_list : List Checked.Decl) : Result CodegenError (List Checked.Decl) :=
    validate_with decl_list (colliding_def_symbol_msgs (extract_defs decl_list) str_map_empty)

#[partial]
def colliding_def_symbol_msgs (defs : List Checked.Def) (seen : HashMap String Bool) : List CodegenDiagnostic :=
    match defs {
        List.empty => List.empty,
        List.cons d rest =>
            let sym := def_symbol_name d.name in
            match str_map_lookup sym seen {
                Option.some _ =>
                    List.cons (CodegenDiagnostic.duplicate_symbol sym)
                        (colliding_def_symbol_msgs rest seen),
                Option.none =>
                    if reserved_runtime_symbol sym
                    then List.cons (CodegenDiagnostic.runtime_symbol_collision sym)
                        (colliding_def_symbol_msgs rest (str_map_insert sym true seen))
                    else colliding_def_symbol_msgs rest (str_map_insert sym true seen),
            },
    }

/// The symbols the C runtime and the generated runtime natives already
/// own. A def landing on one of these is dropped by `dedup_funcs_by_name`
/// exactly like a def-vs-def collision -- `compile_db_module_with_debug`
/// concatenates `runtime_native_functions` ahead of the compiled defs,
/// so the runtime one wins and the real def vanishes.
#[partial]
def reserved_runtime_symbol (sym : String) : Bool :=
    if runtime_func_name_matches runtime_native_functions sym then true
    else runtime_decl_name_matches runtime_declarations sym

#[partial]
def runtime_func_name_matches (funcs : List LLVMFunction) (sym : String) : Bool := match funcs {
    List.empty => false,
    List.cons f rest => if String.beq (f.name) sym then true else runtime_func_name_matches rest sym,
}

#[partial]
def runtime_decl_name_matches (decls : List LLVMDeclaration) (sym : String) : Bool := match decls {
    List.empty => false,
    List.cons d rest =>
        match d {
            LLVMDeclaration.mk name _params _ret =>
                if String.beq name sym then true else runtime_decl_name_matches rest sym,
        },
}

/// Every function symbol reachable from `funcs` as a CALL TARGET -- the
/// `fn_name` of every `call`, plus every `fn_ref` (a callee named
/// directly by symbol rather than through a register).
#[partial]
def collect_call_targets (funcs : List LLVMFunction) : List String := match funcs {
    List.empty => List.empty,
    List.cons f rest =>
        match f {
            LLVMFunction.mk _name _params _ret _blocks _dbg =>
                List.append (call_targets_in_blocks (f.blocks)) (collect_call_targets rest),
        },
}

#[partial]
def call_targets_in_blocks (bs : List LLVMBasicBlock) : List String := match bs {
    List.empty => List.empty,
    List.cons b rest =>
        match b {
            LLVMBasicBlock.mk _label instrs =>
                List.append (call_targets_in_instrs instrs) (call_targets_in_blocks rest),
        },
}

#[partial]
def call_targets_in_instrs (is_ : List LLVMInstruction) : List String := match is_ {
    List.empty => List.empty,
    List.cons i rest => List.append (call_targets_in_instr i) (call_targets_in_instrs rest),
}

#[partial]
def call_targets_in_instr (i : LLVMInstruction) : List String := match i {
    LLVMInstruction.assign _t v => call_targets_in_value v,
    LLVMInstruction.ret v => call_targets_in_value v,
    LLVMInstruction.branch c _t _e => call_targets_in_value c,
    LLVMInstruction.store v _pty p => List.append (call_targets_in_value v) (call_targets_in_value p),
    LLVMInstruction.jump _l => List.empty,
    LLVMInstruction.comment _t => List.empty,
    // Same reachability treatment as `assign`/`ret`/`branch`/`store`
    // above -- a `call_void` calls a real function (`monad_release`,
    // currently) and must be tracked or reachability would strip a
    // declaration something in this instruction list genuinely calls.
    LLVMInstruction.call_void v => call_targets_in_value v,
    // Calls no one -- must stay empty, or reachability would keep a def alive
    // that nothing actually references.
    LLVMInstruction.loc_marker _loc => List.empty,
}

/// Total walk over `LLVMValue`. Every arm is spelled out rather than
/// falling through a wildcard: a new value constructor that can carry a
/// callee must fail to compile here rather than silently escape the
/// gate.
#[partial]
def call_targets_in_value (v : LLVMValue) : List String := match v {
    LLVMValue.call fn_name _rt args _tail => List.cons fn_name (call_targets_in_values args),
    LLVMValue.fn_ref name => List.cons name List.empty,
    LLVMValue.add a b => call_targets_in_pair a b,
    LLVMValue.sub a b => call_targets_in_pair a b,
    LLVMValue.mul a b => call_targets_in_pair a b,
    LLVMValue.sdiv a b => call_targets_in_pair a b,
    LLVMValue.udiv a b => call_targets_in_pair a b,
    LLVMValue.urem a b => call_targets_in_pair a b,
    LLVMValue.srem a b => call_targets_in_pair a b,
    LLVMValue.and_ a b => call_targets_in_pair a b,
    LLVMValue.or_ a b => call_targets_in_pair a b,
    LLVMValue.xor_ a b => call_targets_in_pair a b,
    LLVMValue.shl_ a b => call_targets_in_pair a b,
    LLVMValue.lshr_ a b => call_targets_in_pair a b,
    LLVMValue.ashr a b => call_targets_in_pair a b,
    LLVMValue.icmp_eq a b => call_targets_in_pair a b,
    LLVMValue.icmp_ne a b => call_targets_in_pair a b,
    LLVMValue.icmp_slt a b => call_targets_in_pair a b,
    LLVMValue.icmp_sgt a b => call_targets_in_pair a b,
    LLVMValue.icmp_ult a b => call_targets_in_pair a b,
    LLVMValue.icmp_ugt a b => call_targets_in_pair a b,
    LLVMValue.zext v2 _f _t => call_targets_in_value v2,
    LLVMValue.trunc v2 _f _t => call_targets_in_value v2,
    LLVMValue.ptrtoint v2 _f _t => call_targets_in_value v2,
    LLVMValue.inttoptr v2 _f _t => call_targets_in_value v2,
    LLVMValue.bitcast v2 _f _t => call_targets_in_value v2,
    LLVMValue.sext v2 _f _t => call_targets_in_value v2,
    LLVMValue.typed v2 _t => call_targets_in_value v2,
    LLVMValue.gep base _idxs => call_targets_in_value base,
    LLVMValue.load _ty _pty p => call_targets_in_value p,
    // `entry` is an already-rendered text fragment (`global_fn_ptr_text`'s
    // `bitcast (... @"name" to i8*)`), not a bare symbol, so the callee
    // it names is not extractable here without re-parsing it. It is
    // always a shim emitted into this same function list by the site
    // that built it, so it cannot dangle -- the env values still get
    // walked.
    LLVMValue.alloc_closure _entry _arity env => call_targets_in_values env,
    LLVMValue.alloc_constructor _tag fields => call_targets_in_values fields,
    LLVMValue.native_op _op args => call_targets_in_values args,
    LLVMValue.phi pairs => call_targets_in_phis pairs,
    LLVMValue.int_ _n => List.empty,
    LLVMValue.int32_ _n => List.empty,
    LLVMValue.bool_ _b => List.empty,
    LLVMValue.void_val => List.empty,
    LLVMValue.var_ _n => List.empty,
    LLVMValue.parm_ _i => List.empty,
    LLVMValue.global_ _n => List.empty,
}

#[partial]
def call_targets_in_pair (a : LLVMValue) (b : LLVMValue) : List String :=
    List.append (call_targets_in_value a) (call_targets_in_value b)

#[partial]
def call_targets_in_values (vs : List LLVMValue) : List String := match vs {
    List.empty => List.empty,
    List.cons v rest => List.append (call_targets_in_value v) (call_targets_in_values rest),
}

#[partial]
def call_targets_in_phis (ps : List PhiPair) : List String := match ps {
    List.empty => List.empty,
    List.cons p rest =>
        match p {
            PhiPair.mk v _label => List.append (call_targets_in_value v) (call_targets_in_phis rest),
        },
}

#[partial]
def build_defined_symbol_set (funcs : List LLVMFunction) (decls : List LLVMDeclaration) : HashMap String Bool :=
    add_decl_symbols decls (add_func_symbols funcs str_map_empty)

#[partial]
def add_func_symbols (funcs : List LLVMFunction) (acc : HashMap String Bool) : HashMap String Bool := match funcs {
    List.empty => acc,
    List.cons f rest => add_func_symbols rest (str_map_insert (f.name) true acc),
}

#[partial]
def add_decl_symbols (decls : List LLVMDeclaration) (acc : HashMap String Bool) : HashMap String Bool := match decls {
    List.empty => acc,
    List.cons d rest =>
        match d {
            LLVMDeclaration.mk name _params _ret => add_decl_symbols rest (str_map_insert name true acc),
        },
}

#[partial]
def missing_call_targets (targets : List String) (defined : HashMap String Bool) : List String := match targets {
    List.empty => List.empty,
    List.cons t rest =>
        match str_map_lookup t defined {
            Option.some _ => missing_call_targets rest defined,
            Option.none => List.cons t (missing_call_targets rest defined),
        },
}

/// Strip lambda and quantifier prefixes from a de Bruijn Term body.
// Peels, for the same reason `collect_db_params` does: this decides
// whether a def is a BODYLESS native by stripping lams and testing for
// `Term.hole`, and a wrapper around the hole makes a real native look
// bodied -- silently skipping the unwired-native gate.
#[partial]
def strip_db_lams (term_ : Term) : Term := match term_peel term_ {
    Term.lam _dbg _typ body => strip_db_lams body,
    // One arm, two flavours. A quantifier is stripped exactly as the old
    // `Term.forall` arm stripped it; an EXPLICIT binder is not, matching the
    // old `Term.pi` catch-all -- and it must keep returning `term_` (the
    // wrapper) rather than the peeled `dom`, for the reason the note below
    // gives.
    Term.pi b _dom body =>
        if binder_is_explicit b then term_ else strip_db_lams body,
    // Returns the term WITH its wrapper, not the peeled one. Peeling is
    // only needed to see THROUGH a wrapper to a binder; the term this
    // finally lands on is the def's body, and its position is the one a
    // function most wants -- `compile_db_def_ir_body` compiles exactly
    // this, so peeling here would silently discard it.
    _ => term_,
}

// --- Elaboration-handoff measurement (codegen-from-checker, stage 11.0) ---
//
// What the checker left for codegen's syntactic fallbacks to cover. Report
// only: nothing here gates a build.

/// Per-bare-constructor-name claim counts, for the tag/arity keying that
/// resolves a constructor by spelling instead of by owner.
pub struct CtorSpread {
    counts : HashMap String I64,
    first : HashMap String I64,
    arity_multi : HashMap String Bool,
    bare_names : I64,
    multi_owner : I64,
    multi_arity : I64,
}

#[partial]
def scan_ctor_spread (claims : List CtorClaim) (st : CtorSpread) : CtorSpread := match claims {
    List.empty => st,
    List.cons cl rest =>
        match cl {
            CtorClaim.mk bare arity _qualified =>
                let st2 : CtorSpread := match str_map_lookup bare st.counts {
                    Option.none => { st with counts := str_map_insert bare 1 st.counts, first := str_map_insert bare arity st.first, bare_names := st.bare_names + 1 },
                    Option.some n =>
                        let st_n : CtorSpread := { st with counts := str_map_insert bare (n + 1) st.counts, multi_owner := if n == 1 then st.multi_owner + 1 else st.multi_owner } in
                        match str_map_lookup bare st.first {
                            Option.none => st_n,
                            Option.some a0 =>
                                if a0 == arity then st_n
                                else match str_map_lookup bare st.arity_multi {
                                    Option.some _ => st_n,
                                    Option.none => { st_n with arity_multi := str_map_insert bare true st_n.arity_multi, multi_arity := st_n.multi_arity + 1 },
                                },
                        }
                } in
                scan_ctor_spread rest st2,
        },
}

#[partial]
def reachable_def_names (defs : List Checked.Def) (acc : HashMap String Bool) : HashMap String Bool := match defs {
    List.empty => acc,
    List.cons d rest => reachable_def_names rest (str_map_insert (def_symbol_name d.name) true acc),
}

#[partial]
def restrict_decls_to_names (names : HashMap String Bool) (decls : List Checked.Decl) : List Checked.Decl := match decls {
    List.empty => List.empty,
    List.cons d rest =>
        match d {
            Checked.Decl.def_cd def_ =>
                match str_map_lookup (def_symbol_name def_.name) names {
                    Option.some _ => List.cons d (restrict_decls_to_names names rest),
                    Option.none => restrict_decls_to_names names rest,
                },
            _ => restrict_decls_to_names names rest,
        },
}

#[partial]
def stats_take (xs : List String) (n : I64) : List String :=
    if I64.lt n 1 then List.empty
    else match xs {
        List.empty => List.empty,
        List.cons x rest => List.cons x (stats_take rest (n - 1)),
    }

#[partial]
def print_stats_lines (ls : List String) : IO Unit := match ls {
    List.empty => return unit,
    List.cons l rest => do { println l; print_stats_lines rest },
}

/// Print the handoff report when `verbose` or `MONAD_ELAB_STATS` is set.
/// `elaborated` is the decl list straight out of elaboration (before
/// `resolve_class_calls_decls`); `reachable` is the final filtered list.
///
/// The `MONAD_STRICT_ELAB` INTERIM SWITCH that lived here is gone
/// (2026-10-25, standing checker-gaps Item 11): the gate
/// (`validate_reachable_elaborated`, `codegen/emit.mo`) is now
/// unconditional. The switch existed because the self-compile had 55 decls
/// (34 reachable) failing to elaborate on bare-name collisions (`Param` in
/// lang/types.mo and init/meta.mo, `MatchArm` in lang/core_ir.mo and
/// init/meta.mo, and the constructors those drag in); qualified-name
/// resolution removed them and the re-measure reports `swallowed=0`.
/// `MONAD_ELAB_STATS` stays -- it is a diagnostic, not a policy.
#[partial]
pub def report_elab_stats (verbose : Bool) (failed : List String) (elaborated : List Checked.Decl) (reachable : List Checked.Decl) : IO Unit := do {
    let env <- get_env "MONAD_ELAB_STATS";
    let on : Bool := verbose || (match env { Option.some _ => true, Option.none => false });
    if not on then return unit else do {
        let classes := extract_classes elaborated;
        let reach_elab := restrict_decls_to_names (reachable_def_names (extract_defs reachable) str_map_empty) elaborated;
        let cc_all := find_unresolved_class_calls_decls classes elaborated;
        let cc_reach := find_unresolved_class_calls_decls classes reach_elab;
        let sl_all := find_surface_form_defs (extract_defs elaborated);
        let sl_reach := find_surface_form_defs (extract_defs reach_elab);
        let spread0 : CtorSpread := { counts := str_map_empty, first := str_map_empty, arity_multi := str_map_empty, bare_names := 0, multi_owner := 0, multi_arity := 0 };
        let spread := scan_ctor_spread (List.reverse (collect_ctor_claims_inds (extract_inductives reachable) List.empty)) spread0;
        let l_swallowed : String := "elab_stats: swallowed=" ++ I64.to_string (List.length failed);
        let swallowed_lines : List String := List.map (fn m => "elab_stats: swallowed " ++ m) (stats_take failed 100);
        let l_calls : String := "elab_stats: unresolved_class_call_sites graph=" ++ I64.to_string (List.length cc_all) ++ " reachable=" ++ I64.to_string (List.length cc_reach);
        let l_lits : String := "elab_stats: surface_form_survived_defs graph=" ++ I64.to_string (List.length sl_all) ++ " reachable=" ++ I64.to_string (List.length sl_reach);
        let l_ctors : String := "elab_stats: ctor_bare_names reachable=" ++ I64.to_string spread.bare_names ++ " multi_owner=" ++ I64.to_string spread.multi_owner ++ " multi_arity=" ++ I64.to_string spread.multi_arity;
        let samples : List String := List.map (fn m => "elab_stats: sample " ++ m) (stats_take cc_reach 5);
        print_stats_lines (List.append [l_swallowed, l_calls, l_lits, l_ctors] (List.append swallowed_lines samples))
    }
}
