/// Decl-list manipulation and reachability.
///
/// The small vocabulary the backend uses to get from "every module's
/// declarations, flattened" to "the declarations actually worth
/// compiling": pull the checked defs and inductives out of a decl list,
/// and walk the call graph from an entry point to discard everything the
/// program cannot reach.
///
/// The input is the post-check family (`Checked.Decl`), not the legacy
/// `Decl`: codegen runs after elaboration, so the forms it used to filter
/// out (infix/use/open/scoped-open/macros) cannot be present. The one
/// exception is `collect_all_decls_from_modules`, which runs BEFORE
/// qualification and therefore stays on `List Decl` until S5.7.
///
/// `filter_reachable_decls` takes its root symbol EXPLICITLY. There is
/// no sensible default: every def carries its module now
/// (`cli.main::main`), so the literal `"main"` this used to assume
/// names nothing, and a wrapper supplying it would quietly return an
/// empty closure.
use llvm::strmap {str_map_empty, str_map_insert, str_map_lookup}
use std::list {List.filter_map}
use lang::checked {
    Checked.Class, Checked.Decl, Checked.Def, Checked.Inductive, Checked.Param, Checked.Struct,
    Checked.dict_synthetic_inductive, Checked.struct_synthetic_inductive,
}
use lang::types {
    Attribute, Decl, Identifier, NamePath, Term,
    binder_is_explicit, has_attr, show_name_path, term_peel,
}
use lang::module {ModuleInfo, module_decls_of}
use lib::symbols {def_symbol_name}
use lang::name_text {unqualify_def_name}
use lib::free_names {collect_referenced_names}
use lib::util {}
use std::map {HashMap}

/// Extract `def_cd` entries from a checked decl list. A def that used to
/// be wrapped in `Decl.scoped_open_d` is already invisible: the checked
/// conversion drops every pre-check form.
///
/// Accumulator-passing, like every list builder in this module. These
/// run over the WHOLE program's flattened declarations -- 3,817 defs for
/// the compiler itself -- and the natural `List.cons x (recurse rest)`
/// shape holds one native frame per declaration. A `gdb` sample of a
/// self-compile sitting in `filter_reachable` caught exactly that:
/// thousands of stacked `extract_defs` frames with `alloc_constructor ->
/// GC_malloc_kind -> GC_collect_or_expand -> GC_mark_from` on top.
/// Boehm marks conservatively from the whole stack at every collection,
/// so depth here is paid again on each of the hundreds of collections
/// these allocations trigger.
#[partial]
def def_of_decl (d : Checked.Decl) : Option Checked.Def := match d {
    Checked.Decl.def_cd def_ => Option.some def_,
    _ => Option.none,
}

#[partial]
def extract_defs (decl_list : List Checked.Decl) : List Checked.Def :=
    List.filter_map def_of_decl decl_list

/// Extract struct_d entries from a list of Decl.
///
/// Structs are deliberately NOT part of `extract_inductives` (a struct
/// stays `Checked.Decl.struct_cd` all the way to codegen -- see `constructor_tag_at`'s
/// own note on why a struct `mk` gets no tag-map entry), but their
/// implicit `mk` constructor still needs its FIELD COUNT reachable: a
/// value-position reference to it (`Point.mk x y`, what a decl-gen macro's
/// `e_ctor` reifies to -- `std/derive.mo`'s `lens_setter`) has to be
/// recognized as a constructor application rather than an ordinary call to
/// some function named `Point.mk`, which is what compiled to
/// `llc: use of undefined value '@Point.mk'` in `examples/derive.mo`.
/// Collected separately so that reaching it costs the tag map nothing.
///
/// That is why `filter_reachable_decls` has to CARRY the struct decls
/// through: this runs on the codegen decl list, which reachability has
/// already reduced to defs plus inductives (see its own doc comment), so
/// a struct left behind there is a struct this function never sees --
/// and the reference above silently goes back to being an undefined
/// function call.
#[partial]
def inductive_of_decl (d : Checked.Decl) : Option Checked.Inductive := match d {
    Checked.Decl.inductive_cd ind => Option.some ind,
    _ => Option.none,
}

#[partial]
def extract_inductives (decl_list : List Checked.Decl) : List Checked.Inductive :=
    List.filter_map inductive_of_decl decl_list

#[partial]
def struct_of_decl (d : Checked.Decl) : Option Checked.Struct := match d {
    Checked.Decl.struct_cd s => Option.some s,
    _ => Option.none,
}

#[partial]
def extract_structs (decl_list : List Checked.Decl) : List Checked.Struct :=
    List.filter_map struct_of_decl decl_list

/// The class declarations in `decl_list` -- kept in a reachable list for the
/// same reason inductives and structs are: the D5 dictionary inductive is
/// derived from its class, and a `Term.elim` names it.
#[partial]
def class_of_decl (d : Checked.Decl) : Option Checked.Class := match d {
    Checked.Decl.class_cd c => Option.some c,
    _ => Option.none,
}

#[partial]
def extract_classes (decl_list : List Checked.Decl) : List Checked.Class :=
    List.filter_map class_of_decl decl_list

/// Named rather than inline lambdas: a dotted constructor reference inside
/// an INFERRED lambda resolves its result type by the type's bare tail
/// (`Decl`, `Struct`), which still names the legacy twin until S5.8 deletes
/// it. A declared return type pins the intended family.
#[partial]
def class_as_decl (c : Checked.Class) : Checked.Decl := Checked.Decl.class_cd c

#[partial]
def def_as_decl (d : Checked.Def) : Checked.Decl := Checked.Decl.def_cd d

#[partial]
def inductive_as_decl (i : Checked.Inductive) : Checked.Decl := Checked.Decl.inductive_cd i

#[partial]
def struct_as_decl (s : Checked.Struct) : Checked.Decl := Checked.Decl.struct_cd s

#[partial]
def map_class_decl (classes : List Checked.Class) : List Checked.Decl :=
    List.map class_as_decl classes

/// Every inductive a `Term.elim` can name: the declared ones, each struct's
/// synthetic one-constructor inductive (`struct_synthetic_inductive`), and
/// each class's dictionary inductive (`dict_synthetic_inductive`) -- the D5
/// projection is an `Elim` over the last of those.
#[partial]
def elim_inductives (decl_list : List Checked.Decl) : List Checked.Inductive :=
    List.append (extract_inductives decl_list)
        (List.append
            (List.map Checked.struct_synthetic_inductive (extract_structs decl_list))
            (List.map Checked.dict_synthetic_inductive (extract_classes decl_list)))

/// `inds` keyed the way `Elim.inductive` is looked up (`elim_inductive_find`).
/// Emit (`CodegenCtx.inductives`) and the gate (`validate_elims_well_formed`)
/// share it, so the gate accepts exactly the `Elim`s emit can compile.
#[partial]
def elim_inductive_table (inds : List Checked.Inductive) : HashMap String Checked.Inductive :=
    elim_inductive_table_go inds str_map_empty

#[partial]
def elim_inductive_table_go (inds : List Checked.Inductive) (acc : HashMap String Checked.Inductive) : HashMap String Checked.Inductive :=
    match inds {
        List.empty => acc,
        List.cons ind rest => elim_inductive_table_go rest (str_map_insert (show_name_path ind.name) ind acc),
    }

def elim_inductive_find (table : HashMap String Checked.Inductive) (name : NamePath) : Option Checked.Inductive :=
    str_map_lookup (show_name_path name) table

/// Restricts `decl_list` to the transitive closure of Defs reachable from a
/// top-level `main`, plus every Inductive (kept unconditionally --
/// constructor-wrapper compilation is cheap, uniform, and, after the
/// qualified-naming fix in compile_db_inductive_constructors, collision
/// -free regardless of how many are compiled, so there's no correctness
/// reason to filter them and every reason to keep this simple) and every
/// Struct (which compile to nothing at all -- their only codegen
/// footprint is the ARITY claim their implicit `mk` contributes, see
/// `extract_structs`'s own doc comment, so keeping them is cheaper still)
/// and every Class (which compile to nothing either, but whose synthetic
/// dictionary inductive a D5 projection's `Term.elim` names).
/// `compile_loaded_modules_to_ir` previously fed `compile_db_module`
/// every loaded module's ENTIRE declaration set -- prelude, init,
/// string, number, io, id, ... -- regardless of whether the program
/// being compiled actually calls into any of it, so a codegen bug in
/// ANY of those 264 defs (even ones with zero callers from the actual
/// program) blocked compiling ANYTHING.
///
/// `roots` must be spelled the way THIS list spells the entry points.
/// Codegen runs after `qualify_modules`, where every def carries its
/// module (`cli.main::main`), so the literal `"main"` names nothing there
/// and a wrapper defaulting to it would silently return the empty def
/// closure; those callers take the qualified symbol from `get_loaded_main`.
/// The PRE-qualification consumers -- `monad eval` and the test driver's
/// unqualified fallback -- legitimately root at the bare `"main"`, because
/// that is how defs are still spelled when they run (pinned by
/// `test_filter_reachable_decls_roots_at_a_bare_name` and
/// `slow_tests/src/codegen_eval_gate_tests.mo`).
///
/// `roots` is a LIST because a wasm program can also be entered through
/// `#[export "c"]` defs, which `main` never references (see
/// `export_roots`). Everything else is unchanged.
#[partial]
pub def filter_reachable_decls (roots : List String) (decl_list : List Checked.Decl) : List Checked.Decl :=
    let all_defs := extract_defs decl_list in
    let all_inds := extract_inductives decl_list in
    let all_structs := extract_structs decl_list in
    // O(total) once, instead of `reachable_defs_from` re-scanning
    // `all_defs` per worklist item (O(reachable x total) -- confirmed the
    // dominant cost of a full self-compile via `--verbose` stage timing,
    // ~453s of ~944s). See `str_map_*`'s own doc comment for why this
    // bypasses `Map`'s typeclass dispatch (`BTreeMap.insert_loop`/
    // `lookup_loop` directly with `String.lt`/`String.gt`) instead of
    // calling `Map.insert`/`Map.lookup` -- same latent-bug workaround
    // `lang/scope.mo`'s `modpath_map_*` already uses.
    let all_classes := extract_classes decl_list in
    let defs_map := build_def_name_map all_defs str_map_empty in
    let reachable := reachable_defs_from defs_map roots str_map_empty List.empty in
    List.append (map_inductive_decl all_inds) (List.append (map_struct_decl all_structs)
        (List.append (map_class_decl all_classes) (map_def_decl reachable)))

#[partial]
def build_def_name_map (defs : List Checked.Def) (acc : HashMap String Checked.Def) : HashMap String Checked.Def := match defs {
    List.empty => acc,
    List.cons d rest => build_def_name_map rest (str_map_insert (def_symbol_name d.name) d acc),
}

#[partial]
def map_def_decl (defs : List Checked.Def) : List Checked.Decl :=
    List.map def_as_decl defs

#[partial]
def map_inductive_decl (inds : List Checked.Inductive) : List Checked.Decl :=
    List.map inductive_as_decl inds

#[partial]
def map_struct_decl (structs : List Checked.Struct) : List Checked.Decl :=
    List.map struct_as_decl structs

/// Reachability works in the same name space the emitted symbols do --
/// `collect_referenced_names` collects a reference's `symbol_identifier`
/// verbatim, so the def side has to spell its name the same way or the
/// walk from `main` finds nothing.
#[partial]
def def_name_str (d : Checked.Def) : String := match d {
    Checked.Def.mk {name, typ := _typ, term := _term, constraints := _constraints, attrs := _attrs, vis := _vis, ..} => def_symbol_name name,
}

#[partial]
def def_body_term (d : Checked.Def) : Term := match d {
    Checked.Def.mk {name := _name, typ := _typ, term := term_, constraints := _constraints, attrs := _attrs, vis := _vis, ..} => term_,
}

/// The def's BODY, with the leading parameter lambda chain removed.
///
/// `def_body_term` returns the def's `term` verbatim, and a PARSED def's term
/// is not its body: `lam_parsed_params` (`lang/parser.mo`) wraps the written
/// body in one `Term.lam` per explicit parameter, and elaboration preserves
/// that chain (`close_named_vars` rebuilds lams). So
/// `def add (a : I64) (b : I64) : I64 := a + b` carries the term
/// `fn a => fn b => a + b`, and a walk that counts lambdas -- or reports a
/// free reference -- is reading the SIGNATURE, not the body.
///
/// The peel is bounded, not "strip every lam", and the bound is `Def.params`
/// -- the def's own explicit parameter list, which is the ground truth
/// `lam_parsed_params` was given (`def_decl_with_params` wraps exactly
/// `explicit_params_of params`). A bound is load-bearing rather than tidy: a
/// def whose body really IS a lambda (`def f : I64 -> I64 := fn x => x`) must
/// keep it, or the kernel closure rule loses the exact construct it exists to
/// find. A hand-built fixture carries no `params`, so it owes nothing and is
/// returned unchanged -- which keeps every pre-existing fixture's meaning
/// intact.
///
/// A `Term.lam` whose binder is a QUANTIFIER is not peeled either: an
/// implicit parameter is a `pi` binder, never a body lambda, so a leading
/// quantifier lam would be a body-level `fn` and peeling it would be exactly
/// the over-strip this function exists to avoid. `binder_is_explicit` is read
/// off the lam's own binder rather than compared by name, because
/// `Def.params`' names are the source spelling while the lam's are what the
/// parser bound, and a name comparison would be a second, weaker copy of the
/// same question.
#[partial]
def def_param_chain_body (d : Checked.Def) : Term := match d {
    Checked.Def.mk {params, term, ..} => def_param_chain_body_of params term,
}

/// `def_param_chain_body` from the two fields, for a caller that already
/// holds a destructured `Def` and must not use it twice (`Def` is affine).
#[partial]
def def_param_chain_body_of (params : List Checked.Param) (term : Term) : Term :=
    peel_param_lams (List.length params) term

#[partial]
def peel_param_lams (owed : I64) (t : Term) : Term :=
    if I64.lt owed 1
    then t
    else match term_peel t {
        Term.lam b _typ body =>
            if binder_is_explicit b
            then peel_param_lams (owed - 1) body
            else t,
        _ => t,
    }

/// The qualified symbol of every `#[export "c"]` def, in decl order.
/// These are extra reachability roots: `main` never references an export,
/// so without them the def is filtered out before codegen and the export
/// does not exist.
#[partial]
def export_root_of_decl (d : Checked.Decl) : Option String := match d {
    Checked.Decl.def_cd def_ =>
        if has_attr (Identifier.id "export") def_.attrs
        then Option.some (def_symbol_name def_.name)
        else Option.none,
    _ => Option.none,
}

#[partial]
def export_roots (decl_list : List Checked.Decl) : List String :=
    List.filter_map export_root_of_decl decl_list

/// The JS-visible name of every `#[export "c"]` def: the SOURCE name
/// (`oak_mount`), not the qualified symbol every def is emitted under.
/// `wasm-ld --export=` can only export a symbol under its own name, which
/// is why `add_export_shims` (emit.mo) emits a thunk per export.
#[partial]
def export_name_of_decl (d : Checked.Decl) : Option String := match d {
    Checked.Decl.def_cd def_ =>
        if has_attr (Identifier.id "export") def_.attrs
        then Option.some (unqualify_def_name (def_symbol_name def_.name))
        else Option.none,
    _ => Option.none,
}

#[partial]
pub def export_names (decl_list : List Checked.Decl) : List String :=
    List.filter_map export_name_of_decl decl_list

/// `(JS name, qualified symbol)` for every `#[export "c"]` def, in decl
/// order. `add_export_shims` needs both halves to emit the thunk.
#[partial]
def export_pair_of_decl (d : Checked.Decl) : Option (Pair String String) := match d {
    Checked.Decl.def_cd def_ =>
        if has_attr (Identifier.id "export") def_.attrs
        then
            let qualified := def_symbol_name def_.name in
            let plain := unqualify_def_name qualified in
            Option.some (Pair.pair plain qualified)
        else Option.none,
    _ => Option.none,
}

#[partial]
def export_pairs (decl_list : List Checked.Decl) : List (Pair String String) :=
    List.filter_map export_pair_of_decl decl_list

#[partial]
def checked_def_attrs (d : Checked.Def) : List Attribute := match d {
    Checked.Def.mk {name := _name, typ := _typ, term := _term, constraints := _constraints, attrs, vis := _vis, ..} => attrs,
}

/// Worklist-based reachability closure: BFS/DFS over Def names starting
/// from `worklist`, following every name `collect_referenced_names`
/// finds in each reached Def's body, until no new names are discovered.
/// A name that doesn't match any known Def (a native op, a constructor,
/// a bound-but-not-top-level local) is simply skipped, not an error --
/// this is a conservative over-approximation by design (collecting
/// every `Term.var`/`Con`/`MatchCase` name in a body, not just genuinely
/// free top-level references, so it may keep a few unreachable-in-
/// practice defs, but never drops one that's actually needed).
///
/// `defs_map`/`visited` are `str_map_*`-backed `HashMap String _`
/// lookups (O(log total) each) rather than the `List`-linear-scan this
/// used to do (`find_def_by_name` + `list_contains_str` over `visited`,
/// O(reachable x total) + O(reachable^2) respectively) -- confirmed via
/// `--verbose` stage timing as the single largest cost of a full
/// self-compile (~453s of ~944s, bigger than `elaborate_class`).
/// Shaped so the self-tail-call rewrite can actually fire: the whole
/// body reaches exactly ONE self-recursive call, in tail position.
///
/// The obvious spelling -- a recursive call in each arm of the `visited`
/// and `defs_map` lookups -- reads better and does not work. `tco.mo`
/// bails out (returns the blocks unchanged) if pruning a merge phi would
/// leave it with zero incoming pairs, which is its guard against a
/// function with no reachable base case. When BOTH arms of an inner
/// match are self-recursive, that inner merge trips the guard and the
/// whole function loses the rewrite, not just that merge. The result was
/// one native frame per worklist item: a `gdb` sample of a self-compile
/// at the default 8 MB stack showed 20,822 frames of this function and a
/// SIGSEGV in `filter_reachable`.
///
/// So each branch computes the NEXT state as a value and the call
/// happens once, after. Same three transitions as before: an
/// already-visited name advances the worklist and changes nothing else;
/// an unvisited name that names a Def pushes its referenced names and
/// keeps the Def; an unvisited name that matches no Def is marked
/// visited and skipped.
#[partial]
def reachable_defs_from (defs_map : HashMap String Checked.Def) (worklist : List String) (visited : HashMap String Bool) (acc : List Checked.Def) : List Checked.Def :=
    match worklist {
        List.empty => acc,
        List.cons name rest =>
            let seen := match str_map_lookup name visited {
                Option.some _ => true,
                Option.none => false,
            } in
            let found : Option Checked.Def :=
                if seen then Option.none else str_map_lookup name defs_map in
            let next_work := match found {
                Option.some d => List.append (collect_referenced_names d.term List.empty) rest,
                Option.none => rest,
            } in
            let next_acc := match found {
                Option.some d => List.cons d acc,
                Option.none => acc,
            } in
            let next_visited := if seen then visited else str_map_insert name true visited in
            reachable_defs_from defs_map next_work next_visited next_acc,
    }

#[partial]
pub def collect_all_decls_from_modules (modules : List ModuleInfo) (acc : List Decl) : List Decl := match modules {
    List.empty => acc,
    List.cons mod_ rest =>
        let mod_decls : List Decl := module_decls_of mod_ in
        collect_all_decls_from_modules rest (List.append mod_decls acc),
}
