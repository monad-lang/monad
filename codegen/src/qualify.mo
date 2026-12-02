/// Stage 0c: give every source def its module-qualified name, and
/// re-point every reference at the module that owns it.
///
/// The pass itself lives on the surface tree in `lang::qualify` (S5.1c):
/// `qualify_modules_s` takes the loaded modules' `DeclS` lists, runs the
/// same four ownership rules and diagnostics, and keeps the tree
/// unembedded. This module is the codegen-facing entry that unwraps the
/// `CodegenError` and maps the qualified `QualifyModule`s back into the
/// `ModuleInfo` set -- qualification must run PER MODULE, before codegen
/// flattens, because `ModuleInfo.path` is the only record of which module
/// a decl came from.
use lang::types {ModulePath, NamePath, qn_of, qualified_symbol_name}
use lang::module {ModuleInfo}
use lang::qualify {QualifyModule, qualify_modules_s}
use lib::errors {CodegenError}
use lib::symbols {bare_npath}

/// The name `n`, declared in module `M`, is emitted under: `M::n`.
///
/// `::` and not `.`: a def name may itself contain dots (`def
/// String.beq`), and a module path is dotted too, so a dot separator
/// would not say where one ends and the other begins -- `init.string`
/// + `String.beq` and `init.string.String` + `beq` would both read as
/// `init.string.String.beq`. `::` cannot occur in either half, so the
/// encoding is injective by construction and the original source name
/// is recoverable with `unqualify_def_name` below (which the native
/// tables need, since they are keyed on what the source wrote).
///
/// The result stays a SINGLE-segment `NamePath`, exactly the shape a
/// def name already had (a def's own name is a `NamePath` since the
/// qualified-names split) -- `show_name_path`/`name_path_to_str` are the
/// identity on it, so nothing downstream sees a new shape.
#[partial]
def qualified_def_name (modpath : ModulePath) (n : NamePath) : NamePath :=
    bare_npath (qualified_def_name_str modpath n)

/// The `String` half of `qualified_def_name`. The module half is a
/// genuine `ModulePath` (a module identity) and stays rendered by
/// `show_module_path`; only the name half is a `NamePath`.
#[partial]
def qualified_def_name_str (modpath : ModulePath) (n : NamePath) : String :=
    qualified_symbol_name (qn_of modpath n)

/// One module as the surface pass's entry sees it: its own `DeclS` list.
def qualify_module_of_info (mi : ModuleInfo) : QualifyModule :=
    let out : QualifyModule := { path := mi.path, file_path := mi.file_path, decls := mi.decl_list } in
    out

def module_info_of_qualify (q : QualifyModule) : ModuleInfo :=
    ModuleInfo.mk q.path q.file_path q.decls

/// Stage 0c, on the surface tree the loader stores.
#[partial]
pub def qualify_modules (verbose : Bool) (all_modules : List ModuleInfo)
    : IO (Result CodegenError (List ModuleInfo)) := do {
    let _ignored : Bool := verbose;
    let inputs : List QualifyModule := List.map qualify_module_of_info all_modules;
    match qualify_modules_s inputs {
        Result.err msg => return (Result.err (CodegenError.qualify msg)),
        Result.ok qs => return (Result.ok (List.map module_info_of_qualify qs)),
    }
}
