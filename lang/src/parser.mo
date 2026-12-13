/// Self-hosted Monad grammar parser.
/// Split into modules for maintainability.
use lang::types {
    Similar,
    AttrArg, Attribute, Decl, DebugName, Def, DoStmt, FieldPattern, FieldPatternEntry, Identifier,
    InductConstructor, Inductive, LocatedSpan, Location, ModulePath, Multiplicity, NamePath,
    NameRef, OpenFilter, Param, ParseClass, ParseClassDef, ParseDecl, ParseDef,
    ParseInductConstructor, ParseInstance, ParseMatchCase, ParseParam, ParseSpan,
    ParseStruct, ParseStructField, ParseStructLitField, ParseTerm, ParseTermKind, ParsedParam,
    QualifiedName, SortLevel, SourceRange, Term, TypeConstraint, UseFilter, UseItem, Visibility,
    affine, app, char, char_to_string, concrete, destructured, f32, f64, flt, group,
    has_attr, i64, id_eq, ident, if_, linear, list_reverse, many, match_, named, num, package_private, parse_param_many,
    pd_at, pd_class_d, pd_decl_gen_d, pd_def_d, pd_def_macro_d, pd_inductive_d,
    pd_attrs_d, pd_infix_d, pd_instance_d, pd_macro_call_d, pd_mote_d, pd_open_d,
    dict_hint, do_,
    pd_scoped_open_d, pd_struct_d, pd_use_d, pd_with_d, pi, plain, priv_, pt_, pt_app, pt_at, pt_dict_hint, pt_do,
    pt_from, pt_hole, pt_lam, pt_lit, pt_pi, pt_quote_, pt_sort, pt_var,
    module_path_to_string_colon, pt_var_macro, pub_, sentinel, show_identifier, show_name_path, str, struct_lit,
    struct_update, term_loc, u32, u64, var, zero,
    forall,
}
use std::list {List.any, List.intercalate}
// For `HashMap` (the located parser's position table) and the monomorphic
// helpers over it -- never `Map.insert`/`Map.lookup`, whose generic
// dispatch can resolve to the wrong instance.
use std::map {HashMap}
use llvm::strmap {str_map_empty, str_map_insert, str_map_lookup}
use lang::parser::lower_parse {
    ParseLowerCtx, cfg_filter_parse_decls, collect_decl_rems, collect_decl_spans, lower_ctx_bare,
    lower_ctx_bind_all, lower_ctx_locating, lower_parse_decl, lower_parse_decls,
    lower_parse_decls_s, lower_parse_term, name_ref_to_string,
}
/// The surface half of the lowering boundary (`lower_parse_decls_s`), and
/// the embedding the legacy entry points still apply to it.
use lang::surface {DeclS, surface_decls_to_legacy}
use parsec::core {ParseError.error_offset, ParseResult, custom, is_empty, parse_error_remaining, Text}
use parsec::input {Input}
use lang::parser::op_table {
    op_char_member, op_chars, op_entry_prec, op_entry_rassoc, op_lookup_entry,
    op_lookup_prec, op_lookup_rassoc, op_table,
}
use parsec::char_preds {
    is_ident_char_byte, is_prefix, is_space, is_space_byte,
}
use parsec::combinators {
    alt, alt_fold, bind_parse, delimited_by, many1, map_parse, opt, preceded_by,
    separated_by, tag, tag_keyword, take_while, take_while_byte, terminated_by,
}
use parsec::number {number}
use lib::parser::numeric_literal {numeric_literal}
use lib::parser::whitespace {skip_spaces, skip_spaces_match, ws0, ws1}
use lib::parser::position {consume_span, location_of_remaining, new_span, resolve_offsets_in_file, span_fragment, span_location}
use lib::parser::identifier {identifier}
use lib::parser::string {char_literal, raw_string_parse, string_parse}
use lib::parser::diagnostic {render_parse_error}
use lib::cfg {CfgEnv, CfgEnv.empty}
open parsec.core {
    ParseResult, custom, fail, is_empty, mk, success, tag,
}
open lang.parser.op_table {op_char_member, op_chars, op_lookup_prec, op_table}
open ParseResult {fail, success}

#[partial]
def at_least_two (ids : List String) : Bool :=
    Bool.not (List.is_empty (List.tail ids))

/// `separated_by` is genuinely zero-or-more (many other callers rely on
/// that -- an empty comma-separated list is a legitimate result for
/// them), so it can't be tightened itself. A *name*, however, can never
/// be empty: every call site here (`module_path_parser`, `dotted_def_
/// name`, `path_variable`, `match_case_name`'s constructor-name parse)
/// treats a `dotted_identifier` success as "a real name was found" and
/// would otherwise build a bogus empty-string name instead of failing.
/// Concretely confirmed as a live, SILENT miscompilation source (not
/// just a theoretical gap): `match_case_name`'s own `dotted_identifier`
/// call, at a source position that isn't actually a valid case pattern
/// (e.g. one an unrelated parsing bug elsewhere already corrupted --
/// see `codegen/emit.mo`'s `build_get_env_instrs`'s own doc
/// comment / `plans/implementations/2026-08-30-match-case-comma-parser-
/// bug.md`), used to silently return `success` with an EMPTY id list
/// rather than failing -- which `match_case_name` then turned into a
/// match case with constructor name `""`, matching nothing, instead of
/// a parse error at the actual point of confusion. Requiring at least
/// one identifier here turns that into a loud, immediate parse error.
def dotted_identifier (input : Text) : ParseResult Text (List String) :=
    dotted_identifier_require_nonempty (separated_by (tag ".") identifier input) input

#[partial]
def dotted_identifier_require_nonempty (r : ParseResult Text (List String)) (orig : Text)
    : ParseResult Text (List String) :=
    match r {
        success rem ids =>
            if List.is_empty ids
            then fail (ParseError.custom "expected an identifier" orig)
            else success rem ids,
        fail e => fail e,
    }

/// Join a list of identifiers into a dotted string (e.g., ["Unit", "unit"] -> "Unit.unit")
///
/// Stays a named def rather than being inlined: `dotted_def_name` passes it
/// to `map_parse` as a first-class function value.
#[partial]
def join_dotted_identifiers (ids : List String) : String :=
    List.intercalate "." ids

// `name_ref_to_string` is NOT defined here. It lives in
// `lang/parser/lower_parse.mo` with the rest of name resolution and is
// imported above -- this file used to carry a byte-identical second copy
// alongside that import, which is two definitions of the LLVM symbol
// `@name_ref_to_string` (codegen mangles a def to its bare name), the
// shape `validate_no_colliding_def_symbols` (`codegen/validate.mo`)
// now rejects.

/// Convert a ModulePath to its `use`-line spelling: `::`-joined.
///
/// Def/decl NAMES (`Def.name` and friends) are `NamePath`s since the
/// qualified-names split and render `.`-joined via `show_name_path`
/// (lang/types.mo) -- do not feed those here.
///
/// `show_identifier`/`show_operator` are deliberately NOT redefined here:
/// this file already imports both from `lang.types` (see the `use` list
/// above), so local copies were a name collision -- the same shape
/// AGENTS.md item 18 describes, harmless in this one instance only
/// because the two definitions happened to agree byte-for-byte.
#[partial]
def name_path_variable (input : Text) : ParseResult Text NameRef :=
    match dotted_identifier input {
        success rem ids =>
            if at_least_two ids
            then success rem (NameRef.nnp (NamePath.mk (List.map Identifier.id ids)))
            else fail (ParseError.custom "not a dotted path" rem),
        fail e => fail e
    }

/// A module-qualified term reference, `std::list::List.cons`:
/// `ident ("::" ident)+ ("." ident)*`, split at the LAST `::` --
/// everything up to it is the module half, the rest the name half.
/// `::` after a dotted tail (`a::b.c::d`) leaves unparseable input
/// behind, which surfaces as an ordinary parse error -- matching the
/// Rust host's `qualified_name_expression` (rust/core/src/parser.rs).
#[partial]
def qualified_variable (input : Text) : ParseResult Text NameRef :=
    match separated_by (tag "::") identifier input {
        success rem ids =>
            if at_least_two ids
            then qualified_dotted_tail rem ids List.empty
            else fail (ParseError.custom "not a qualified name" rem),
        fail e => fail e
    }

/// The `("." ident)*` tail after the `::`-chain: prepended onto `acc`,
/// reversed once at the end (lists are singly linked).
#[partial]
def qualified_dotted_tail (rem : Text) (ids : List String) (acc : List String) : ParseResult Text NameRef :=
    match tag "." rem {
        success dot_rem _ => match identifier dot_rem {
            success rem2 id => qualified_dotted_tail rem2 ids (List.cons id acc),
            fail e => fail e
        },
        fail _ => qualified_finish rem ids (list_reverse acc)
    }

/// Split the `::`-chain at its last segment: the head is the module
/// half, the last segment leads the name half (joined by the dotted
/// tail collected by `qualified_dotted_tail`).
#[partial]
def qualified_finish (rem : Text) (ids : List String) (tail : List String) : ParseResult Text NameRef :=
    match list_reverse ids {
        List.cons last_id rev_init =>
            let module_part : ModulePath := ModulePath.mk (List.map Identifier.id (list_reverse rev_init)) in
            let name_ids : List String := List.cons last_id tail in
            let name_part : NamePath := NamePath.mk (List.map Identifier.id name_ids) in
            // This is the ONLY use of the `QualifiedName` import. The
            // host's unused-import analysis does not count a
            // module-qualified CONSTRUCTOR path as a reference, so it
            // reports `unused import 'QualifiedName'` against line 3 and
            // advises removing it -- do not: the file stops typechecking.
            success rem (NameRef.nqn (QualifiedName.mk module_part name_part)),
        List.empty => fail (ParseError.custom "not a qualified name" rem)
    }

#[partial]
def do_stmts_tail (input : Text) : Text :=
    do_stmts_tail_sp (take_while_byte is_space_byte input) input

#[partial]
def do_stmts_tail_sp (r : ParseResult Text String) (orig : Text) : Text :=
    match r {
        success rem _ => do_stmts_tail_semi (tag ";" rem) rem orig,
        fail _ => orig
    }

#[partial]
def do_stmts_tail_semi (r : ParseResult Text String) (after_sp : Text) (orig : Text) : Text :=
    match r {
        success rem _ => skip_docstrings (skip_spaces rem),
        fail _ => after_sp
    }

// `tag_keyword`, not `tag`: a bare `is_prefix` check on "return" wrongly
// matches an ordinary identifier like `return_foo` too (`return` + `_foo`
// left as if it were a separate expression) -- see `tag_keyword`'s own
// doc comment for the confirmed real bug this caused.
#[partial]
def do_stmt_return (input : Text) : ParseResult Text DoStmt :=
    do_stmt_ret_kw (tag_keyword "return" input) input

#[partial]
def do_stmt_ret_kw (r : ParseResult Text String) (orig : Text) : ParseResult Text DoStmt :=
    match r {
        success rem _ => do_stmt_ret_expr (expression (skip_docstrings (skip_spaces rem))),
        fail _ => do_stmt_try_let (tag "let" (skip_spaces orig)) orig
    }

#[partial]
def do_stmt_ret_expr (r : ParseResult Text ParseTerm) : ParseResult Text DoStmt :=
    match r {
        success rem value => success rem (DoStmt.ret_s value),
        fail e => fail e
    }

#[partial]
def do_stmt_try_let (r : ParseResult Text String) (orig : Text) : ParseResult Text DoStmt :=
    match r {
        success rem _ => do_stmt_let_name (identifier (skip_spaces rem)),
        fail _ => do_stmt_expr (expression (skip_docstrings (skip_spaces orig)))
    }

#[partial]
def do_stmt_let_name (r : ParseResult Text String) : ParseResult Text DoStmt :=
    match r {
        success rem name => do_stmt_let_kind rem (Identifier.id name),
        fail e => fail e
    }

#[partial]
def do_stmt_let_kind (input : Text) (name : Identifier) : ParseResult Text DoStmt :=
    do_stmt_let_kind_try (tag ":=" (skip_spaces input)) name input

#[partial]
def do_stmt_let_kind_try (r : ParseResult Text String) (name : Identifier) (orig : Text) : ParseResult Text DoStmt :=
    match r {
        success rem _ => do_stmt_let_value (expression (skip_docstrings (skip_spaces rem))) name pt_hole,
        fail _ => do_stmt_bind_arrow (tag "<-" (skip_spaces orig)) name orig
    }

#[partial]
def do_stmt_let_value (r : ParseResult Text ParseTerm) (name : Identifier) (typ : ParseTerm)
    : ParseResult Text DoStmt :=
    match r {
        success rem value => success rem (DoStmt.let_s name typ value),
        fail e => fail e
    }

#[partial]
def do_stmt_bind_arrow (r : ParseResult Text String) (name : Identifier) (orig : Text) : ParseResult Text DoStmt :=
    match r {
        success rem _ => do_stmt_bind_value (expression (skip_docstrings (skip_spaces rem))) name pt_hole,
        fail _ => do_stmt_let_try_type (tag ":" (skip_spaces orig)) name orig
    }

// A do-block `let`/bind statement may carry an optional type annotation
// between the name and `:=`/`<-` (e.g. `let res : Result String X <-
// load_file_modules file_path;`) -- parsed here and threaded through into
// `DoStmt.let_s`/`bind_s` (lang/types.mo), which now carry the statement's
// own type (`Term.hole` when unannotated -- the two call sites above --
// or the real parsed type here). `desugar_do_inner` uses it directly.
#[partial]
def do_stmt_let_try_type (r : ParseResult Text String) (name : Identifier) (orig : Text) : ParseResult Text DoStmt :=
    match r {
        success rem _ => do_stmt_let_typed (type_expression rem) name orig,
        fail _ => fail (ParseError.custom "expected := or <- after let in do block" orig)
    }

#[partial]
def do_stmt_let_typed (r : ParseResult Text ParseTerm) (name : Identifier) (orig : Text) : ParseResult Text DoStmt :=
    match r {
        success rem typ => do_stmt_let_typed_kind (tag ":=" (skip_spaces rem)) name typ rem,
        fail e => fail e
    }

#[partial]
def do_stmt_let_typed_kind (r : ParseResult Text String) (name : Identifier) (typ : ParseTerm) (orig : Text) : ParseResult Text DoStmt :=
    match r {
        success rem _ => do_stmt_let_value (expression (skip_docstrings (skip_spaces rem))) name typ,
        fail _ => do_stmt_let_typed_bind (tag "<-" (skip_spaces orig)) name typ orig
    }

#[partial]
def do_stmt_let_typed_bind (r : ParseResult Text String) (name : Identifier) (typ : ParseTerm) (orig : Text) : ParseResult Text DoStmt :=
    match r {
        success rem _ => do_stmt_bind_value (expression (skip_docstrings (skip_spaces rem))) name typ,
        fail _ => fail (ParseError.custom "expected := or <- after let in do block" orig)
    }

#[partial]
def do_stmt_bind_value (r : ParseResult Text ParseTerm) (name : Identifier) (typ : ParseTerm)
    : ParseResult Text DoStmt :=
    match r {
        success rem value => success rem (DoStmt.bind_s name typ value),
        fail e => fail e
    }

#[partial]
def do_stmt_expr (r : ParseResult Text ParseTerm) : ParseResult Text DoStmt :=
    match r {
        success rem value => success rem (DoStmt.expr_s value),
        fail e => fail e
    }

#[partial]
def do_stmts (input : Text) : ParseResult Text (List DoStmt) :=
    do_stmts_check_end (tag "}" (skip_docstrings (skip_spaces input))) input

#[partial]
def do_stmts_check_end (r : ParseResult Text String) (orig : Text) : ParseResult Text (List DoStmt) :=
    match r {
        success rem _ =>
            let empty : List DoStmt := List.empty in
            success rem empty,
        fail _ => do_stmts_first (do_stmt_return (skip_docstrings (skip_spaces orig))) (skip_docstrings (skip_spaces orig))
    }

#[partial]
def do_stmts_first (r : ParseResult Text DoStmt) (orig : Text) : ParseResult Text (List DoStmt) :=
    match r {
        success rem stmt => do_stmts_next2 (do_stmts (do_stmts_tail rem)) stmt,
        fail e => fail e
    }

#[partial]
def do_stmts_next2 (r : ParseResult Text (List DoStmt)) (first : DoStmt) : ParseResult Text (List DoStmt) :=
    match r {
        success rem rest => success rem (List.cons first rest),
        fail e => fail e
    }

#[partial]
def do_parser (input : Text) : ParseResult Text ParseTerm :=
    do_parser_kw (tag "do" input)

#[partial]
def do_parser_kw (r : ParseResult Text String) : ParseResult Text ParseTerm :=
    match r {
        success rem _ => do_parser_open (tag "{" (skip_spaces rem)),
        fail e => fail e
    }

#[partial]
def do_parser_open (r : ParseResult Text String) : ParseResult Text ParseTerm :=
    match r {
        success rem _ => do_parser_stmts (do_stmts rem),
        fail e => fail e
    }

#[partial]
def do_parser_stmts (r : ParseResult Text (List DoStmt)) : ParseResult Text ParseTerm :=
    match r {
        success rem stmts => do_parser_desugar rem stmts,
        fail e => fail e
    }

#[partial]
def do_parser_desugar (rem : Text) (stmts : List DoStmt) : ParseResult Text ParseTerm :=
    success rem (pt_do stmts)

// ─── `return term` -- shorthand for `do { return term }` ───────────────
//
// Legal directly at any term position, not just as a do-statement inside
// an already-open `do { }` block. Desugars via the exact same
// `desugar_do`/`DoStmt.ret_s` path a one-statement `do { return term }`
// block already goes through (`do_parser_desugar` above) -- this is a
// new *entry point* into that existing desugaring, not a parallel
// semantic path.
//
// MUST be tried from `expr_climb`'s own entry point below, NOT wired
// into `atom_parsers`/`atom_term`. `atom_term` is also what
// `expr_climb_rest_ws` calls to try to parse "one more bare application
// argument" after an already-parsed `lhs` -- e.g. inside a `do` block,
// a `let x <- get_value` statement's own value is parsed via plain
// `expression`, which threads through this same bare-argument loop. If
// this grammar were registered in `atom_parsers`, `get_value` on one
// line followed by an unrelated `return x` do-statement on the next
// would greedily swallow `return x` as an extra application argument.
// See rust/core/src/parser.rs's `return_shorthand_parser` (registered in
// `non_app_term`, not `term_inner`, for the identical reason) and its
// own doc comment for the concrete regression this caused there
// (`test_def_do_block_bind`).
//
// The inner value is parsed via a full `expression` climb (not just
// `atom_term`), matching the Rust reference's own `term` (not
// `term_inner`) for the value -- so `return 1 + 2` parses as
// `return (1 + 2)`, with the whole `return expr` then returned directly
// (no further outer climbing) since the inner `expression` call already
// consumed everything climbable.
// `tag_keyword`, not `tag` -- see `do_stmt_return`'s own doc comment
// above and `tag_keyword`'s: this is the specific site that mis-parsed
// `return_foo 41` (an ordinary call to a def literally named
// `return_foo`) as the keyword `return` applied to `_foo 41`.
#[partial]
def return_shorthand_parser (input : Text) : ParseResult Text ParseTerm :=
    return_shorthand_kw (tag_keyword "return" input)

#[partial]
def return_shorthand_kw (r : ParseResult Text String) : ParseResult Text ParseTerm :=
    match r {
        success rem _ => return_shorthand_value (expression (skip_docstrings (skip_spaces rem))),
        fail e => fail e
    }

#[partial]
def return_shorthand_value (r : ParseResult Text ParseTerm) : ParseResult Text ParseTerm :=
    match r {
        success rem value => success rem (pt_do (List.cons (DoStmt.ret_s value) List.empty)),
        fail e => fail e
    }

#[partial]
def is_not_newline (c : String) : Bool :=
    if String.beq c "\n" then false
    else true

#[partial]
def is_not_close_curly (c : String) : Bool :=
    if String.beq c "}" then false
    else true

#[partial]
def is_op_char (c : String) : Bool :=
    op_char_member c op_chars

#[partial]
def op_check (s : String) (rem : Text) : ParseResult Text String :=
    if is_empty s
    then fail (ParseError.custom "expected operator" rem)
    else if I64.beq 0 (op_precedence s)
        then fail (ParseError.custom "unknown operator" rem)
        else success rem s

#[partial]
def operator_parse (input : Text) : ParseResult Text String :=
    bind_parse (take_while is_op_char) op_check input

#[partial]
def op_precedence (op : String) : I64 :=
    op_lookup_prec op op_table

#[partial]
def ids_to_module_path (ids : List String) : ModulePath :=
    ModulePath.mk (List.map Identifier.id ids)

#[partial]
def module_path_parser (input : Text) : ParseResult Text ModulePath :=
    map_parse ids_to_module_path dotted_identifier input

#[partial]
def ids_to_name_path (ids : List String) : NamePath :=
    NamePath.mk (List.map Identifier.id ids)

/// A `.`-joined decl NAME (`open Bool`, `infix (+) := List.add`):
/// distinct from `module_path_parser` since the qualified-names split
/// -- same surface spelling, different role (`NamePath`, not a file
/// path).
#[partial]
def name_path_parser (input : Text) : ParseResult Text NamePath :=
    map_parse ids_to_name_path dotted_identifier input

/// The separator in a `use` path: `::`, and only `::`. The `.` spelling
/// was a transition crutch while the corpus migrated file by file; that
/// migration is complete, so a dotted `use` is now a parse error.
///
/// `use` is the ONLY form that takes `::`. `open` operates on names, not
/// files, and dotted names in expressions (`List.cons`, `x.field`,
/// `String.length`) stay dotted forever -- the separator is what tells a
/// module path apart from a name path at parse time, with no scope
/// knowledge needed. See plans/implementations/qualified-names.md.
def use_path_sep (input : Text) : ParseResult Text String :=
    tag "::" input

def use_path_identifier (input : Text) : ParseResult Text (List String) :=
    dotted_identifier_require_nonempty (separated_by use_path_sep identifier input) input

#[partial]
def use_path_parser (input : Text) : ParseResult Text ModulePath :=
    map_parse ids_to_module_path use_path_identifier input

// use module.path

#[partial]
def is_not_bracket (c : String) : Bool :=
    if String.beq "]" c then false
    else true

#[partial]
def is_not_attr_end (c : String) : Bool :=
    if String.beq "]" c then false
    else true

/// Skip one leading `#[...]` attribute clause (e.g. `#[terminating]`),
/// if present — a no-op (returns `input` unchanged) otherwise. Reused
/// by `instance_methods` for per-method attributes (real usage:
/// `std/map.mo`'s `#[terminating] def insert ...` inside `instance [BOrd
/// K] Map BTreeMap { ... }`) — top-level `def`s already handle this via
/// `def_try_attrs`/`def_attr_skip`, but instance methods went through
/// `instance_methods`'s own separate, attribute-unaware `tag "def"`
/// check, so any attributed method broke the ENTIRE enclosing
/// `instance` block (a failed method fails the whole `instance_methods`
/// loop, which fails the whole `instance` decl, which — via
/// `decls_try`'s truncate-on-fail — silently dropped everything after
/// it in the file).
#[partial]
def skip_one_attr (input : Text) : Text :=
    skip_one_attr_try (tag "#[" input) input

#[partial]
def skip_one_attr_try (r : ParseResult Text String) (orig : Text) : Text :=
    match r {
        success rem _ => skip_one_attr_content (take_while is_not_attr_end rem) orig,
        fail _ => orig
    }

#[partial]
def skip_one_attr_content (r : ParseResult Text String) (orig : Text) : Text :=
    match r {
        success rem _ =>
            match tag "]" rem {
                success rem2 _ => skip_spaces rem2,
                fail _ => orig
            },
        fail _ => orig
    }

// ─── Real attribute (`#[name arg1 arg2 ...]`) parsing ──────────────────
//
// Mirrors the Rust reference's `attribute_parser`/`attr_arg_parser`/
// `opt_attributes` (rust/core/src/parser.rs) — builds real `Attribute`/
// `AttrArg` data instead of `skip_one_attr`/`def_try_attrs`'s own
// skip-and-discard. IS wired into `def_parser`/`type_parser`/`Def`/
// `Inductive` construction (`opt_attributes` is called from
// `def_parser`, `type_parser`, and `def_explicit_attrs` below) — this
// comment used to say "NOT YET WIRED", staged as its own standalone
// piece; that staging is done, the comment just never got updated.

/// One `#[...]` attribute argument. Only bare `ident`/`str`/`num` args
/// are exercised by any real corpus attribute (confirmed: no `.mo` file
/// anywhere uses `name := value` or bracketed `[...]` group syntax) —
/// the `named`/`group` alternatives below are included for structural
/// completeness against the reference grammar but are correspondingly
/// lower-confidence/less-tested.
#[partial]
def attr_arg_parser (input : Text) : ParseResult Text (List AttrArg) :=
    attr_arg_try_group (tag "[" input) input

/// Rust's `wrap_args`: a single element collapses; anything else (including
/// no element at all) becomes one group.
def attr_wrap_args (args : List AttrArg) : AttrArg :=
    match args {
        List.cons only rest =>
            match rest {
                List.empty => only,
                _ => AttrArg.group args,
            },
        List.empty => AttrArg.group args,
    }

#[partial]
def attr_arg_try_group (r : ParseResult Text String) (orig : Text) : ParseResult Text (List AttrArg) :=
    match r {
        success rem _ => attr_arg_group_items (skip_spaces rem) List.empty,
        fail _ => attr_arg_try_named_block (tag "{" orig) orig
    }

#[partial]
def attr_arg_group_items (input : Text) (acc : List AttrArg) : ParseResult Text (List AttrArg) :=
    match attr_arg_parser input {
        success rem items => attr_arg_group_sep (skip_spaces rem) (List.append acc items),
        fail _ => attr_arg_group_close input acc
    }

#[partial]
def attr_arg_group_sep (input : Text) (acc : List AttrArg) : ParseResult Text (List AttrArg) :=
    // The comma is optional, as in Rust's `opt(char(','))`:
    // `[not {feature := "x"}]` is two whitespace-separated items.
    match tag "," input {
        success rem _ => attr_arg_group_items (skip_spaces rem) acc,
        fail _ => attr_arg_group_items input acc
    }

#[partial]
def attr_arg_group_close (input : Text) (items : List AttrArg) : ParseResult Text (List AttrArg) :=
    match tag "]" (skip_spaces input) {
        success rem _ => success rem [AttrArg.group items],
        fail e => fail (ParseError.custom "expected ] to close attribute arg group" input)
    }

#[partial]
def attr_arg_try_named_block (r : ParseResult Text String) (orig : Text) : ParseResult Text (List AttrArg) :=
    match r {
        success rem _ => attr_arg_named_items (skip_spaces rem) List.empty,
        fail _ => attr_arg_try_bare orig
    }

#[partial]
def attr_arg_named_items (input : Text) (acc : List AttrArg) : ParseResult Text (List AttrArg) :=
    match attr_arg_named_one input {
        success rem item => attr_arg_named_sep (skip_spaces rem) (List.append acc [item]),
        fail _ => attr_arg_named_close input acc
    }

#[partial]
def attr_arg_named_one (input : Text) : ParseResult Text AttrArg :=
    match identifier input {
        success rem name => attr_arg_named_val (tag ":=" (skip_spaces rem)) (Identifier.id name),
        fail e => fail e
    }

#[partial]
def attr_arg_named_val (r : ParseResult Text String) (name : Identifier) : ParseResult Text AttrArg :=
    match r {
        success rem _ => attr_arg_named_value (attr_arg_parser (skip_spaces rem)) name,
        fail e => fail e
    }

/// A named value's own args collapse exactly like Rust's `wrap_args`.
#[partial]
def attr_arg_named_value (r : ParseResult Text (List AttrArg)) (name : Identifier) : ParseResult Text AttrArg :=
    match r {
        success rem args => success rem (AttrArg.named name (attr_wrap_args args)),
        fail e => fail e
    }

#[partial]
def attr_arg_named_sep (input : Text) (acc : List AttrArg) : ParseResult Text (List AttrArg) :=
    match tag "," input {
        success rem _ => attr_arg_named_items (skip_spaces rem) acc,
        fail _ => attr_arg_named_items input acc
    }

/// A `{name := value, ...}` block FLATTENS its entries onto the enclosing
/// attribute's arg list, matching the Rust reference's `attr_arg_parser`
/// (which returns a `Vec` per call). It is not an `AttrArg.group`: a
/// `[...]` group is, and the difference is observable through
/// `FieldInfo.attrs`.
#[partial]
def attr_arg_named_close (input : Text) (items : List AttrArg) : ParseResult Text (List AttrArg) :=
    match tag "}" (skip_spaces input) {
        success rem _ => success rem items,
        fail e => fail (ParseError.custom "expected } to close attribute named block" input)
    }

#[partial]
def attr_arg_try_bare (input : Text) : ParseResult Text (List AttrArg) :=
    attr_arg_try_str (string_parse input) input

#[partial]
def attr_arg_try_str (r : ParseResult Text ParseTerm) (orig : Text) : ParseResult Text (List AttrArg) :=
    match r {
        success rem t =>
            match term_lit_to_attr_str t {
                Option.some a => success rem [a],
                Option.none => attr_arg_try_num (numeric_literal orig) orig,
            },
        fail _ => attr_arg_try_num (numeric_literal orig) orig
    }

/// `string_parse` only ever succeeds with a `Term.lit (Literal.str _)`
/// shape — but "only ever" is an invariant, not a type, and an attribute's
/// string argument is built from this. So the
/// non-string shapes are real `Option.none` arms and the caller falls
/// through the parse chain, which fails loudly, rather than converting
/// something that is not a string.
def term_lit_to_attr_str (t : ParseTerm) : Option AttrArg :=
    match t.kind {
        ParseTermKind.lit l =>
            match l {
                ParseLiteral.str s => Option.some (AttrArg.str s),
                _ => Option.none,
            },
        _ => Option.none,
    }

#[partial]
def attr_arg_try_num (r : ParseResult Text ParseTerm) (orig : Text) : ParseResult Text (List AttrArg) :=
    match r {
        success rem t =>
            match term_lit_to_attr_num t {
                Option.some a => success rem [a],
                Option.none => attr_arg_try_ident (identifier orig),
            },
        fail _ => attr_arg_try_ident (identifier orig)
    }

/// `numeric_literal` only ever succeeds with a `Term.lit (Literal.num _
/// _)` shape here — see `term_lit_to_attr_str`'s own doc comment.
def term_lit_to_attr_num (t : ParseTerm) : Option AttrArg :=
    match t.kind {
        ParseTermKind.lit l =>
            match l {
                ParseLiteral.num n _ => Option.some (AttrArg.num n),
                _ => Option.none,
            },
        _ => Option.none,
    }

#[partial]
def attr_arg_try_ident (r : ParseResult Text String) : ParseResult Text (List AttrArg) :=
    match r {
        success rem name => success rem [AttrArg.ident (Identifier.id name)],
        fail e => fail e
    }

/// One `#[name arg1 arg2 ...]` attribute. Mirrors `attribute_parser`
/// (rust/core/src/parser.rs): `"#["`, the attribute's own name, then zero or
/// more whitespace-separated args, `"]"`.
#[partial]
def attribute_parser (input : Text) : ParseResult Text Attribute :=
    attribute_open (tag "#[" input)

#[partial]
def attribute_open (r : ParseResult Text String) : ParseResult Text Attribute :=
    match r {
        success rem _ => attribute_name (identifier (skip_spaces rem)),
        fail e => fail e
    }

#[partial]
def attribute_name (r : ParseResult Text String) : ParseResult Text Attribute :=
    match r {
        success rem name => attribute_args (skip_spaces rem) (Identifier.id name) List.empty,
        fail e => fail e
    }

#[partial]
def attribute_args (input : Text) (name : Identifier) (acc : List AttrArg) : ParseResult Text Attribute :=
    match attr_arg_parser input {
        success rem args => attribute_args (skip_spaces rem) name (List.append acc args),
        fail _ => attribute_close input name acc
    }

#[partial]
def attribute_close (input : Text) (name : Identifier) (args : List AttrArg) : ParseResult Text Attribute :=
    match tag "]" (skip_spaces input) {
        success rem _ => success rem (Attribute.mk name args),
        fail e => fail (ParseError.custom "expected ] to close attribute" input)
    }

/// `#![mote { name := "x", deps := [init, std] }]` -- the file-level
/// INNER attribute, i.e. `attribute_parser` with a `!` after the `#`.
///
/// It reuses the whole name/args/close chain verbatim, so the `{ ... }`
/// body parses as direct `AttrArg.named` entries, flattened onto the
/// attribute's arg list exactly as the Rust reference does (see
/// `attr_arg_named_close`'s comment). `Mote.mote_attr_named`
/// (lang/mote.mo) still flattens a group unconditionally so it accepts
/// both shapes.
///
/// Deliberately a `decl_parsers` alternative rather than something
/// `decls_skip` special-cases: keeping it a declaration is what makes a
/// misplaced `#![mote]` reachable as an ordinary `Decl.mote_d` for
/// `validate_mote_attr_position` (lang/module.mo) to diagnose, instead of
/// stopping the parse. See `decls_try`'s own KNOWN GAP comment for why a
/// parser-level rejection here would silently truncate the file.
#[partial]
def mote_attr_parser (input : Text) : ParseResult Text ParseDecl :=
    mote_attr_decl (attribute_open (tag "#![" input))

#[partial]
def mote_attr_decl (r : ParseResult Text Attribute) : ParseResult Text ParseDecl :=
    match r {
        success rem attr => success rem (pd_mote_d attr),
        fail e => fail e
    }

/// Zero or more stacked attributes ahead of a declaration (`#[a]\n#[b]\n
/// def ...`). Mirrors `opt_attributes` (rust/core/src/parser.rs).
#[partial]
def opt_attributes (input : Text) : ParseResult Text (List Attribute) :=
    opt_attributes_go (skip_spaces input) List.empty

#[partial]
def opt_attributes_go (input : Text) (acc : List Attribute) : ParseResult Text (List Attribute) :=
    match attribute_parser input {
        success rem attr => opt_attributes_go (skip_spaces rem) (List.cons attr acc),
        fail _ => success input (list_reverse acc)
    }

#[partial]
def lam_params (params : List ParseParam) (body : ParseTerm) : ParseTerm :=
    let rev : List ParseParam := list_reverse params in
    lam_params_loop rev body

#[partial]
def lam_params_loop (params : List ParseParam) (body : ParseTerm) : ParseTerm :=
    match params {
        List.cons p rest =>
            match p {
                ParseParam.mk name type_ mult default _attrs =>
                    lam_params_loop rest (pt_lam name type_ body)
            },
        List.empty => body
    }

#[partial]
def def_to_decl (body : ParseTerm) (name : Identifier) (typ : ParseTerm) (vis : Visibility) (params : List ParseParam) : ParseDecl :=
    let empty_constraints : List TypeConstraint := List.empty in
    let empty_attrs : List Attribute := List.empty in
    pd_def_d (ParseDef.mk (NamePath.mk (List.cons name List.empty)) typ body empty_constraints empty_attrs vis params)

// --- Canonical declaration parsers (de Bruijn Term) ---

// Helper: build de Bruijn binding context from param names (reversed = innermost first).

// ─── `def` parameter destructuring (`plans/implementations/
// struct-field-destructuring.md`'s Phase 8) ─────────────────────────────
//
// `ParsedParam`-aware siblings of `parsed_param_as_param`/`ctx_of_params`/
// `lam_params` above, used ONLY by the `def_params*`/`def_body*` chain
// (`lang/parser.mo`, further down this file) -- `instance`/`class`/
// `defmacro` params never support destructuring (mirroring the Rust
// reference's own restriction: only `def_param`'s single-parenthesized-
// group form does, never an implicit `{...}` clause or a shared-type
// multi-name group), so `ctx_of_params`/`lam_params` themselves stay
// untouched for those other call sites.

#[partial]
def parsed_param_as_param (pp : ParsedParam) : ParseParam :=
    match pp {
        ParsedParam.plain p => p,
        ParsedParam.destructured p _fp => p,
    }

#[partial]
def parsed_params_as_params (pps : List ParsedParam) : List ParseParam :=
    match pps {
        List.cons pp rest => List.cons (parsed_param_as_param pp) (parsed_params_as_params rest),
        List.empty => List.empty
    }

#[partial]
def plain_params_as_parsed (params : List ParseParam) : List ParsedParam :=
    match params {
        List.cons p rest => List.cons (ParsedParam.plain p) (plain_params_as_parsed rest),
        List.empty => List.empty
    }

/// `lam_params`, but wraps a `destructured` param's body in one extra
/// `match` first -- same shape as the Rust reference's own `def_parser`/
/// `lambda` Phase 3/4 handling. Reuses a REAL `MatchCase.mk` (bare name,
/// the field pattern's own written-order binders, `Option.some fp`) plus
/// a plain `Term.var 0` scrutinee reference (correct by construction:
/// nothing sits between the `Term.lam` this wraps and the `Term.match`'s
/// own scrutinee slot, so the just-bound `__struct_param` is always at
/// depth 0 there) -- an entirely ordinary field-pattern match term,
/// indistinguishable from one written out by hand, so Phase 7's
/// type-checker elaboration (`type_check_field_pattern_case`/
/// `term_permute`) handles reordering it against the real constructor at
/// type-check time with NO new logic needed here. `body` itself was
/// already parsed against a extended via `ctx_of_parsed_params`
/// above (the field binders, not `__struct_param`), so it's already in
/// the exact written-order de-Bruijn form a real field-pattern case body
/// would be -- no reindexing needed at this point either.
#[partial]
def lam_parsed_params (pps : List ParsedParam) (body : ParseTerm) : ParseTerm :=
    let rev : List ParsedParam := list_reverse pps in
    lam_parsed_params_loop rev body

#[partial]
def lam_parsed_params_loop (pps : List ParsedParam) (body : ParseTerm) : ParseTerm :=
    match pps {
        List.cons pp rest =>
            match pp {
                ParsedParam.plain p =>
                    match p {
                        ParseParam.mk name type_ mult default_ attrs =>
                            lam_parsed_params_loop rest (pt_lam name type_ body)
                    },
                ParsedParam.destructured p fp =>
                    match p {
                        ParseParam.mk name type_ mult default_ attrs =>
                            let bare_name : Identifier := Identifier.id "" in
                            let binders : List Identifier := field_pattern_binder_names fp in
                            let some_fp : Option FieldPattern := Option.some fp in
                            let case_ : ParseMatchCase :=
                                ParseMatchCase.mk bare_name binders body some_fp Option.none in
                            let cases : List ParseMatchCase := List.cons case_ List.empty in
                            let scrutinee : ParseTerm := pt_var (NameRef.nid name) in
                            let wrapped : ParseTerm := pt_lit (ParseLiteral.match_ scrutinee cases) in
                            lam_parsed_params_loop rest (pt_lam name type_ wrapped)
                    },
            },
        List.empty => body
    }

// Shared `{ ... }` brace-list helpers for `use`/`open` filters. `brace_open`
// consumes `{` plus any following whitespace so the item parser starts
// clean; `brace_close` skips leading whitespace before matching `}`, since
// the item/separator parsers don't skip trailing whitespace themselves.

def brace_open (input : Text) : ParseResult Text String :=
    match tag "{" input {
        success rem out => success (skip_spaces rem) out,
        fail e => fail e
    }

def brace_close (input : Text) : ParseResult Text String :=
    tag "}" (skip_spaces input)

def brace_sep (input : Text) : ParseResult Text String :=
    match tag "," (skip_spaces input) {
        success rem out => success (skip_spaces rem) out,
        fail e => fail e
    }

def as_kw (input : Text) : ParseResult Text String :=
    tag "as" (skip_spaces input)

// use module.path { items }
//
// A single item inside `use Module { ... }`: `*` (glob), `name`,
// `name as alias`, `name { items }` (sub-module), or
// `name as alias { items }` (renamed sub-module). Tried in that order
// since each is a strict prefix of the next — alt_fold retries every
// alternative from the same original input on failure, so no manual
// backtracking is needed here.

#[partial]
def use_brace_item (input : Text) : ParseResult Text UseItem :=
    alt_fold [use_brace_item_glob, use_brace_item_sub_rename, use_brace_item_sub,
        use_brace_item_rename, use_brace_item_name] input

def use_brace_item_glob (input : Text) : ParseResult Text UseItem :=
    match tag "*" input {
        success rem _ => success rem UseItem.use_glob,
        fail e => fail e
    }

/// The name position of a `use Module { ... }` item: an ordinary
/// identifier, or a `.`-separated dotted SPELLING (`List.length`) naming a
/// dotted declaration.
///
/// Stays ONE identifier whose text still contains the dots, matching
/// `use_item_name` on the Rust host. A brace item's job is to match a
/// declaration's own spelled name (`decl_local_name` renders a `NamePath`
/// `.`-joined for exactly this comparison), so keeping the item whole
/// means no split/join mismatch between the two implementations. The
/// sub-module forms keep a plain `identifier` — a sub-module is a file,
/// so it is always one segment and the alt ordering still lands
/// `Sub.x` on the name arm and `Sub {x}` on the sub-module arm.
#[partial]
def use_brace_item_name_dotted (input : Text) : ParseResult Text String :=
    map_parse join_dotted_identifiers dotted_identifier input

def use_brace_item_name (input : Text) : ParseResult Text UseItem :=
    match use_brace_item_name_dotted input {
        success rem name => success rem (UseItem.use_name (Identifier.id name)),
        fail e => fail e
    }

#[partial]
def use_brace_item_rename (input : Text) : ParseResult Text UseItem :=
    match use_brace_item_name_dotted input {
        success rem name => use_brace_item_rename_alias name rem,
        fail e => fail e
    }

def use_brace_item_rename_alias (name : String) (input : Text) : ParseResult Text UseItem :=
    match as_kw (skip_spaces input) {
        success rem _ => match identifier (skip_spaces rem) {
            success rem2 alias => success rem2 (UseItem.use_rename (Identifier.id name) (Identifier.id alias)),
            fail e => fail e
        },
        fail e => fail e
    }

#[partial]
def use_brace_item_sub (input : Text) : ParseResult Text UseItem :=
    match identifier input {
        success rem name => use_brace_item_sub_items name rem,
        fail e => fail e
    }

#[partial]
def use_brace_item_sub_items (name : String) (input : Text) : ParseResult Text UseItem :=
    match use_brace_items (skip_spaces input) {
        success rem items => success rem (UseItem.use_sub (Identifier.id name) items),
        fail e => fail e
    }

#[partial]
def use_brace_item_sub_rename (input : Text) : ParseResult Text UseItem :=
    match identifier input {
        success rem name => use_brace_item_sub_rename_alias name rem,
        fail e => fail e
    }

#[partial]
def use_brace_item_sub_rename_alias (name : String) (input : Text) : ParseResult Text UseItem :=
    match as_kw (skip_spaces input) {
        success rem _ => match identifier (skip_spaces rem) {
            success rem2 alias => use_brace_item_sub_rename_items name alias rem2,
            fail e => fail e
        },
        fail e => fail e
    }

#[partial]
def use_brace_item_sub_rename_items (name : String) (alias : String) (input : Text) : ParseResult Text UseItem :=
    match use_brace_items (skip_spaces input) {
        success rem items => success rem (UseItem.use_sub_rename (Identifier.id name) (Identifier.id alias) items),
        fail e => fail e
    }

#[partial]
def use_brace_items (input : Text) : ParseResult Text (List UseItem) :=
    delimited_by brace_open (separated_by brace_sep use_brace_item) brace_close input

def use_brace_filter (input : Text) : ParseResult Text UseFilter :=
    map_parse UseFilter.use_items use_brace_items input

/// Optional `{ items }` filter after `use Module`. Absent braces yield
/// `UseFilter.use_bare` (deprecated bare use) without failing the parse.
def use_opt_filter (input : Text) : ParseResult Text UseFilter :=
    let after_ws : Text := skip_spaces input in
    match use_brace_filter after_ws {
        success rem filter => success rem filter,
        fail e => success after_ws UseFilter.use_bare
    }

/// `use` has its own binary `pub use` handling rather than the shared
/// `Visibility` type (there's no `priv use` form) — an optional `pub `
/// prefix directly before the `use` keyword.
#[partial]
def use_parser (input : Text) : ParseResult Text ParseDecl :=
    use_try_pub (tag "pub" input) input

#[partial]
def use_try_pub (r : ParseResult Text String) (orig : Text) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => use_pub_require_ws rem orig,
        fail _ => use_kw (tag "use" orig) false
    }

#[partial]
def use_pub_require_ws (rem : Text) (orig : Text) : ParseResult Text ParseDecl :=
    match ws1 rem {
        success rem2 _ => use_kw (tag "use" rem2) true,
        fail _ => use_kw (tag "use" orig) false
    }

#[partial]
def use_kw (r : ParseResult Text String) (public : Bool) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => match use_path_parser (skip_spaces rem) {
            success rem2 path => use_after_path path public rem2,
            fail e => fail e
        },
        fail e => fail e
    }

def use_after_path (path : ModulePath) (public : Bool) (input : Text) : ParseResult Text ParseDecl :=
    match use_opt_filter input {
        success rem filter => success rem (pd_use_d path filter public),
        fail e => fail e
    }

// open module.path [{names}] [in decl]
//
// Optional braces (unlike `use`, still mandatory) restrict `open` to a
// plain identifier list — no glob/rename/sub-module forms. An optional
// trailing `in <decl>` (one of def/class/instance/struct/type) makes the
// open apply only to that one wrapped declaration.

def open_names (input : Text) : ParseResult Text (List Identifier) :=
    map_parse (List.map Identifier.id) (separated_by brace_sep identifier) input

def open_filter_only (input : Text) : ParseResult Text OpenFilter :=
    map_parse OpenFilter.open_only (delimited_by brace_open open_names brace_close) input

def open_opt_filter (input : Text) : ParseResult Text OpenFilter :=
    let after_ws : Text := skip_spaces input in
    match open_filter_only after_ws {
        success rem filter => success rem filter,
        fail e => success after_ws OpenFilter.open_all
    }

def in_kw (input : Text) : ParseResult Text String :=
    tag "in" (skip_spaces input)

/// The one declaration that does NOT go through `decl_parser` (it admits
/// only the five forms that can be scoped by an `open ... in`), so it
/// records its own span. The start is the input with leading whitespace
/// already dropped, not the raw `input`, so the span covers the
/// declaration rather than the gap before it.
def scoped_open_inner_decl (input : Text) : ParseResult Text ParseDecl :=
    scoped_open_inner_decl_at (skip_spaces input)

#[partial]
def scoped_open_inner_decl_at (src : Text) : ParseResult Text ParseDecl :=
    decl_at src (alt_fold [def_parser, class_parser, instance_parser, struct_parser, type_parser] src)

#[partial]
def open_parser (input : Text) : ParseResult Text ParseDecl :=
    match tag "open" input {
        success rem _ => match name_path_parser (skip_spaces rem) {
            success rem2 path => open_after_path path rem2,
            fail e => fail e
        },
        fail e => fail e
    }

#[partial]
def open_after_path (path : NamePath) (input : Text) : ParseResult Text ParseDecl :=
    match open_opt_filter input {
        success rem filter => open_after_filter path filter rem,
        fail e => fail e
    }

#[partial]
def open_after_filter (path : NamePath) (filter : OpenFilter) (input : Text) : ParseResult Text ParseDecl :=
    match opt (preceded_by in_kw scoped_open_inner_decl) input {
        success rem maybe_decl => success rem (open_build path filter maybe_decl),
        fail e => fail e
    }

def open_build (path : NamePath) (filter : OpenFilter) (maybe_decl : Option ParseDecl) : ParseDecl :=
    match maybe_decl {
        Option.some decl => pd_scoped_open_d path filter decl,
        Option.none => pd_open_d path filter
    }

/// `#[...]`-attributed `use`/`open`. Neither carries an attribute slot,
/// so the attributes ride on the parser-internal `attrs_d` wrapper until
/// `cfg_filter_parse_decls` resolves it.
#[partial]
def attributed_use_open_parser (input : Text) : ParseResult Text ParseDecl :=
    match opt_attributes input {
        success rem attrs => attributed_use_open_nonempty attrs rem input,
        fail e => fail e
    }

#[partial]
def attributed_use_open_nonempty (attrs : List Attribute) (rem : Text) (input : Text) : ParseResult Text ParseDecl :=
    match attrs {
        List.empty => fail (ParseError.custom "expected attributes" input),
        List.cons a more => attributed_use_open_body (List.cons a more) (alt_fold [use_parser, open_parser] rem),
    }

#[partial]
def attributed_use_open_body (attrs : List Attribute) (r : ParseResult Text ParseDecl) : ParseResult Text ParseDecl :=
    match r {
        success rem d => success rem (pd_attrs_d attrs d),
        fail e => fail e
    }

// infix (op) := path
//
// There is no precedence clause. Operator precedence and associativity come
// from the hardcoded `op_table`, exactly as in the Rust host's `infix_parser`
// (`rust/core/src/parser.rs`). An earlier self-hosted grammar accepted
// `infix:N (op) := path` and discarded `N`; that spelling is rejected now, so
// the two compilers agree.

def infix_parser (input : Text) : ParseResult Text ParseDecl :=
    match vis_parser input {
        success rem vis => infix_vis rem vis,
        fail e => fail e
    }

def infix_vis (input : Text) (vis : Visibility) : ParseResult Text ParseDecl :=
    match tag "infix" input {
        success rem _ => infix_paren rem vis,
        fail e => fail e
    }

def infix_paren (input : Text) (vis : Visibility) : ParseResult Text ParseDecl :=
    match tag "(" (skip_spaces input) {
        success rem _ => infix_op rem vis,
        fail e => fail e
    }

def infix_op (input : Text) (vis : Visibility) : ParseResult Text ParseDecl :=
    match operator_parse (skip_spaces input) {
        success rem op => infix_close rem op vis,
        fail e => fail e
    }

def infix_close (input : Text) (op : String) (vis : Visibility) : ParseResult Text ParseDecl :=
    match tag ")" (skip_spaces input) {
        success rem _ => infix_assign rem op vis,
        fail e => fail e
    }

def infix_assign (input : Text) (op : String) (vis : Visibility) : ParseResult Text ParseDecl :=
    match tag ":=" (skip_spaces input) {
        success rem _ => infix_path rem op vis,
        fail e => fail e
    }

def infix_path (input : Text) (op : String) (vis : Visibility) : ParseResult Text ParseDecl :=
    match name_path_parser (skip_spaces input) {
        success rem path => success rem (pd_infix_d (Operator.mk op) path vis),
        fail e => fail e
    }

// struct Name { field1 : Type, field2 : Type := default }
//
// `#[...]` attributes (e.g. `#[derive BEq BOrd Debug Lens]`) are
// captured here via `opt_attributes` and patched onto the fully-parsed
// `Decl` afterward — the exact shape `type_parser`'s own
// `type_try_attrs`/`type_apply_attrs` pair uses just below, and for the
// same reason: a bare `struct` parser never even looks at a leading `#`,
// so `#[derive ...] struct Point {...}` used to fail outright
// (`examples/derive.mo`).

#[partial]
def struct_parser (input : Text) : ParseResult Text ParseDecl :=
    struct_try_attrs (opt_attributes input) input

// Same `skip_docstrings (skip_spaces rem)` gap-fix as `type_try_attrs`
// documents on itself: `#[attr] // comment` immediately above `struct`
// has no other skip point.
#[partial]
def struct_try_attrs (r : ParseResult Text (List Attribute)) (orig : Text) : ParseResult Text ParseDecl :=
    match r {
        success rem attrs => struct_apply_attrs (struct_vis_entry (skip_docstrings (skip_spaces rem))) attrs,
        fail _ => struct_vis_entry orig
    }

#[partial]
def struct_vis_entry (input : Text) : ParseResult Text ParseDecl :=
    match vis_parser input {
        success rem vis => struct_vis rem vis,
        fail e => fail e
    }

#[partial]
def struct_apply_attrs (dr : ParseResult Text ParseDecl) (attrs : List Attribute) : ParseResult Text ParseDecl :=
    match dr {
        success rem decl =>
            match decl.kind {
                struct_d s =>
                    match s {
                        ParseStruct.mk name fields _ vis =>
                            success rem (pd_struct_d (ParseStruct.mk name fields attrs vis))
                    },
                _ => success rem decl
            },
        fail e => fail e
    }

#[partial]
def struct_vis (input : Text) (vis : Visibility) : ParseResult Text ParseDecl :=
    struct_kw (tag "struct" input) vis

#[partial]
def struct_kw (r : ParseResult Text String) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => struct_name (dotted_def_name (skip_spaces rem)) vis,
        fail e => fail e
    }

#[partial]
def struct_name (r : ParseResult Text String) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem name => struct_brace (tag "{" (skip_spaces rem)) (Identifier.id name) vis,
        fail e => fail e
    }

#[partial]
def struct_brace (r : ParseResult Text String) (name : Identifier) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => struct_fields rem name vis,
        fail e => fail e
    }

#[partial]
def struct_fields (input : Text) (name : Identifier) (vis : Visibility) : ParseResult Text ParseDecl :=
    match separated_by (tag ",") (preceded_by ws0_and_comments (struct_one_field)) input {
        success rem fields =>
            match tag "}" (skip_docstrings (skip_spaces rem)) {
                // `List.empty` is the placeholder this whole parsing
                // chain builds with; `struct_apply_attrs` above patches
                // the real attribute list onto the finished decl,
                // matching how `type_apply_attrs` treats
                // `ParseInductive`'s own `attrs` slot.
                success rem2 _ => success rem2 (pd_struct_d (ParseStruct.mk name fields List.empty vis)),
                fail e => fail (ParseError.custom "expected }" rem)
            },
        fail e => fail e
    }

#[partial]
def struct_one_field (input : Text) : ParseResult Text ParseStructField :=
    struct_field_name (identifier input)

#[partial]
def struct_field_name (r : ParseResult Text String) : ParseResult Text ParseStructField :=
    match r {
        success rem name => struct_field_colon (tag ":" (skip_spaces rem)) (Identifier.id name),
        fail e => fail e
    }

#[partial]
def struct_field_colon (r : ParseResult Text String) (name : Identifier) : ParseResult Text ParseStructField :=
    match r {
        success rem _ => struct_field_type (type_expression (skip_docstrings (skip_spaces rem))) name,
        fail e => fail e
    }

#[partial]
def struct_field_type (r : ParseResult Text ParseTerm) (name : Identifier) : ParseResult Text ParseStructField :=
    match r {
        success rem typ => struct_field_default (tag ":=" (skip_spaces rem)) rem name typ,
        fail e => fail e
    }

#[partial]
def struct_field_default (r : ParseResult Text String) (orig : Text) (name : Identifier) (typ : ParseTerm) : ParseResult Text ParseStructField :=
    match r {
        success rem _ => struct_field_default_val (expression (skip_docstrings (skip_spaces rem))) name typ,
        fail _ =>
            let none : Option ParseTerm := Option.none in
            success orig (ParseStructField.mk name typ none Multiplicity.many)
    }

#[partial]
def struct_field_default_val (r : ParseResult Text ParseTerm) (name : Identifier) (typ : ParseTerm) : ParseResult Text ParseStructField :=
    match r {
        success rem defval =>
            let some_val : Option ParseTerm := Option.some defval in
            success rem (ParseStructField.mk name typ some_val Multiplicity.many),
        fail e => fail e
    }

// type Name { constructor1 (args), constructor2 }
//
// `#[...]` attributes (e.g. `#[derive_cli]`) previously didn't parse at
// all before `type` (unlike `def`, which at least tolerated and
// skipped them) — captured here via `opt_attributes` and patched onto
// the fully-parsed `Decl` afterward, same "placeholder now, patch
// later" shape `def_parser`'s own `def_try_attrs`/`def_apply_attrs`
// use just above.

#[partial]
def type_parser (input : Text) : ParseResult Text ParseDecl :=
    type_try_attrs (opt_attributes input) input

// Same fix, same reason as `def_try_attrs` just above: `skip_docstrings
// (skip_spaces rem)`, not `rem` bare -- a `#[attr] // comment` line
// right before `type ...`/`struct ...`/`class ...` had no skip AT ALL
// (not even bare whitespace) between the attribute and `type_vis_entry`.
#[partial]
def type_try_attrs (r : ParseResult Text (List Attribute)) (orig : Text) : ParseResult Text ParseDecl :=
    match r {
        success rem attrs => type_apply_attrs (type_vis_entry (skip_docstrings (skip_spaces rem))) attrs,
        fail _ => type_vis_entry orig
    }

#[partial]
def type_vis_entry (input : Text) : ParseResult Text ParseDecl :=
    match vis_parser input {
        success rem vis => type_vis rem vis,
        fail e => fail e
    }

#[partial]
def type_apply_attrs (dr : ParseResult Text ParseDecl) (attrs : List Attribute) : ParseResult Text ParseDecl :=
    match dr {
        success rem decl =>
            match decl.kind {
                inductive_d ind =>
                    match ind {
                        ParseInductive.mk name params kind cons _ vis =>
                            success rem (pd_inductive_d (ParseInductive.mk name params kind cons attrs vis))
                    },
                _ => success rem decl
            },
        fail e => fail e
    }

#[partial]
def type_vis (input : Text) (vis : Visibility) : ParseResult Text ParseDecl :=
    type_kw (tag "type" input) vis

#[partial]
def type_kw (r : ParseResult Text String) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => type_name (dotted_def_name (skip_spaces rem)) vis,
        fail e => fail e
    }

#[partial]
def type_name (r : ParseResult Text String) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem name =>
            let empty_params : List ParseParam := List.empty in
            type_params_loop rem (Identifier.id name) empty_params vis,
        fail e => fail e
    }

// Type-level params come in two shapes: bare identifiers (`type Either E
// A {`, kind defaulted to `Type`/Sort 1) and, previously entirely
// unsupported, parenthesized typed params (`type Eq (A : Sort 1) (a : A)
// (b : A) : Prop {`). An optional `: Kind` before `{` (`Prop`/`Sort n`)
// was also unsupported — both blocked `init/prelude.mo`'s `True`/`Eq`
// (a self-hosting-adjacent stdlib file). Both are captured into real
// `Param`/`Term` values now (previously dropped even when the bare-param
// case parsed: `type_to_decl` hardcoded empty params and `Sort 1`).
#[partial]
def type_params_loop (input : Text) (name : Identifier) (params : List ParseParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    type_params_try_bare (identifier (skip_spaces input)) input name params vis

#[partial]
def type_params_try_bare (r : ParseResult Text String) (orig : Text) (name : Identifier) (params : List ParseParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem next => type_params_loop rem name (List.cons (parse_param_many (Identifier.id next) (pt_sort (SortLevel.concrete 1))) params) vis,
        fail _ => type_params_try_paren (tag "(" (skip_spaces orig)) orig name params vis
    }

#[partial]
def type_params_try_paren (r : ParseResult Text String) (orig : Text) (name : Identifier) (params : List ParseParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => type_params_paren_name (identifier (skip_spaces rem)) name params vis,
        fail _ => type_params_try_universe (tag "{" (skip_spaces orig)) orig name params vis
    }

/// A universe-level parameter clause on a `type` head: `{u}` or
/// `{u : Universe}`, the `type` analogue of the `def` grammar's `{…}`
/// clause (which `def_implicit_close` also drops — see its comment).
/// Accepted only so the declaration can be SPELLED; the level variables
/// survive by name in the params' types and the kind, and nothing
/// generalizes or checks an inductive's kind (`check_inductive_with_scope`
/// ignores `_typ`).
///
/// The brace is also the constructor body, and `type Unit { unit }` is an
/// ordinary single-nullary-constructor declaration, so every failure in
/// this chain FALLS BACK to `type_kind_or_brace orig`, letting
/// `type_brace` re-read the brace as the body. A clause is only accepted
/// when what follows its `}` can begin another param, the `: Kind`, or the
/// body — see `type_params_universe_continue`.
#[partial]
def type_params_try_universe (r : ParseResult Text String) (orig : Text) (name : Identifier) (params : List ParseParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => type_params_universe_name (identifier (skip_spaces rem)) orig name params vis,
        fail _ => type_kind_or_brace orig name params vis
    }

#[partial]
def type_params_universe_name (r : ParseResult Text String) (orig : Text) (name : Identifier) (params : List ParseParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => type_params_universe_colon (tag ":" (skip_spaces rem)) rem orig name params vis,
        fail _ => type_kind_or_brace orig name params vis
    }

#[partial]
def type_params_universe_colon (r : ParseResult Text String) (rem : Text) (orig : Text) (name : Identifier) (params : List ParseParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem2 _ => type_params_universe_annotation (tag_keyword "Universe" (skip_spaces rem2)) orig name params vis,
        fail _ => type_params_universe_close (tag "}" (skip_spaces rem)) orig name params vis
    }

/// The annotation is required to be `Universe`: a body constructor that
/// happens to be followed by `:` (`{ refl : Eq A a a }`) must not be
/// mistaken for a clause, so any other annotation backtracks to the body.
#[partial]
def type_params_universe_annotation (r : ParseResult Text String) (orig : Text) (name : Identifier) (params : List ParseParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => type_params_universe_close (tag "}" (skip_spaces rem)) orig name params vis,
        fail _ => type_kind_or_brace orig name params vis
    }

#[partial]
def type_params_universe_close (r : ParseResult Text String) (orig : Text) (name : Identifier) (params : List ParseParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => type_params_universe_continue rem orig name params vis,
        fail _ => type_kind_or_brace orig name params vis
    }

/// After a `}`-closed universe clause, continue only if the next token can
/// begin another param (`(`/`{`/a bare identifier) or the kind (`:`).
/// Anything else — EOF, a following declaration's keyword, a constructor
/// body's `,` — means the brace was the BODY, so re-read it as one.
///
/// Comments are skipped before the check; they are also what gets handed
/// to `type_params_loop`, since that loop's own `skip_spaces` does not
/// consume them.
#[partial]
def type_params_universe_continue (input : Text) (orig : Text) (name : Identifier) (params : List ParseParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    let rem : Text := skip_docstrings (skip_spaces input) in
    type_params_universe_continue_try (tag "(" rem) rem orig name params vis

#[partial]
def type_params_universe_continue_try (r : ParseResult Text String) (rem : Text) (orig : Text) (name : Identifier) (params : List ParseParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success _ _ => type_params_loop rem name params vis,
        fail _ => type_params_universe_continue_brace (tag "{" rem) rem orig name params vis
    }

#[partial]
def type_params_universe_continue_brace (r : ParseResult Text String) (rem : Text) (orig : Text) (name : Identifier) (params : List ParseParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success _ _ => type_params_loop rem name params vis,
        fail _ => type_params_universe_continue_kind (tag ":" rem) rem orig name params vis
    }

#[partial]
def type_params_universe_continue_kind (r : ParseResult Text String) (rem : Text) (orig : Text) (name : Identifier) (params : List ParseParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success _ _ => type_kind_or_brace rem name params vis,
        fail _ => type_params_universe_continue_bare (identifier rem) rem orig name params vis
    }

#[partial]
def type_params_universe_continue_bare (r : ParseResult Text String) (rem : Text) (orig : Text) (name : Identifier) (params : List ParseParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success _ _ => type_params_loop rem name params vis,
        fail _ => type_kind_or_brace orig name params vis
    }

#[partial]
def type_params_paren_name (r : ParseResult Text String) (name : Identifier) (params : List ParseParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem pname => type_params_paren_colon (tag ":" (skip_spaces rem)) pname name params vis,
        fail e => fail e
    }

#[partial]
def type_params_paren_colon (r : ParseResult Text String) (pname : String) (name : Identifier) (params : List ParseParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ =>
            type_params_paren_type (type_expression rem) pname name params vis,
        fail e => fail e
    }

#[partial]
def type_params_paren_type (r : ParseResult Text ParseTerm) (pname : String) (name : Identifier) (params : List ParseParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem typ => type_params_paren_close (tag ")" (skip_spaces rem)) (parse_param_many (Identifier.id pname) typ) name params vis,
        fail e => fail e
    }

#[partial]
def type_params_paren_close (r : ParseResult Text String) (p : ParseParam) (name : Identifier) (params : List ParseParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => type_params_loop rem name (List.cons p params) vis,
        fail e => fail e
    }

/// After all params: an optional `: Kind` (`Prop`, `Sort n`, ...) before
/// the `{`, defaulting to `Type` (Sort 1) when absent.
#[partial]
def type_kind_or_brace (input : Text) (name : Identifier) (params : List ParseParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    type_try_kind (tag ":" (skip_spaces input)) input name params vis

#[partial]
def type_try_kind (r : ParseResult Text String) (orig : Text) (name : Identifier) (params : List ParseParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ =>
            type_kind_expr (type_expression rem) name params vis,
        fail _ => type_brace (tag "{" (skip_spaces orig)) name params (pt_sort (SortLevel.concrete 1)) vis
    }

#[partial]
def type_kind_expr (r : ParseResult Text ParseTerm) (name : Identifier) (params : List ParseParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem kind => type_brace (tag "{" (skip_spaces rem)) name params kind vis,
        fail e => fail e
    }

#[partial]
def type_brace (r : ParseResult Text String) (name : Identifier) (params : List ParseParam) (kind : ParseTerm) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => type_constructors rem name params kind vis,
        fail e => fail e
    }

/// `preceded_by`'s own `before` parser needs a `Text -> ParseResult
/// String` shape (matching `ws0`'s), so a comment-aware skip can't be
/// spliced in as bare `skip_docstrings (skip_spaces ...)` (a plain
/// `String -> String`) the way every OTHER site in this file does --
/// this wraps it to fit. Fixes a doc comment between two constructor
/// variants (`type X { a (...), /// doc\n b (...) }`) breaking the
/// whole type declaration -- same underlying comment-skip gap as
/// `match_case_arrow`/`if_then_branch`/etc. elsewhere in this file, just
/// needing a different shape here since `type_constructors` goes
/// through the generic `separated_by`/`preceded_by` combinators instead
/// of a hand-written per-branch chain.
#[partial]
def ws0_and_comments (input : Text) : ParseResult Text String :=
    // The payload is unused (`preceded_by` discards it); a cursor is not a
    // `String` any more, so the empty one is the honest answer.
    success (skip_docstrings (skip_spaces input)) ""

#[partial]
def type_constructors (input : Text) (name : Identifier) (params : List ParseParam) (kind : ParseTerm) (vis : Visibility) : ParseResult Text ParseDecl :=
    match separated_by (tag ",") (preceded_by ws0_and_comments (type_one_constructor)) input {
        success rem cons =>
            match tag "}" (skip_docstrings (skip_spaces rem)) {
                success rem2 _ => success rem2 (type_to_decl name (list_reverse params) kind cons vis),
                fail e => fail (ParseError.custom "expected }" rem)
            },
        fail e => fail e
    }

#[partial]
def type_one_constructor (input : Text) : ParseResult Text ParseInductConstructor :=
    type_cons_name (identifier input)

#[partial]
def type_cons_name (r : ParseResult Text String) : ParseResult Text ParseInductConstructor :=
    match r {
        success rem name => type_cons_try_gadt (tag ":" (skip_spaces rem)) rem (Identifier.id name),
        fail e => fail e
    }

/// GADT-style constructor: `name : FullType` (e.g. `refl : Eq A a a` in
/// `init/prelude.mo`'s `Eq` type), as opposed to `name (args)`/bare
/// `name`. Tried first since a real `(`/bare-field constructor never has
/// `:` directly after its name.
#[partial]
def type_cons_try_gadt (r : ParseResult Text String) (orig : Text) (name : Identifier) : ParseResult Text ParseInductConstructor :=
    match r {
        success rem _ =>
            type_cons_gadt_type (type_expression rem) name,
        fail _ => type_cons_paren_or_nil (tag "(" (skip_spaces orig)) orig name
    }

#[partial]
def type_cons_gadt_type (r : ParseResult Text ParseTerm) (name : Identifier)
    : ParseResult Text ParseInductConstructor :=
    match r {
        success rem typ =>
            let empty_params : List ParseParam := List.empty in
            success rem (ParseInductConstructor.mk (NamePath.mk (List.cons name List.empty)) empty_params typ),
        fail e => fail e
    }

// Constructor field parsing needs to support all of: a bare unnamed type
// with no parens at all (`io A`, `tag String`), a single parenthesized
// unnamed type (`mp (List Identifier)`), one-or-more comma-separated
// named-or-bare fields within a group (`mk (a: A, b: B)`), and — the
// dominant style throughout lang/types.mo itself, 42+ uses — MULTIPLE
// separate curried `(...)` groups (`mk (a: A) (b: B) (c: C)`). Previously
// only a single named-field group (`some (a: A)`) was supported; anything
// else left trailing text unconsumed and hard-failed the whole `type`
// declaration (a self-hosting blocker: lang/types.mo and
// lang/parser/core.mo's own foundational types use exactly these shapes).
#[partial]
def type_cons_paren_or_nil (r : ParseResult Text String) (orig : Text) (name : Identifier) : ParseResult Text ParseInductConstructor :=
    match r {
        success rem _ => type_cons_one_group_content rem name List.empty,
        fail _ => type_cons_bare_or_implicit orig name
    }

/// No `(` at all right after the constructor name — `plans/
/// implementations/struct-field-destructuring.md`'s Phase 5 adds a FIRST
/// attempt here: a brace-declared field list (`circle { radius : F64,
/// border : Bool }`), the same convenience `core/`'s own Phase 0 adds to
/// `constructor_parser`. Reuses `struct_one_field` (this file's own
/// struct-body field grammar) verbatim. Only committed to once a comma is
/// confirmed after the first field (`type_cons_brace_confirm`) — a
/// single, comma-less brace clause (`{A : Type}`) is structurally
/// identical to this constructor's own PER-CONSTRUCTOR IMPLICIT type
/// param clause (`type_cons_implicit`, tried unconditionally FIRST in
/// `core/`'s own `implicit_params`/`constructor_parser`, so this mirrors
/// that same boundary case exactly, not a new one) -- falls through to
/// the pre-existing bare-type-then-implicit-clause chain, COMPLETELY
/// UNCHANGED, for anything that isn't a confirmed multi-field brace
/// declaration, preserving today's per-constructor implicit-type-param
/// support exactly.
#[partial]
def type_cons_bare_or_implicit (orig : Text) (name : Identifier) : ParseResult Text ParseInductConstructor :=
    type_cons_try_brace_fields (tag "{" (skip_spaces orig)) orig name

#[partial]
def type_cons_try_brace_fields (r : ParseResult Text String) (orig : Text) (name : Identifier) : ParseResult Text ParseInductConstructor :=
    match r {
        success rem _ =>
            type_cons_brace_probe (struct_one_field (skip_spaces rem)) orig name (skip_spaces rem),
        fail _ => type_cons_try_bare (type_expression orig) orig name
    }

/// `fields_start` is the position right after the opening `{` (before the
/// first field) — kept around so a CONFIRMED multi-field brace
/// declaration can be re-parsed from scratch via `separated_by` (a
/// separate, self-contained field-list parser, simpler to reuse whole
/// than to thread this probe's own partial state into) once a comma
/// after the first field proves this really is one, rather than trying
/// to splice this probe's own already-parsed first field onto whatever
/// `separated_by` parses next.
///
/// A single field is ALSO confirmed (not just a multi-field, comma-
/// separated list) when it carries its own `:=` default: the pre-
/// existing implicit-clause grammar (`type_cons_implicit`) has no `:=`
/// support at all, so a default already disambiguates away from it —
/// exactly mirroring `core/`'s own boundary case (`implicit_param`'s
/// grammar likewise has no `:=` clause, so `{ x : T := v }` never
/// matches it either, falling through to the REAL, rejecting field
/// parser there too) — without this, a single-field default would
/// silently vanish into the old skip-based implicit-clause path instead
/// of being rejected by `type_cons_brace_to_constructor` below.
#[partial]
def type_cons_brace_probe (r : ParseResult Text ParseStructField) (orig : Text) (name : Identifier) (fields_start : Text) : ParseResult Text ParseInductConstructor :=
    match r {
        success rem field => type_cons_brace_probe_field field rem orig name fields_start,
        // Not even one field parses (e.g. `{}`, or genuinely malformed) —
        // not a brace-field declaration at all — fall back to the
        // pre-existing chain, unchanged, from the ORIGINAL pre-`{` position.
        fail _ => type_cons_try_bare (type_expression orig) orig name
    }

#[partial]
def type_cons_brace_probe_field (field : ParseStructField) (rem : Text) (orig : Text) (name : Identifier) (fields_start : Text) : ParseResult Text ParseInductConstructor :=
    match field {
        ParseStructField.mk _ _ fdefault _ =>
            match fdefault {
                Option.some _ =>
                    let confirmed : ParseResult Text String := success rem "" in
                    type_cons_brace_confirm confirmed orig name fields_start,
                Option.none => type_cons_brace_confirm (tag "," (skip_spaces rem)) orig name fields_start,
            }
    }

#[partial]
def type_cons_brace_confirm (r : ParseResult Text String) (orig : Text) (name : Identifier) (fields_start : Text) : ParseResult Text ParseInductConstructor :=
    match r {
        success _ _ =>
            match separated_by (tag ",") (preceded_by ws0_and_comments (struct_one_field)) fields_start {
                success rem fields => type_cons_brace_close (tag "}" (skip_spaces rem)) name fields,
                fail e => fail e
            },
        fail _ => type_cons_try_bare (type_expression orig) orig name
    }

#[partial]
def type_cons_brace_close (r : ParseResult Text String) (name : Identifier) (fields : List ParseStructField) : ParseResult Text ParseInductConstructor :=
    match r {
        success rem _ => type_cons_brace_to_constructor rem name fields,
        fail e => fail e
    }

/// `StructField -> Param`, REJECTING any field with a default value —
/// mirrors `core/`'s own `fields_to_cons_params` (`rust/core/src/term.rs`,
/// this plan's Phase 0): an ordinary `type` constructor is only ever
/// invoked through plain positional application, never struct-literal
/// syntax, so a `:=` default here would be silently dead code — better
/// to error than accept something that does nothing. Unlike
/// `struct_fields_to_params` (`lang/scope.mo`, a STRUCT's own implicit
/// constructor, which keeps defaults), this is the rejecting sibling
/// `named-field-construction.md`'s own `stru_field_to_def_param` vs. this
/// plan's `fields_to_cons_params` split already established on the
/// `core/` side.
#[partial]
def type_cons_brace_to_constructor (rem : Text) (name : Identifier) (fields : List ParseStructField) : ParseResult Text ParseInductConstructor :=
    match cons_fields_to_params fields {
        Option.some params =>
            success rem (ParseInductConstructor.mk (NamePath.mk (List.cons name List.empty)) params (pt_hole)),
        Option.none =>
            fail (ParseError.custom "a brace-declared constructor field has a default value, which is not supported on a bare `type` constructor (only `struct` bodies support field defaults)" rem)
    }

/// `StructField -> Param`, REJECTING any field with a default value (by
/// returning `Option.none` for the WHOLE list rather than the offending
/// field alone) — mirrors `core/`'s own `fields_to_cons_params`
/// (`rust/core/src/term.rs`, this plan's Phase 0): an ordinary `type`
/// constructor is only ever invoked through plain positional
/// application, never struct-literal syntax, so a `:=` default here
/// would be silently dead code — better to error than accept something
/// that does nothing. Unlike `struct_fields_to_params` (`lang/scope.mo`,
/// a STRUCT's own implicit constructor, which keeps defaults), this is
/// the rejecting sibling `named-field-construction.md`'s own
/// `stru_field_to_def_param` vs. this plan's `fields_to_cons_params`
/// split already established on the `core/` side.
#[partial]
def cons_fields_to_params (fields : List ParseStructField) : Option (List ParseParam) :=
    match fields {
        List.empty =>
            let empty_params : List ParseParam := List.empty in
            Option.some empty_params,
        List.cons f rest =>
            match f {
                ParseStructField.mk fname ftyp fdefault fmult =>
                    match fdefault {
                        Option.some _ => Option.none,
                        Option.none =>
                            match cons_fields_to_params rest {
                                Option.some ps =>
                                    let no_attrs : List Attribute := List.empty in
                                    let none : Option ParseTerm := Option.none in
                                    let p : ParseParam := ParseParam.mk fname ftyp fmult none no_attrs in
                                    Option.some (List.cons p ps),
                                Option.none => Option.none
                            }
                    }
            }
    }

#[partial]
def type_cons_try_bare (r : ParseResult Text ParseTerm) (orig : Text) (name : Identifier) : ParseResult Text ParseInductConstructor :=
    match r {
        success rem typ =>
            let p : ParseParam := parse_param_many (Identifier.id "_") typ in
            success rem (ParseInductConstructor.mk (NamePath.mk (List.cons name List.empty)) (List.cons p List.empty) (pt_hole)),
        fail _ => type_cons_implicit (tag "{" (skip_spaces orig)) orig name
    }

/// Parse one field inside an already-open `(...)` group: named (`a: A`,
/// possibly MULTIPLE names sharing one type — `(b0 b1 ... b15 : List
/// (Pair K V))`, `std/map.mo`'s `Buckets16` constructor — or bare/
/// unnamed (`List Identifier`). Multi-name support here mirrors
/// `def_explicit_more_names`'s already-fixed shape for `def` params;
/// this constructor-field path had its own separate (and, until now,
/// single-name-only) implementation.
#[partial]
def type_cons_one_group_content (input : Text) (name : Identifier) (params : List ParseParam) : ParseResult Text ParseInductConstructor :=
    // Capture zero-or-more `#[attr]`s before the field itself (e.g.
    // `motes/clap/src/tests/cli_derive_tests.mo`'s `compile (path : String)
    // (#[arg] verbose : Bool)` -- a per-FIELD attribute, distinct from
    // `def_try_attrs`'s own per-DEF attribute list this constructor-field
    // grammar never shared code with) and thread them down to the built
    // `Param` (`ctor_params_for_names_attrs`). Without the skip,
    // `identifier`/`type_expression` both failed outright on the leading
    // `#`, failing the whole constructor, the whole enclosing `type`,
    // and (via `decls_try`'s "any failure silently truncates the rest of
    // the file" leniency) silently dropping every declaration after it --
    // which is why the skip came first; the CAPTURE is what
    // `#[derive Cli]` needs on top (see `ctor_params_for_names_attrs`'s
    // own doc comment for the concrete bug a discarded list caused).
    let empty_attrs : List Attribute := List.empty in
    match opt_attributes_go (skip_spaces input) empty_attrs {
        success cleaned attrs => type_cons_group_name (identifier cleaned) cleaned attrs name params,
        fail _ =>
            let cleaned : Text := skip_spaces input in
            type_cons_group_name (identifier cleaned) cleaned empty_attrs name params,
    }

#[partial]
def type_cons_group_name (r : ParseResult Text String) (orig : Text) (attrs : List Attribute) (name : Identifier) (params : List ParseParam) : ParseResult Text ParseInductConstructor :=
    match r {
        success rem pname =>
            let names : List Identifier := List.cons (Identifier.id pname) List.empty in
            type_cons_group_more_names rem attrs name params names orig,
        fail _ => type_cons_group_bare (type_expression orig) orig attrs name params
    }

/// After the first field name, try more space-separated names sharing
/// one type before requiring `:` — see `type_cons_one_group_content`'s
/// doc comment. `field_start` is threaded through unchanged all the way
/// from BEFORE the first name was even parsed — needed so
/// `type_cons_group_colon` can backtrack all the way there (not just to
/// the position after the last collected name) if no `:` ever turns up:
/// a bare/unnamed field whose type is itself a multi-identifier
/// application (`map (Buckets16 K V)`, no field name or colon at all)
/// looks EXACTLY like "several field names with no type" until the
/// colon check fails — at which point the only correct move is to
/// re-parse the whole thing from `field_start` as a bare type
/// expression, not hard-fail (that regressed `std/map.mo`'s `HashMap`
/// constructor, whose sole field is exactly this shape).
#[partial]
def type_cons_group_more_names (input : Text) (attrs : List Attribute) (name : Identifier) (params : List ParseParam) (names : List Identifier) (field_start : Text) : ParseResult Text ParseInductConstructor :=
    type_cons_group_more_names_try (identifier (skip_spaces input)) input attrs name params names field_start

#[partial]
def type_cons_group_more_names_try (r : ParseResult Text String) (orig : Text) (attrs : List Attribute) (name : Identifier) (params : List ParseParam) (names : List Identifier) (field_start : Text) : ParseResult Text ParseInductConstructor :=
    match r {
        success rem pname => type_cons_group_more_names rem attrs name params (List.cons (Identifier.id pname) names) field_start,
        fail _ => type_cons_group_colon (tag ":" (skip_spaces orig)) attrs name params names field_start
    }

#[partial]
def type_cons_group_colon (r : ParseResult Text String) (attrs : List Attribute) (name : Identifier) (params : List ParseParam) (names : List Identifier) (field_start : Text) : ParseResult Text ParseInductConstructor :=
    match r {
        success rem _ => type_cons_group_type (type_expression (skip_docstrings (skip_spaces rem))) attrs name params names,
        fail _ => type_cons_group_bare (type_expression field_start) field_start attrs name params
    }

/// Builds one `Param` per name (all sharing `typ`) directly onto the
/// OUTER field accumulator `params` via the shared `params_for_names`
/// helper — `names` (most-recent-first, reversed here back to
/// declaration order) combined with `params_for_names`'s own "cons onto
/// whatever accumulator it's given" behavior means this correctly
/// interleaves with fields from other groups without a separate merge
/// step.
#[partial]
def type_cons_group_type (r : ParseResult Text ParseTerm) (attrs : List Attribute) (name : Identifier) (params : List ParseParam) (names : List Identifier) : ParseResult Text ParseInductConstructor :=
    match r {
        success rem typ =>
            let new_params : List ParseParam := ctor_params_for_names_attrs (list_reverse names) typ attrs params in
            type_cons_group_after_item rem name new_params,
        fail e => fail e
    }

#[partial]
def type_cons_group_bare (r : ParseResult Text ParseTerm) (orig : Text) (attrs : List Attribute) (name : Identifier) (params : List ParseParam) : ParseResult Text ParseInductConstructor :=
    match r {
        success rem typ =>
            let p : ParseParam := match parse_param_many (Identifier.id "_") typ {
                ParseParam.mk n t m d _ => ParseParam.mk n t m d attrs,
            } in
            type_cons_group_after_item rem name (List.cons p params),
        fail e => fail e
    }

/// After one field: another comma-separated field in the SAME group, or
/// the group's closing `)`.
#[partial]
def type_cons_group_after_item (input : Text) (name : Identifier) (params : List ParseParam) : ParseResult Text ParseInductConstructor :=
    type_cons_group_try_comma (tag "," (skip_spaces input)) input name params

#[partial]
def type_cons_group_try_comma (r : ParseResult Text String) (orig : Text) (name : Identifier) (params : List ParseParam) : ParseResult Text ParseInductConstructor :=
    match r {
        success rem _ => type_cons_one_group_content (skip_spaces rem) name params,
        fail _ => type_cons_group_close orig name params
    }

#[partial]
def type_cons_group_close (input : Text) (name : Identifier) (params : List ParseParam) : ParseResult Text ParseInductConstructor :=
    type_cons_group_close_try (tag ")" (skip_spaces input)) input name params

#[partial]
def type_cons_group_close_try (r : ParseResult Text String) (orig : Text) (name : Identifier) (params : List ParseParam) : ParseResult Text ParseInductConstructor :=
    match r {
        success rem _ => type_cons_more_groups rem name params,
        fail _ => fail (ParseError.custom "expected , or ) in constructor fields" orig)
    }

/// After a group closes: another curried `(...)` group, or done.
/// `skip_docstrings` (not just `skip_spaces`) before probing for the next
/// `(` -- a `///` doc comment sitting BETWEEN two curried param groups
/// (e.g. `llvm/src/ir.mo`'s `LLVMModule.mk`, which documents its own
/// `debug_source` field this way) otherwise makes `tag "("` fail here,
/// falls through to `type_cons_try_return_type`'s own `tag ":"` probe
/// (which fails too, on the same unskipped comment text), and the
/// constructor silently ends early with the comment+every remaining
/// param group left unconsumed -- which then fails the enclosing `type`
/// declaration's own closing-`}` check and, since `decls_parser`'s
/// top-level loop treats any decl failure as "no more decls" rather than
/// a hard error, silently truncates the REST OF THE FILE from the decls
/// list. Confirmed via a minimal repro (`type Foo { mk (a : I64) (b :
/// I64) /// comment\n (c : I64), }`) and directly on `llvm/src/ir.mo`
/// itself (`decls_parser` stopped at exactly 11 decls, right before
/// `type LLVMModule`, matching `LLVMModule.mk`'s own mid-param-list
/// doc comment) -- this was `test_typecheck_lang_main`'s actual root
/// cause, not a signature-visibility or instance-dispatch bug.
#[partial]
def type_cons_more_groups (input : Text) (name : Identifier) (params : List ParseParam) : ParseResult Text ParseInductConstructor :=
    type_cons_try_next_group (tag "(" (skip_docstrings (skip_spaces input))) input name params

#[partial]
def type_cons_try_next_group (r : ParseResult Text String) (orig : Text) (name : Identifier) (params : List ParseParam) : ParseResult Text ParseInductConstructor :=
    match r {
        success rem _ => type_cons_one_group_content rem name params,
        fail _ => type_cons_try_return_type orig name params
    }

/// After all of a constructor's `(...)` param groups: an optional
/// GADT-style trailing `: ReturnType` (`cons (a : A) (List A) : List
/// A`, init/prelude.mo's own `List` -- previously this was always
/// Term.hole here regardless, leaving `: List A` unconsumed, which
/// hard-failed the enclosing `type` declaration's own closing-`}`
/// check). Falls back to Term.hole (the prior, still-correct behavior
/// for the common case of no explicit return type at all) whenever
/// there's no `:` here, or what follows it isn't a valid type
/// expression.
#[partial]
def type_cons_try_return_type (orig : Text) (name : Identifier) (params : List ParseParam) : ParseResult Text ParseInductConstructor :=
    match tag ":" (skip_spaces orig) {
        success rem _ => type_cons_return_type (type_expression (skip_docstrings (skip_spaces rem))) orig name params,
        fail _ => success orig (ParseInductConstructor.mk (NamePath.mk (List.cons name List.empty)) (list_reverse params) (pt_hole))
    }

#[partial]
def type_cons_return_type (r : ParseResult Text ParseTerm) (orig : Text) (name : Identifier) (params : List ParseParam) : ParseResult Text ParseInductConstructor :=
    match r {
        success rem typ => success rem (ParseInductConstructor.mk (NamePath.mk (List.cons name List.empty)) (list_reverse params) typ),
        fail _ => success orig (ParseInductConstructor.mk (NamePath.mk (List.cons name List.empty)) (list_reverse params) (pt_hole)),
    }

/// A constructor's per-constructor implicit type-param clause
/// (`any {A : Type} (value : A)`): `{ id+ : Type }`, parsed STRICTLY --
/// the same "accept the syntax, discard the content" contract as
/// `def_implicit_close` (auto-generalization makes the clause's
/// bindings redundant, but they still have to *parse*), and the same
/// strictness the Rust reference's `implicit_param`
/// (rust/core/src/parser.rs) applies. This used to skip the clause's
/// content with `take_while is_not_close_curly`, accepting ANY text up
/// to `}` -- including a `!`/`?`/`%` multiplicity prefix, which the
/// prefix-removal grammar must reject, and any other malformed clause.
#[partial]
def type_cons_implicit (r : ParseResult Text String) (orig : Text) (name : Identifier) : ParseResult Text ParseInductConstructor :=
    match r {
        success rem _ => type_cons_implicit_name (identifier (skip_spaces rem)) rem orig name,
        fail _ =>
            let empty_params : List ParseParam := List.empty in
            success orig (ParseInductConstructor.mk (NamePath.mk (List.cons name List.empty)) empty_params (pt_hole))
    }

/// After the first name in the clause, try more space-separated names
/// sharing one type (`{K V : Type}`), same shape as
/// `def_implicit_more_names`.
#[partial]
def type_cons_implicit_name (r : ParseResult Text String) (brace_rem : Text) (orig : Text) (name : Identifier) : ParseResult Text ParseInductConstructor :=
    match r {
        success rem2 _ => type_cons_implicit_name (identifier (skip_spaces rem2)) rem2 orig name,
        fail _ => type_cons_implicit_colon (tag ":" (skip_spaces brace_rem)) brace_rem orig name
    }

#[partial]
def type_cons_implicit_colon (r : ParseResult Text String) (brace_rem : Text) (orig : Text) (name : Identifier) : ParseResult Text ParseInductConstructor :=
    match r {
        success rem2 _ => type_cons_implicit_type (type_expression rem2) brace_rem orig name,
        fail e => fail e
    }

#[partial]
def type_cons_implicit_type (r : ParseResult Text ParseTerm) (brace_rem : Text) (orig : Text) (name : Identifier) : ParseResult Text ParseInductConstructor :=
    match r {
        success rem2 _ => type_cons_implicit_close (tag "}" (skip_spaces rem2)) rem2 orig name,
        fail e => fail e
    }

#[partial]
def type_cons_implicit_close (r : ParseResult Text String) (after_bracket : Text) (orig : Text) (name : Identifier) : ParseResult Text ParseInductConstructor :=
    match r {
        success rem _ => type_cons_paren_or_nil (tag "(" (skip_spaces rem)) rem name,
        fail _ =>
            let empty_params : List ParseParam := List.empty in
            success after_bracket (ParseInductConstructor.mk (NamePath.mk (List.cons name List.empty)) empty_params (pt_hole))
    }

#[partial]
def type_to_decl (name : Identifier) (params : List ParseParam) (kind : ParseTerm) (cons : List ParseInductConstructor) (vis : Visibility) : ParseDecl :=
    let empty_attrs : List Attribute := List.empty in
    pd_inductive_d (ParseInductive.mk (NamePath.mk (List.cons name List.empty)) params kind cons empty_attrs vis)

/// Optional `pub `/`priv ` prefix before a declaration keyword (parsed
/// after any attributes) — defaults to `Visibility.package_private` when
/// absent. Mirrors the Rust reference's `vis_parser` exactly, including
/// requiring trailing whitespace after the keyword itself (via `ws1`) so
/// `pub`/`priv` as a genuine identifier prefix — e.g. a hypothetical
/// `public`/`privateName` def — isn't misread as the keyword; on that
/// mismatch this backs off to `orig` (the untouched pre-attempt position)
/// and reports `package_private`, letting the caller's own keyword tag
/// (`def`/`type`/...) fail normally against the real, un-consumed text.
/// Applies to `def`/`type`(inductive)/`class`/`struct`/`instance`/
/// `infix` — NOT `use` (own separate `pub`-prefix handling, since `priv
/// use` isn't a real form) or `open` (no visibility concept at all).
#[partial]
def vis_parser (input : Text) : ParseResult Text Visibility :=
    vis_try_pub (tag "pub" input) input

#[partial]
def vis_try_pub (r : ParseResult Text String) (orig : Text) : ParseResult Text Visibility :=
    match r {
        success rem _ => vis_require_ws rem Visibility.pub_ orig,
        fail _ => vis_try_priv (tag "priv" orig) orig
    }

#[partial]
def vis_try_priv (r : ParseResult Text String) (orig : Text) : ParseResult Text Visibility :=
    match r {
        success rem _ => vis_require_ws rem Visibility.priv_ orig,
        fail _ => success orig Visibility.package_private
    }

#[partial]
def vis_require_ws (rem : Text) (v : Visibility) (orig : Text) : ParseResult Text Visibility :=
    match ws1 rem {
        success rem2 _ => success rem2 v,
        fail _ => success orig Visibility.package_private
    }

// def [#attrs] name {implicit} (explicit) : ret_type := body
// `#[...]` attributes are now captured for real via `opt_attributes`
// (see that function's own doc comment above) rather than skipped —
// `def_try_attrs` captures them once at the very start, then
// `def_apply_attrs` patches them onto the already-fully-parsed `Decl`
// afterward, exactly mirroring `def_apply_constraints`'s own
// "placeholder now, patch later" pattern just below (see ITS doc
// comment for why: avoids threading a new accumulator through the
// whole `def_params`/`def_body`/... chain down to `def_to_decl`).

#[partial]
def def_parser (input : Text) : ParseResult Text ParseDecl :=
    def_try_attrs (opt_attributes input) input

// `skip_docstrings` (not just `skip_spaces`) between the closing `]` and
// whatever comes next -- `#[attr] // trailing comment\ndef ...` (a real
// corpus shape, `std/sha256.mo`) used to only `skip_spaces`, leaving the
// `//`-comment text in front of `vis_parser`, which doesn't recognize it
// as a valid visibility/def token and fails the WHOLE declaration. Fixed
// 2026-08-25 -- this was silently truncating `lang.module`'s LENIENT
// dependency-walk parse (`decls_try`'s own documented "on a real parse
// failure ... silently stops" gap) partway through any file with this
// shape, dropping every declaration from there to EOF with no
// diagnostic at all -- confirmed as the root cause of several
// `slow_tests/typecheck_*_tests.mo` failures (`Sha256.zero_bytes`
// onward silently missing from scope whenever `std/sha256.mo` was
// loaded as a dependency, despite checking `std/sha256.mo` directly,
// via the STRICT parser, working fine all along).
#[partial]
def def_try_attrs (r : ParseResult Text (List Attribute)) (orig : Text) : ParseResult Text ParseDecl :=
    match r {
        success rem attrs => def_apply_attrs (def_vis_done (vis_parser (skip_docstrings (skip_spaces rem)))) attrs,
        fail _ => def_vis_done (vis_parser (skip_spaces orig))
    }

/// Patch the real attrs onto the fully-parsed `Decl` — see
/// `def_try_attrs`'s doc comment above. `attrs` is `List.empty` for
/// the overwhelming majority of defs (no `#[...]` present at all —
/// `opt_attributes` always succeeds, even with zero attributes found),
/// so this only ever changes the constructed `Def`'s `attrs` field
/// away from its own already-`List.empty` default when there really
/// was one.
#[partial]
def def_apply_attrs (dr : ParseResult Text ParseDecl) (attrs : List Attribute) : ParseResult Text ParseDecl :=
    match dr {
        success rem decl =>
            match decl.kind {
                def_d d =>
                    match d {
                        ParseDef.mk {name, typ, term, constraints, vis, params, ..} =>
                            success rem (pd_def_d (ParseDef.mk name typ term constraints attrs vis params))
                    },
                _ => success rem decl
            },
        fail e => fail e
    }

/// `vis_parser` never itself fails (defaults to `package_private`), so
/// this always takes the success branch — matches the shape every other
/// `Result`-consuming step in this parser uses, no special case needed.
#[partial]
def def_vis_done (r : ParseResult Text Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem vis => def_kw (tag "def" (skip_spaces rem)) vis,
        fail e => fail e
    }

#[partial]
def def_kw (r : ParseResult Text String) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => def_name (dotted_def_name (skip_spaces rem)) vis,
        fail e => fail e
    }

/// A def's name, e.g. `foo` or the very common method-style
/// `Option.get_or_default`/`IO.println`. `def_name` previously parsed
/// this with a bare `identifier`, which stops at the first `.` — every
/// dotted def name in the codebase (the norm for method-style stdlib
/// functions) failed to parse as a result. That failure used to be
/// silently swallowed by `decls_try`'s old truncate-on-fail behavior, so
/// it went unnoticed until real files were loaded end-to-end.
#[partial]
def dotted_def_name (input : Text) : ParseResult Text String :=
    map_parse join_dotted_identifiers dotted_identifier input

#[partial]
def def_name (r : ParseResult Text String) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem name => def_try_constraints (tag "[" (skip_spaces rem)) (skip_spaces rem) (Identifier.id name) vis,
        fail e => fail e
    }

/// A `def`-level `[Constraint A, ...]` clause between the name and its
/// params (real usage: `std/map.mo`'s `def BTreeMap.beq [BEq K, BEq V]
/// (a b : BTreeMap K V) : Bool := ...`) — previously entirely
/// unsupported (`class`/`instance`/`type` all already had their own
/// `[...]` constraint parsing, `def` never did). Patches the parsed
/// constraints onto the fully-parsed `Decl` afterward via
/// `def_apply_constraints`, the same "placeholder now, patch later"
/// pattern already used by `class`/`instance` (`def_to_decl` keeps
/// hardcoding an empty constraint list as that placeholder) — avoids
/// threading a new accumulator through the whole `def_params`/
/// `def_body`/... chain down to `def_to_decl`.
#[partial]
def def_try_constraints (r : ParseResult Text String) (orig : Text) (name : Identifier) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => def_constraints_content (take_while is_not_bracket rem) rem name vis,
        fail _ => def_params_entry orig name vis
    }

#[partial]
def def_constraints_content (r : ParseResult Text String) (orig : Text) (name : Identifier) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ =>
            def_constraints_then_close
                (type_constraint_list (Input.input_slice (Text.offset rem - Text.offset orig) orig))
                rem name vis,
        fail _ => fail (ParseError.custom "expected ]" orig)
    }

#[partial]
def def_constraints_then_close (cr : ParseResult Text (List TypeConstraint)) (input : Text) (name : Identifier) (vis : Visibility) : ParseResult Text ParseDecl :=
    match cr {
        success _ constraints => def_constraints_close_bracket (tag "]" input) constraints name vis,
        fail _ =>
            let empty_cs : List TypeConstraint := List.empty in
            def_constraints_close_bracket (tag "]" input) empty_cs name vis
    }

#[partial]
def def_constraints_close_bracket (r : ParseResult Text String) (constraints : List TypeConstraint) (name : Identifier) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => def_apply_constraints (def_params_entry (skip_spaces rem) name vis) constraints,
        fail e => fail (ParseError.custom "expected ] after def constraint" (parse_error_remaining e))
    }

#[partial]
def def_params_entry (input : Text) (name : Identifier) (vis : Visibility) : ParseResult Text ParseDecl :=
    let empty : List ParsedParam := List.empty in
    def_params (def_params_loop input empty) name vis

// ─── Implicit-parameter clauses ───────────────────────────────────────
//
// An implicit clause (`{A : Type}`, `{a : A}`) is parsed into a marked
// `ParsedParam` so the clause's DECLARED type survives to the type
// builder. The marker never reaches `Def.params`: `explicit_params_of`
// filters it out before the body lambda chain, the Pi chain and the
// `Def` are built. The old behavior (dropping the clause and letting
// `elaborate_type`'s `wrap_forall` invent a `Sort 1` domain for every
// free name) could not type a TERM parameter like `{a : A}` -- it became
// `a : Sort 1`, so `f a` in `proofs/src/paths.mo` failed with
// `expected A, found Prop`. A declared clause's type is the only place
// that information exists.

def implicit_param_marker : Attribute := {
    name := Identifier.id "__implicit_clause",
    args := List.empty,
}

#[terminating]
def attrs_mention_implicit (attrs : List Attribute) : Bool :=
    match attrs {
        List.empty => false,
        List.cons a rest =>
            if String.beq (show_identifier a.name) "__implicit_clause"
            then true
            else attrs_mention_implicit rest,
    }

def parse_param_is_implicit (p : ParseParam) : Bool :=
    attrs_mention_implicit p.attrs

def parsed_param_is_implicit (pp : ParsedParam) : Bool :=
    match pp {
        ParsedParam.plain p => parse_param_is_implicit p,
        ParsedParam.destructured p _ => parse_param_is_implicit p,
    }

/// The EXPLICIT params, in the accumulated (reverse-source) order the rest
/// of the param chain already uses.
#[terminating]
def explicit_params_of (pps : List ParsedParam) : List ParsedParam :=
    match pps {
        List.empty => List.empty,
        List.cons p rest =>
            if parsed_param_is_implicit p
            then explicit_params_of rest
            else List.cons p (explicit_params_of rest),
    }

/// The IMPLICIT params, in SOURCE order. A clause is parsed right-to-left
/// (the name list grows by consing), so building the params by consing
/// again restores source order at the head of the list.
#[terminating]
def implicit_params_of (pps : List ParsedParam) : List ParsedParam :=
    match pps {
        List.empty => List.empty,
        List.cons p rest =>
            if parsed_param_is_implicit p
            then List.cons p (implicit_params_of rest)
            else implicit_params_of rest,
    }

/// One marked `ParsedParam` per clause name, in `names` order (the caller
/// passes source order).
#[terminating]
def marked_implicit_params (names : List Identifier) (typ : ParseTerm)
    : List ParsedParam :=
    match names {
        List.empty => List.empty,
        List.cons nm rest =>
            let p : ParseParam := {
                name := nm,
                type_ := typ,
                mult := Multiplicity.many,
                default := Option.none,
                attrs := List.cons implicit_param_marker List.empty,
            } in
            List.cons (ParsedParam.plain p) (marked_implicit_params rest typ),
    }

#[terminating]
def append_parsed_params (before : List ParsedParam) (after : List ParsedParam)
    : List ParsedParam :=
    match before {
        List.empty => after,
        List.cons p rest => List.cons p (append_parsed_params rest after),
    }

/// `{u : Universe}` is the LEVEL clause; it is still dropped (its name
/// becomes a `BinderInfo.level` binder via `free_level_vars`/
/// `wrap_level_forall`), so it must not become a term `forall`.
def parse_term_is_universe (t : ParseTerm) : Bool :=
    match t.kind {
        ParseTermKind.var nref =>
            match nref {
                NameRef.nid id => String.beq (show_identifier id) "Universe",
                _ => false,
            },
        _ => false,
    }

/// Patch the real constraints onto the fully-parsed `Decl` — see
/// `def_try_constraints`'s doc comment above.
#[partial]
def def_apply_constraints (dr : ParseResult Text ParseDecl) (constraints : List TypeConstraint)
    : ParseResult Text ParseDecl :=
    match dr {
        success rem decl =>
            match decl.kind {
                def_d d =>
                    match d {
                        ParseDef.mk {name, typ, term, attrs, vis, params, ..} =>
                            success rem (pd_def_d (ParseDef.mk name typ term constraints attrs vis params))
                    },
                _ => success rem decl
            },
        fail e => fail e
    }

#[partial]
def def_params_loop (input : Text) (params : List ParsedParam) : ParseResult Text (List ParsedParam) :=
    def_params_try_implicit (tag "{" input) input params

#[partial]
def def_params_try_implicit (r : ParseResult Text String) (orig : Text) (params : List ParsedParam) : ParseResult Text (List ParsedParam) :=
    match r {
        success rem _ => def_implicit_param (identifier (skip_spaces rem)) rem params,
        fail _ => def_params_try_explicit (tag "(" orig) orig params
    }

#[partial]
def def_implicit_param (r : ParseResult Text String) (rem : Text) (params : List ParsedParam) : ParseResult Text (List ParsedParam) :=
    match r {
        success rem2 name =>
            let names : List Identifier := List.cons (Identifier.id name) List.empty in
            def_implicit_more_names rem2 rem names params,
        fail e => fail e
    }

/// After the first name in a `{...}` implicit-param clause, try more
/// space-separated names sharing one type (`{K V : Type}`, not just
/// `{K : Type} {V : Type}`) — same shape as the already-fixed explicit
/// `(a b : Type)` case. Every name is kept: each one becomes a `forall`
/// binder with the clause's declared type.
#[partial]
def def_implicit_more_names (input : Text) (brace_rem : Text)
    (names : List Identifier) (params : List ParsedParam)
    : ParseResult Text (List ParsedParam) :=
    def_implicit_more_names_try (identifier (skip_spaces input)) input brace_rem names params

#[partial]
def def_implicit_more_names_try (r : ParseResult Text String) (orig : Text)
    (brace_rem : Text) (names : List Identifier) (params : List ParsedParam)
    : ParseResult Text (List ParsedParam) :=
    match r {
        success rem2 nm =>
            def_implicit_more_names rem2 brace_rem
                (List.cons (Identifier.id nm) names) params,
        fail _ => def_implicit_colon (tag ":" (skip_spaces orig)) brace_rem orig names params
    }

#[partial]
def def_implicit_colon (r : ParseResult Text String) (brace_rem : Text) (rem : Text)
    (names : List Identifier) (params : List ParsedParam)
    : ParseResult Text (List ParsedParam) :=
    match r {
        success rem2 _ =>
            def_implicit_type (type_expression rem2) brace_rem rem names params,
        fail e => fail e
    }

#[partial]
def def_implicit_type (r : ParseResult Text ParseTerm) (brace_rem : Text) (rem : Text)
    (names : List Identifier) (params : List ParsedParam)
    : ParseResult Text (List ParsedParam) :=
    match r {
        success rem2 typ => def_implicit_close (tag "}" rem2) brace_rem names typ params,
        fail e => fail e
    }

/// Closes a `{name : type}` implicit-param clause.
///
/// The clause's names/types are now KEPT, as marked `ParsedParam`s, so the
/// type builder can give each one its declared domain (`{a : A}` must bind
/// `a : A`, not the `Sort 1` placeholder `wrap_forall` used when the clause
/// was discarded). `explicit_params_of` filters the markers out before the
/// body lambda chain, the Pi chain and `Def.params` are built, so the
/// def's arity and parsed param list are unchanged.
///
/// The old explicit-param RESET is preserved: a def's explicit params
/// written before an implicit clause are dropped, because the language
/// requires implicit clauses first (the previous code encoded that by
/// restarting `params` from empty; this keeps only the already-collected
/// implicit entries).
///
/// `{u : Universe}` is the LEVEL analogue and is still dropped: `u`
/// becomes a `BinderInfo.level` binder because a `Sort u` in the
/// surviving signature puts it in `free_level_vars`, which
/// `elaborate_type` wraps with `wrap_level_forall`. A clause in a def
/// whose signature never mentions `Sort u` therefore binds nothing.
///
/// `plans/implementations/named-field-construction.md`'s Phase 7: on
/// failure (a `,` where `}` was expected — the one point a comma-
/// separated def-param brace block, `{x : T, y : T2}`, first diverges
/// from this implicit-param clause's own grammar, which has no comma
/// support at all), resume from `brace_rem` — the position right after
/// the original `{`, threaded unchanged through every step of this whole
/// chain — as a NEW attempt to parse a def-param brace block instead of
/// hard-failing. Unlike `core/`'s `nom`-based `alt` (which backtracks
/// automatically), this hand-written CPS parser needs this explicit
/// resumption point. `{K V : Type}` (no comma) still parses as an
/// implicit clause exactly as before — this fallback is only ever
/// reached once `}` has already failed to match here, a shape a
/// comma-less clause never produces.
#[partial]
def def_implicit_close (r : ParseResult Text String) (brace_rem : Text)
    (names : List Identifier) (typ : ParseTerm) (params : List ParsedParam)
    : ParseResult Text (List ParsedParam) :=
    match r {
        success rem2 _ =>
            let kept : List ParsedParam := implicit_params_of params in
            let next : List ParsedParam :=
                if parse_term_is_universe typ
                then kept
                else
                    append_parsed_params kept
                        (marked_implicit_params (list_reverse names) typ) in
            def_params_loop (skip_spaces rem2) next,
        fail _ => def_params_try_brace_block_parsed brace_rem params
    }

/// `def_params_try_brace_block`'s own internal chain stays entirely
/// `List Param`-typed, unchanged -- the brace-block spelling never
/// supports destructuring (matching the Rust reference's own choice to
/// leave its `named-field-construction.md` brace-declaration convenience
/// non-destructuring too), so there's nothing for it to gain from
/// `ParsedParam`. This is just the boundary conversion where it rejoins
/// the (destructuring-aware) main `def_params_loop` chain.
#[partial]
def def_params_try_brace_block_parsed (input : Text) (params : List ParsedParam)
    : ParseResult Text (List ParsedParam) :=
    match def_params_try_brace_block input (parsed_params_as_params params) {
        success rem plain => success rem (plain_params_as_parsed plain),
        fail e => fail e
    }

/// A def's whole parameter list as one brace block (`{x : T, y : T2}`),
/// an alternative spelling of the usual separate `(x : T) (y : T2)`
/// groups — deliberately WITHOUT `:=` default support (unlike `core/`'s
/// own Phase 3, which reuses `struct_field_parser`'s existing support):
/// `Term.lam` (this def's own body-chain representation) has no
/// default/multiplicity slot at all to carry one to, matching this
/// plan's own `lang/` Non-Goal. A `:=` encountered where a `,`/`}` is
/// expected is a genuine parse error here, not silently accepted and
/// dropped.
#[partial]
def def_params_try_brace_block (input : Text) (params : List ParseParam) : ParseResult Text (List ParseParam) :=
    def_brace_param (identifier (skip_spaces input)) params

#[partial]
def def_brace_param (r : ParseResult Text String) (params : List ParseParam) : ParseResult Text (List ParseParam) :=
    match r {
        success rem name => def_brace_colon (tag ":" (skip_spaces rem)) name params,
        fail e => fail e
    }

#[partial]
def def_brace_colon (r : ParseResult Text String) (name : String) (params : List ParseParam) : ParseResult Text (List ParseParam) :=
    match r {
        success rem _ =>
            def_brace_type (type_expression rem) name params,
        fail e => fail e
    }

#[partial]
def def_brace_type (r : ParseResult Text ParseTerm) (name : String) (params : List ParseParam) : ParseResult Text (List ParseParam) :=
    match r {
        success rem typ => def_brace_try_default (tag ":=" (skip_spaces rem)) rem name typ params,
        fail e => fail e
    }

#[partial]
def def_brace_try_default (r : ParseResult Text String) (orig : Text) (name : String) (typ : ParseTerm) (params : List ParseParam) : ParseResult Text (List ParseParam) :=
    match r {
        success rem _ =>
            match expression (skip_spaces rem) {
                success rem2 default_val =>
                    let no_attrs : List Attribute := List.empty in
                    let p : ParseParam := ParseParam.mk (Identifier.id name) typ Multiplicity.many (Option.some default_val) no_attrs in
                    def_brace_sep (skip_spaces rem2) (List.cons p params),
                fail e => fail e
            },
        fail _ =>
            let new_params : List ParseParam := List.cons (parse_param_many (Identifier.id name) typ) params in
            def_brace_sep (skip_spaces orig) new_params
    }

#[partial]
def def_brace_sep (input : Text) (params : List ParseParam) : ParseResult Text (List ParseParam) :=
    def_brace_sep_try (tag "," input) input params

#[partial]
def def_brace_sep_try (r : ParseResult Text String) (orig : Text) (params : List ParseParam) : ParseResult Text (List ParseParam) :=
    match r {
        success rem _ => def_params_try_brace_block (skip_spaces rem) params,
        fail _ => def_brace_close (tag "}" (skip_spaces orig)) params
    }

/// Closes the brace block — a genuine, final stop (unlike `def_explicit_
/// close`, this does NOT loop back into `def_params_loop`): the whole
/// parameter list is this ONE block, matching `struct_inner_parser`'s own
/// (this plan's `core/` Phase 3) all-or-nothing convention — no further
/// paren/brace groups are attempted after it.
#[partial]
def def_brace_close (r : ParseResult Text String) (params : List ParseParam) : ParseResult Text (List ParseParam) :=
    match r {
        success rem _ =>
            let rev : List ParseParam := list_reverse params in
            success rem rev,
        fail e => fail e
    }

#[partial]
def def_params_try_explicit (r : ParseResult Text String) (orig : Text) (params : List ParsedParam) : ParseResult Text (List ParsedParam) :=
    match r {
        // `opt_attributes` captured right after the opening `(` -- the
        // one real per-param attribute shape (`#[arg]`, e.g.
        // `(#[arg] verbose : Bool)` in an `#[derive Cli]`-annotated type's
        // constructor) is on a CONSTRUCTOR field, not a `def` param
        // (see motes/clap/src/tests/cli_derive_tests.mo, now running under
        // both hosts per its own doc comment) -- so this specific path has no
        // in-scope real corpus target, unlike every other piece of this
        // plan. Lower-confidence, hand-repro-only per
        // plans/bootstrapping/self-hosted-compiler.md's own staging.
        success rem _ => def_explicit_attrs (opt_attributes rem) rem params,
        fail _ =>
            let rev : List ParsedParam := list_reverse params in
            success orig rev
    }

#[partial]
def def_explicit_attrs (r : ParseResult Text (List Attribute)) (close_rem : Text) (params : List ParsedParam) : ParseResult Text (List ParsedParam) :=
    match r {
        success rem attrs =>
            def_explicit_try_destructured (field_pattern_parser rem) rem close_rem params attrs,
        fail e => fail e
    }

/// `({ x, y } : T)` -- a destructured `def` parameter (`plans/
/// implementations/struct-field-destructuring.md`'s Phase 8), tried
/// FIRST: `{` can never start `identifier`, so this never backtracks
/// into (or is shadowed by) the plain alternative below. Uses a FIXED
/// binder name (`__struct_param`), not a gensym -- `lang/` has no
/// gensym facility (see `ParsedParam`'s own doc comment, lang/types.mo).
/// No separate "explicit type required" restriction to enforce here
/// (unlike the Rust reference, which allows a destructured lambda param
/// in OTHER, untyped-by-default positions too): this file's whole `def`
/// parameter grammar already requires a type annotation on every param,
/// destructured or not, so the ordinary `:` + type parsing below already
/// gets one for free.
#[partial]
def def_explicit_try_destructured (r : ParseResult Text FieldPattern) (orig : Text) (close_rem : Text) (params : List ParsedParam) (attrs : List Attribute) : ParseResult Text (List ParsedParam) :=
    match r {
        success rem fp => def_explicit_destructured_colon (tag ":" (skip_spaces rem)) close_rem fp params attrs,
        fail _ => def_explicit_param (identifier orig) close_rem params attrs
    }

#[partial]
def def_explicit_destructured_colon (r : ParseResult Text String) (close_rem : Text) (fp : FieldPattern) (params : List ParsedParam) (attrs : List Attribute) : ParseResult Text (List ParsedParam) :=
    match r {
        success rem _ =>
            def_explicit_destructured_type (type_expression rem) close_rem fp params attrs,
        fail e => fail e
    }

#[partial]
def def_explicit_destructured_type (r : ParseResult Text ParseTerm) (close_rem : Text) (fp : FieldPattern) (params : List ParsedParam) (attrs : List Attribute) : ParseResult Text (List ParsedParam) :=
    match r {
        success rem typ => def_explicit_destructured_close (tag ")" rem) close_rem fp typ params attrs,
        fail e => fail e
    }

#[partial]
def def_explicit_destructured_close (r : ParseResult Text String) (close_rem : Text) (fp : FieldPattern) (typ : ParseTerm) (params : List ParsedParam) (attrs : List Attribute) : ParseResult Text (List ParsedParam) :=
    match r {
        success rem _ =>
            let none : Option ParseTerm := Option.none in
            let p : ParseParam := ParseParam.mk (Identifier.id "__struct_param") typ Multiplicity.many none attrs in
            let pp : ParsedParam := ParsedParam.destructured p fp in
            def_params_loop (skip_spaces rem) (List.cons pp params),
        fail e => fail e
    }

#[partial]
def def_explicit_param (r : ParseResult Text String) (close_rem : Text) (params : List ParsedParam) (attrs : List Attribute) : ParseResult Text (List ParsedParam) :=
    match r {
        success rem name => def_explicit_more_names rem close_rem (List.cons (Identifier.id name) List.empty) params attrs,
        fail e => fail e
    }

/// After the first param name, try to parse MORE space-separated names
/// sharing one type before requiring `:` — supports `(a b : Type)`, the
/// dominant shape for binary functions throughout the stdlib, not just
/// `(a : Type) (b : Type)`. `names` accumulates most-recently-parsed-first
/// (reverse declaration order), mirroring how `params` itself accumulates.
#[partial]
def def_explicit_more_names (input : Text) (close_rem : Text) (names : List Identifier) (params : List ParsedParam) (attrs : List Attribute) : ParseResult Text (List ParsedParam) :=
    def_explicit_more_names_try (identifier (skip_spaces input)) input close_rem names params attrs

#[partial]
def def_explicit_more_names_try (r : ParseResult Text String) (orig : Text) (close_rem : Text) (names : List Identifier) (params : List ParsedParam) (attrs : List Attribute) : ParseResult Text (List ParsedParam) :=
    match r {
        success rem name => def_explicit_more_names rem close_rem (List.cons (Identifier.id name) names) params attrs,
        fail _ => def_explicit_colon (tag ":" (skip_spaces orig)) close_rem names params attrs
    }

#[partial]
def def_explicit_colon (r : ParseResult Text String) (close_rem : Text) (names : List Identifier) (params : List ParsedParam) (attrs : List Attribute) : ParseResult Text (List ParsedParam) :=
    match r {
        success rem _ =>
            def_explicit_type (type_expression rem) close_rem names params attrs,
        fail e => fail e
    }

#[partial]
def def_explicit_type (r : ParseResult Text ParseTerm) (close_rem : Text) (names : List Identifier) (params : List ParsedParam) (attrs : List Attribute) : ParseResult Text (List ParsedParam) :=
    match r {
        success rem typ => def_explicit_close (tag ")" rem) close_rem names typ params attrs,
        fail e => fail e
    }

#[partial]
def def_explicit_close (r : ParseResult Text String) (close_rem : Text) (names : List Identifier) (typ : ParseTerm) (params : List ParsedParam) (attrs : List Attribute) : ParseResult Text (List ParsedParam) :=
    match r {
        success rem _ => def_params_loop (skip_spaces rem) (params_for_names_attrs (list_reverse names) typ attrs params),
        fail e => fail e
    }

/// Build one `Param` per name (all sharing `typ`), consing each onto
/// `params` in declaration order — `names` must already be in original
/// left-to-right order (i.e. pre-reversed by the caller), matching the
/// existing "most-recent-first, reversed once at the very end" invariant
/// `params` itself follows throughout this parser.
#[partial]
def params_for_names (names : List Identifier) (typ : ParseTerm) (params : List ParseParam) : List ParseParam := match names {
    List.empty => params,
    List.cons n rest => params_for_names rest typ (List.cons (parse_param_many n typ) params),
}

/// Sibling to `params_for_names` used only by the explicit-param chain
/// above (which now always has a captured `attrs` list, possibly
/// empty) — applies `attrs` to every `Param` built from this one
/// `(...)` group. Its THIRD user is `ctor_params_for_names_attrs` just
/// below (the constructor-field chain, `type_cons_group_type`); unlike
/// this one it has no `FieldPattern` to thread, so it is a
/// separate, simpler sibling rather than the same function. Deliberately
/// NOT merged into `params_for_names` itself: `def`'s own `{implicit}`
/// params and `instance`'s implicit-param chain
/// (`instance_implicit_params_loop`) both go through `params_for_names`
/// directly and never need attrs — threading an always-empty extra
/// parameter through those two call sites for no benefit isn't worth
/// it. All names in a shared-type group get the SAME attrs if
/// attributed — untested design choice (no real corpus example combines
/// `#[arg]` with a multi-name group either way).
#[partial]
def params_for_names_attrs (names : List Identifier) (typ : ParseTerm) (attrs : List Attribute) (params : List ParsedParam) : List ParsedParam := match names {
    List.empty => params,
    List.cons n rest =>
        let none : Option ParseTerm := Option.none in
        let p : ParseParam := ParseParam.mk n typ Multiplicity.many none attrs in
        params_for_names_attrs rest typ attrs (List.cons (ParsedParam.plain p) params),
}

/// `params_for_names` with a captured per-FIELD `#[...]` attribute list —
/// the constructor-field chain's own need for the same thing the
/// explicit-param chain gets from `params_for_names_attrs` above.
///
/// This reverses a deliberate earlier simplification:
/// `type_cons_one_group_content` used to parse a field's leading
/// `#[arg]` and DISCARD it ("accept the syntax, discard the content",
/// its own doc comment), on the grounds that "nothing downstream reads a
/// field's own attributes". `#[derive Cli]` does: `motes/clap/src/args.mo`'s
/// `derive_cli_meta` classifies each `FieldInfo` into a `--flag` or a
/// positional purely by `cli_has_arg_attr`, and `FieldInfo.attrs` is fed
/// from exactly this `Param.attrs` slot through
/// `lang/typecheck/meta_reflect.mo`'s `attr_names_val`. Discarding it
/// made every `#[arg]`-annotated field a positional instead — silently,
/// since the generated parser still type-checked (`verbose` was a
/// `String` from `Cli.take_positional` bound where a `Bool` was
/// expected, which nothing on the generated-code path re-verifies).
#[partial]
def ctor_params_for_names_attrs (names : List Identifier) (typ : ParseTerm) (attrs : List Attribute) (params : List ParseParam) : List ParseParam := match names {
    List.empty => params,
    List.cons n rest =>
        match parse_param_many n typ {
            ParseParam.mk n2 t2 m2 d2 _ => ctor_params_for_names_attrs rest typ attrs (List.cons (ParseParam.mk n2 t2 m2 d2 attrs) params),
        },
}

#[partial]
def def_params (r : ParseResult Text (List ParsedParam)) (name : Identifier) (vis : Visibility)
    : ParseResult Text ParseDecl :=
    match r {
        success rem params => def_ret_type (tag ":" (skip_spaces rem)) rem name params vis,
        fail e => fail e
    }

#[partial]
def def_ret_type (r : ParseResult Text String) (orig : Text) (name : Identifier) (params : List ParsedParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ =>
            def_ret_expr (type_expression rem) name params vis,
        fail _ => fail (ParseError.custom "expected : return type" orig)
    }

#[partial]
def def_ret_expr (r : ParseResult Text ParseTerm) (name : Identifier) (params : List ParsedParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem typ => def_body rem name params typ vis,
        fail e => fail e
    }

#[partial]
def def_body (input : Text) (name : Identifier) (params : List ParsedParam) (typ : ParseTerm) (vis : Visibility) : ParseResult Text ParseDecl :=
    def_body_assign (tag ":=" (skip_spaces input)) name params typ vis input

#[partial]
def def_body_assign (r : ParseResult Text String) (name : Identifier) (params : List ParsedParam) (typ : ParseTerm) (vis : Visibility) (orig : Text) : ParseResult Text ParseDecl :=
    match r {
        // type_expression, not plain expression -- a def's value can
        // itself be a type-level Pi-arrow chain used as a value (a type
        // synonym: `def Lens ... : Type := (A -> F B) -> S -> F T`,
        // init/prelude.mo). type_expression is a strict superset of
        // expression here: it falls through to plain `expression`
        // (type_plain) whenever the dependent-paren-binder form doesn't
        // apply, then ALSO checks for a trailing `->` that expression
        // alone never looks for (`->` isn't a general value-level infix
        // operator, so expression's own operator-precedence climbing
        // correctly backtracks over it, leaving it unconsumed) --
        // ordinary value defs with no top-level `->` parse identically
        // either way. Previously `Lens` parsed as SUCCESS but silently
        // left `-> S -> F T` unconsumed, which decls_try's lenient
        // truncate-on-failure then hit as a bogus "next declaration"
        // starting with `->`, truncating everything after it (including
        // List.last, further down the same file).
        // `skip_docstrings (skip_spaces rem)`, not bare `skip_spaces rem`
        // -- a comment directly after `:=`, before a def's body expression,
        // must be skipped like whitespace here too (same comment-skip fix
        // applied throughout this file's `if`/`match`-arm/do-block entry
        // points).
        success rem _ => def_body_expr (type_expression (skip_docstrings (skip_spaces rem))) name params typ vis,
        fail _ => def_body_block_or_none (tag "{" (skip_spaces orig)) name params typ vis orig
    }

/// Build the def's declaration from its parsed params. The implicit
/// clauses stay in `ParseDef.params` (marked) for `lower_parse_def` to turn
/// into leading `binder_binder` Pi binders; only the explicit entries
/// become body lambdas and the lowered `Def.params`.
#[partial]
def def_decl_with_params (body : ParseTerm) (name : Identifier)
    (params : List ParsedParam) (ret : ParseTerm) (vis : Visibility) : ParseDecl :=
    let explicit : List ParsedParam := explicit_params_of params in
    let full_typ : ParseTerm :=
        build_param_pi_chain (parsed_params_as_params explicit) ret in
    def_to_decl (lam_parsed_params explicit body) name full_typ vis
        (parsed_params_as_params params)

#[partial]
def def_body_block_or_none (r : ParseResult Text String) (name : Identifier) (params : List ParsedParam) (typ : ParseTerm) (vis : Visibility) (orig : Text) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => def_body_do (do_stmts rem) name params typ vis,
        fail _ => success orig (def_decl_with_params (pt_hole) name params typ vis)
    }

/// The body is correctly wrapped in one lambda per param via `lam_params`,
/// but the DECLARED type (`typ`, just the bare return-type expression at
/// this point) was previously stored as-is on the `Def`, silently
/// dropping every param's type — e.g. `def add (a b : I64) : I64 := ...`
/// would store type `I64` alone, not `I64 -> I64 -> I64`. Independent of
/// (and predating) the multi-name param parsing fix — this affected every
/// top-level `def` with any explicit params, not just multi-name ones;
/// unreached in practice because nothing exercised a real def's `.typ`
/// field via the self-hosted parser specifically until now. `typecheck`
/// callers need this: `type_check` is handed `Def.typ` as the expected
/// type for `Def.term`, and a lambda-bodied term can only check against
/// a matching Pi-typed expectation.
#[partial]
def def_body_expr (r : ParseResult Text ParseTerm) (name : Identifier) (params : List ParsedParam) (typ : ParseTerm) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem body => success rem (def_decl_with_params body name params typ vis),
        fail e => fail e
    }

#[partial]
def def_body_do (r : ParseResult Text (List DoStmt)) (name : Identifier) (params : List ParsedParam) (typ : ParseTerm) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem stmts => success rem (def_decl_with_params (pt_do stmts) name params typ vis),
        fail e => fail e
    }

// ---------- TypeConstraint parser ----------

#[partial]
def type_constraint_one (input : Text) : ParseResult Text TypeConstraint :=
    type_constraint_one_name (name_path_parser input) input

#[partial]
def type_constraint_one_name (r : ParseResult Text NamePath) (orig : Text) : ParseResult Text TypeConstraint :=
    match r {
        success rem cls =>
            let empty_vars : List Identifier := List.empty in
            type_constraint_vars (take_while_byte is_ident_char_byte (skip_spaces rem)) cls empty_vars rem,
        fail _ => fail (ParseError.custom "expected class name in constraint" orig)
    }

#[partial]
def type_constraint_vars (r : ParseResult Text String) (cls : NamePath) (acc : List Identifier) (orig : Text) : ParseResult Text TypeConstraint :=
    match r {
        success rest ident =>
            if is_empty ident
            then success rest (TypeConstraint.mk cls (list_reverse acc))
            else type_constraint_vars (take_while_byte is_ident_char_byte (skip_spaces rest)) cls (List.cons (Identifier.id ident) acc) orig,
        fail _ => success orig (TypeConstraint.mk cls (list_reverse acc))
    }

#[partial]
def type_constraint_list (input : Text) : ParseResult Text (List TypeConstraint) :=
    separated_by (tag ",") (preceded_by ws0 type_constraint_one) input

// class [constraints] Name params { def method sig, def method sig := default }
//
// A long continuation chain (class_kw -> ... -> class_close below) because
// each grammar choice point needs its own function: optional `[...]`
// constraints before the name, then the class's own type params (either
// bare identifiers or one-or-more parenthesized groups — class_params
// through class_try_more_parens_or_brace), then a brace-delimited list of
// methods where each method is `def name (params) : ret_type [:=
// default_body]` with its own multi-step param-list and optional
// default-value parsing (class_methods/class_methods_single loop over
// entries; class_method_* parses one method's signature + default).

#[partial]
def class_parser (input : Text) : ParseResult Text ParseDecl :=
    match vis_parser input {
        success rem vis => class_vis rem vis,
        fail e => fail e
    }

#[partial]
def class_vis (input : Text) (vis : Visibility) : ParseResult Text ParseDecl :=
    class_kw (tag "class" input) vis

#[partial]
def class_kw (r : ParseResult Text String) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => class_constraints_or_name rem vis,
        fail e => fail e
    }

#[partial]
def class_constraints_or_name (input : Text) (vis : Visibility) : ParseResult Text ParseDecl :=
    class_try_constraints (tag "[" (skip_spaces input)) input vis

#[partial]
def class_try_constraints (r : ParseResult Text String) (orig : Text) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => class_constraints_bracket rem vis,
        fail _ => class_name (dotted_def_name (skip_spaces orig)) vis
    }

/// Parse the actual `[...]` constraint-list content (`type_constraint_list`,
/// same helper `instance`'s own constraint parsing already used) instead
/// of just `take_while`-skipping past it — the previous version consumed
/// the bracket's text but threw it away outright, so e.g. `class [BEq A]
/// Ord A { ... }` silently lost the `BEq A` constraint even though it
/// parsed "successfully". See `class_params`'s doc comment for how the
/// parsed constraints reach `Class.mk`.
#[partial]
def class_constraints_bracket (input : Text) (vis : Visibility) : ParseResult Text ParseDecl :=
    class_constraints_parsed (take_while is_not_bracket input) input vis

#[partial]
def class_constraints_parsed (r : ParseResult Text String) (orig : Text) (vis : Visibility)
    : ParseResult Text ParseDecl :=
    match r {
        success rem _ =>
            class_constraints_then_name
                (type_constraint_list (Input.input_slice (Text.offset rem - Text.offset orig) orig)) rem vis,
        fail _ => fail (ParseError.custom "expected ]" orig)
    }

#[partial]
def class_constraints_then_name (cr : ParseResult Text (List TypeConstraint)) (input : Text) (vis : Visibility) : ParseResult Text ParseDecl :=
    match cr {
        success _ constraints =>
            class_constraints_close_bracket (tag "]" input) constraints vis,
        fail _ =>
            let empty_cs : List TypeConstraint := List.empty in
            class_constraints_close_bracket (tag "]" input) empty_cs vis
    }

#[partial]
def class_constraints_close_bracket (r : ParseResult Text String) (constraints : List TypeConstraint) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ =>
            class_apply_constraints (class_name (dotted_def_name (skip_spaces rem)) vis) constraints,
        fail e => fail (ParseError.custom "expected ] after class constraint" (parse_error_remaining e))
    }

/// Patch the real constraints onto the fully-parsed `Class` — see
/// `class_params`'s doc comment for why this is done after the fact.
#[partial]
def class_apply_constraints (dr : ParseResult Text ParseDecl) (constraints : List TypeConstraint)
    : ParseResult Text ParseDecl :=
    match dr {
        success rem decl =>
            match decl.kind {
                class_d cls =>
                    match cls {
                        ParseClass.mk name params _ methods vis sort determined =>
                            success rem (pd_class_d (ParseClass.mk name params constraints methods vis sort determined))
                    },
                _ => success rem decl
            },
        fail e => fail e
    }

#[partial]
def class_name (r : ParseResult Text String) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem name =>
            let no_determined : List ParseParam := List.empty in
            class_heads rem (Identifier.id name) no_determined vis,
        fail e => fail e
    }

/// Zero or more `{...}` groups after the class name. `{u : Universe}` and
/// `{u}` are level binders, parsed and dropped: `u` becomes a level binder
/// only because a `Sort u` in the surviving params mentions it
/// (`free_level_vars`), the same rule `def_implicit_close` documents. Any
/// other `{S : T}` is an instance-determined variable (`Class.determined`).
#[partial]
def class_heads (input : Text) (name : Identifier)
    (det : List ParseParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    class_head_open (tag "{" (skip_spaces input)) input name det vis

#[partial]
def class_head_open (r : ParseResult Text String) (orig : Text) (name : Identifier)
    (det : List ParseParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => class_head_name (identifier (skip_spaces rem)) orig name det vis,
        fail _ => class_heads_done orig name det vis
    }

#[partial]
def class_head_name (r : ParseResult Text String) (orig : Text) (name : Identifier)
    (det : List ParseParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem var => class_head_colon (tag ":" (skip_spaces rem)) rem (Identifier.id var) orig name det vis,
        fail _ => class_heads_done orig name det vis
    }

#[partial]
def class_head_colon (r : ParseResult Text String) (rem : Text) (var : Identifier) (orig : Text) (name : Identifier)
    (det : List ParseParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem2 _ => class_head_kind (tag_keyword "Universe" (skip_spaces rem2)) rem2 var orig name det vis,
        fail _ => class_head_close (tag "}" (skip_spaces rem)) orig name det vis
    }

#[partial]
def class_head_kind (r : ParseResult Text String) (after_colon : Text) (var : Identifier) (orig : Text) (name : Identifier)
    (det : List ParseParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => class_head_close (tag "}" (skip_spaces rem)) orig name det vis,
        fail _ => class_head_type (type_expression (skip_spaces after_colon)) var name det vis
    }

#[partial]
def class_head_type (r : ParseResult Text ParseTerm) (var : Identifier) (name : Identifier)
    (det : List ParseParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem typ =>
            let det2 : List ParseParam := List.cons (parse_param_many var typ) det in
            class_head_close_determined (tag "}" (skip_spaces rem)) name det2 vis,
        fail e => fail e
    }

/// A determined binder is new syntax with no legacy shape to fall back to:
/// a missing `}` is an error, not a retry.
#[partial]
def class_head_close_determined (r : ParseResult Text String) (name : Identifier)
    (det : List ParseParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => class_heads (skip_spaces rem) name det vis,
        fail e => fail (ParseError.custom "expected } after a class head binder" (parse_error_remaining e))
    }

#[partial]
def class_head_close (r : ParseResult Text String) (orig : Text) (name : Identifier)
    (det : List ParseParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => class_heads (skip_spaces rem) name det vis,
        fail _ => class_heads_done orig name det vis
    }

#[partial]
def class_heads_done (input : Text) (name : Identifier)
    (det : List ParseParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    let empty_params : List ParseParam := List.empty in
    class_apply_determined (class_params input name empty_params vis) (list_reverse det)

/// Patch the head's `{S : T}` binders onto the finished `ParseClass`, the
/// same patch-afterward pattern as `class_apply_params`.
#[partial]
def class_apply_determined (dr : ParseResult Text ParseDecl) (det : List ParseParam) : ParseResult Text ParseDecl :=
    match dr {
        success rem decl =>
            match decl.kind {
                class_d cls =>
                    match cls {
                        ParseClass.mk name params constraints methods vis sort _ =>
                            success rem (pd_class_d (ParseClass.mk name params constraints methods vis sort det))
                    },
                _ => success rem decl
            },
        fail e => fail e
    }

/// Class-level params, same shape as `type_params_loop` (which fixed this
/// exact bug for `type`/inductive params): bare identifiers (`class Map M
/// { ... }`) become implicit `Type`-kinded params, `(name : Type-expr)`
/// groups are parsed via `type_expression` — NOT the naive
/// `take_while is_not_close_paren` the previous version used, which broke
/// on any nested paren in the type (`class Map (M: (K : Type) -> (V :
/// Type) -> Type) { ... }`, `std/map.mo`'s very first decl, stopped at
/// the first `)` instead of the matching one). Both params AND
/// constraints are captured for real now — `class_close` still builds
/// the `Class` with placeholder empty lists, patched in afterward by
/// `class_apply_params`/`class_apply_constraints` once the whole
/// method-parsing subtree (which doesn't need either) has run, rather
/// than threading two more accumulators through all ~30 method-parsing
/// functions down to `class_close` (same "patch afterward" pattern
/// `instance_parser` already uses for `vis`/constraints/implicit params).
#[partial]
def class_params (input : Text) (name : Identifier) (params : List ParseParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    class_params_try_bare (identifier (skip_spaces input)) input name params vis

#[partial]
def class_params_try_bare (r : ParseResult Text String) (orig : Text) (name : Identifier) (params : List ParseParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem next =>
            class_params rem name (List.cons (parse_param_many (Identifier.id next) (pt_sort (SortLevel.concrete 1))) params) vis,
        fail _ => class_params_try_paren (tag "(" (skip_spaces orig)) orig name params vis
    }

#[partial]
def class_params_try_paren (r : ParseResult Text String) (orig : Text) (name : Identifier) (params : List ParseParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => class_params_paren_name (identifier (skip_spaces rem)) name params vis,
        fail _ =>
            let rev : List ParseParam := list_reverse params in
            class_apply_params (class_try_kind (tag ":" (skip_spaces orig)) orig name vis) rev
    }

/// An optional result sort after a class's params — the `: Sort (max 1 u)`
/// in `class Inhabited {u : Universe} (a : Sort u) : Sort (max 1 u)`.
///
/// Captured into `ParseClass.sort` (then `Class.sort`) and checked by
/// `check_class_with_scope`: the declared kind must be a sort. `None` (no
/// clause) is the common case and defaults to `Sort 1`.
#[partial]
def class_try_kind (r : ParseResult Text String) (orig : Text) (name : Identifier) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => class_kind_expr (type_expression (skip_spaces rem)) orig name vis,
        fail _ => class_brace (tag "{" (skip_spaces orig)) name vis
    }

#[partial]
def class_kind_expr (r : ParseResult Text ParseTerm) (orig : Text) (name : Identifier) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem kind => class_apply_sort (class_brace (tag "{" (skip_spaces rem)) name vis) (Option.some kind),
        fail e => fail e
    }

/// Patch the parsed result sort onto the finished `ParseClass`, the same
/// patch-after-the-method-subtree pattern as `class_apply_params`/
/// `class_apply_constraints`.
#[partial]
def class_apply_sort (dr : ParseResult Text ParseDecl) (sort : Option ParseTerm) : ParseResult Text ParseDecl :=
    match dr {
        success rem decl =>
            match decl.kind {
                class_d cls =>
                    match cls {
                        ParseClass.mk name params constraints methods vis _ determined =>
                            success rem (pd_class_d (ParseClass.mk name params constraints methods vis sort determined))
                    },
                _ => success rem decl
            },
        fail e => fail e
    }

#[partial]
def class_params_paren_name (r : ParseResult Text String) (name : Identifier) (params : List ParseParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem pname => class_params_paren_colon (tag ":" (skip_spaces rem)) pname name params vis,
        fail e => fail e
    }

#[partial]
def class_params_paren_colon (r : ParseResult Text String) (pname : String) (name : Identifier) (params : List ParseParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ =>
            class_params_paren_type (type_expression rem) pname name params vis,
        fail e => fail e
    }

#[partial]
def class_params_paren_type (r : ParseResult Text ParseTerm) (pname : String) (name : Identifier) (params : List ParseParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem typ => class_params_paren_default (tag ":=" (skip_spaces rem)) rem pname typ name params vis,
        fail e => fail e
    }

/// An optional `:= default` after a paren param's type — real usage:
/// `init/prelude.mo`'s `class FromListLiteral (L : Type -> Type := List)`.
/// Mirrors `struct_field_default`/`struct_field_default_val`'s shape.
#[partial]
def class_params_paren_default (r : ParseResult Text String) (orig : Text) (pname : String) (typ : ParseTerm) (name : Identifier) (params : List ParseParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ =>
            class_params_paren_default_val (expression (skip_docstrings (skip_spaces rem))) pname typ name params vis,
        fail _ =>
            let none : Option ParseTerm := Option.none in
            class_params_paren_close (tag ")" (skip_spaces orig)) (ParseParam.mk (Identifier.id pname) typ Multiplicity.many none List.empty) name params vis
    }

#[partial]
def class_params_paren_default_val (r : ParseResult Text ParseTerm) (pname : String) (typ : ParseTerm) (name : Identifier) (params : List ParseParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem defval =>
            let some_val : Option ParseTerm := Option.some defval in
            class_params_paren_close (tag ")" (skip_spaces rem)) (ParseParam.mk (Identifier.id pname) typ Multiplicity.many some_val List.empty) name params vis,
        fail e => fail e
    }

#[partial]
def class_params_paren_close (r : ParseResult Text String) (p : ParseParam) (name : Identifier) (params : List ParseParam) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => class_params rem name (List.cons p params) vis,
        fail e => fail e
    }

/// Patch the real params onto the fully-parsed `Class` — see
/// `class_params`'s doc comment for why this is done after the fact
/// rather than threaded through the method-parsing subtree.
#[partial]
def class_apply_params (dr : ParseResult Text ParseDecl) (params : List ParseParam) : ParseResult Text ParseDecl :=
    match dr {
        success rem decl =>
            match decl.kind {
                class_d cls =>
                    match cls {
                        ParseClass.mk name _ constraints methods vis sort determined =>
                            success rem (pd_class_d (ParseClass.mk name params constraints methods vis sort determined))
                    },
                _ => success rem decl
            },
        fail e => fail e
    }

#[partial]
def class_brace (r : ParseResult Text String) (name : Identifier) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ =>
            let empty_methods : List ParseClassDef := List.empty in
            class_methods rem name empty_methods vis,
        fail e => fail e
    }

#[partial]
def class_methods (input : Text) (name : Identifier) (methods : List ParseClassDef) (vis : Visibility) : ParseResult Text ParseDecl :=
    class_try_close_or_method (tag "def" (skip_docstrings (skip_spaces input))) (skip_docstrings (skip_spaces input)) name methods vis

#[partial]
def class_try_close_or_method (r : ParseResult Text String) (orig : Text) (name : Identifier) (methods : List ParseClassDef) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => class_methods_single rem name methods vis,
        fail _ => class_close (tag "}" (skip_spaces orig)) name methods vis
    }

#[partial]
def class_methods_single (input : Text) (name : Identifier) (methods : List ParseClassDef) (vis : Visibility) : ParseResult Text ParseDecl :=
    class_method_name (identifier (skip_spaces input)) name methods vis

#[partial]
def class_method_name (r : ParseResult Text String) (name : Identifier) (methods : List ParseClassDef) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem mname => class_method_try_own_constraint rem (Identifier.id mname) name methods vis,
        fail e => fail e
    }

/// Skip an optional `[Constraint1, Constraint2]`-shaped per-method
/// constraint list right after a class method's own name and before its
/// `{implicit}`/`(explicit)` params (e.g. `init/foldable.mo`'s `def
/// traverse [Applicative F] {A B : Type} (f : A -> F B) (t : T A) : F (T
/// B)`) -- same "accept the syntax, discard the content" simplification
/// `class_method_try_implicit`'s own `{...}` skip just below already
/// makes for implicit params: a class method's own ABSTRACT signature
/// doesn't need to encode this constraint (a real instance's own method
/// body independently supplies whatever dictionary it actually calls).
/// Without this, `class_method_colon_or_sig` (previously entered
/// directly from here) probed straight for `{`/`(`, so a method
/// signature with a `[...]` constraint before its params failed
/// outright, failing the whole method, the whole enclosing class, and
/// (via `decls_try`'s own "any failure silently truncates the rest of
/// the file" leniency) silently dropping every declaration after it --
/// the second half of `init/foldable.mo`'s own silent-truncation bug
/// the new `load_module_decls_at` EOF check surfaced (see
/// `class_method_try_implicit`'s doc comment for the first half, the
/// same method's missing `{A B : Type}` support -- both gaps sit on
/// this exact one method signature, constraint first, implicit params
/// second).
#[partial]
def class_method_try_own_constraint (input : Text) (mname : Identifier) (name : Identifier) (methods : List ParseClassDef) (vis : Visibility) : ParseResult Text ParseDecl :=
    class_method_try_own_constraint_bracket (tag "[" (skip_spaces input)) input mname name methods vis

#[partial]
def class_method_try_own_constraint_bracket (r : ParseResult Text String) (orig : Text) (mname : Identifier) (name : Identifier) (methods : List ParseClassDef) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => class_method_own_constraint_skip (take_while is_not_bracket rem) rem mname name methods vis,
        fail _ => class_method_colon_or_sig orig mname name methods vis,
    }

#[partial]
def class_method_own_constraint_skip (r : ParseResult Text String) (rem : Text) (mname : Identifier) (name : Identifier) (methods : List ParseClassDef) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success after_bracket _ => class_method_own_constraint_close (tag "]" (skip_spaces after_bracket)) after_bracket mname name methods vis,
        fail _ => class_method_colon_or_sig rem mname name methods vis,
    }

#[partial]
def class_method_own_constraint_close (r : ParseResult Text String) (after_bracket : Text) (mname : Identifier) (name : Identifier) (methods : List ParseClassDef) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => class_method_colon_or_sig rem mname name methods vis,
        fail _ => class_method_colon_or_sig after_bracket mname name methods vis,
    }

#[partial]
def class_method_colon_or_sig (input : Text) (mname : Identifier) (name : Identifier) (methods : List ParseClassDef) (vis : Visibility) : ParseResult Text ParseDecl :=
    class_method_try_implicit (tag "{" (skip_spaces input)) input mname name methods vis

/// Parse an optional `{A B : Type}`-shaped implicit-param clause before
/// a class method's own explicit `(...)` params (e.g. `init/foldable.mo`'s
/// `class [Foldable T] Traversable (T : Type -> Type) { def traverse {A
/// B : Type} (f : A -> F B) (t : T A) : F (T B) }`) -- previously
/// unsupported at all: `class_method_colon_or_sig` went straight to
/// probing for `(`, so a method signature starting with `{` failed
/// outright, failing the WHOLE enclosing class and (via `decls_try`'s
/// own "any failure silently truncates the rest of the file" leniency)
/// silently dropping every declaration after it -- confirmed live via
/// `load_module_decls_at`'s EOF check: `init/foldable.mo` was silently
/// truncating right here. The clause is parsed STRICTLY (`id+ : type`,
/// mirroring the Rust reference's `implicit_param`) and its content
/// discarded -- a class method's own ABSTRACT signature doesn't need to
/// encode these (an INSTANCE method's own real body independently
/// declares its own generic context). This used to skip the clause's
/// content with `take_while is_not_close_curly`, which accepted any
/// text up to `}` -- including a `!`/`?`/`%` multiplicity prefix, which
/// the prefix-removal grammar must reject.
#[partial]
def class_method_try_implicit (r : ParseResult Text String) (orig : Text) (mname : Identifier) (name : Identifier) (methods : List ParseClassDef) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => class_method_implicit_name (identifier (skip_spaces rem)) rem mname name methods vis,
        fail _ => class_method_params_try (tag "(" (skip_spaces orig)) orig mname name methods List.empty List.empty vis,
    }

/// After the first name in the clause, try more space-separated names
/// sharing one type (`{A B : Type}`), same shape as
/// `def_implicit_more_names`.
#[partial]
def class_method_implicit_name (r : ParseResult Text String) (brace_rem : Text) (mname : Identifier) (name : Identifier) (methods : List ParseClassDef) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem2 _ => class_method_implicit_name (identifier (skip_spaces rem2)) rem2 mname name methods vis,
        fail _ => class_method_implicit_colon (tag ":" (skip_spaces brace_rem)) brace_rem mname name methods vis
    }

#[partial]
def class_method_implicit_colon (r : ParseResult Text String) (brace_rem : Text) (mname : Identifier) (name : Identifier) (methods : List ParseClassDef) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem2 _ => class_method_implicit_type (type_expression rem2) brace_rem mname name methods vis,
        fail e => fail e
    }

#[partial]
def class_method_implicit_type (r : ParseResult Text ParseTerm) (brace_rem : Text) (mname : Identifier) (name : Identifier) (methods : List ParseClassDef) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem2 _ => class_method_implicit_close (tag "}" (skip_spaces rem2)) rem2 mname name methods vis,
        fail e => fail e
    }

#[partial]
def class_method_implicit_close (r : ParseResult Text String) (after_bracket : Text) (mname : Identifier) (name : Identifier) (methods : List ParseClassDef) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => class_method_params_try (tag "(" (skip_spaces rem)) rem mname name methods List.empty List.empty vis,
        fail _ => class_method_params_try (tag "(" (skip_spaces after_bracket)) after_bracket mname name methods List.empty List.empty vis,
    }

/// `param_names` runs parallel to `param_types` (same order) so a `:=` default
/// can be lambda-wrapped over the real param names. An unnamed param pushes
/// the empty identifier, as the host's `cons_param` does.
#[partial]
def class_method_params_try (r : ParseResult Text String) (orig : Text) (mname : Identifier) (name : Identifier) (methods : List ParseClassDef) (param_types : List ParseTerm) (param_names : List Identifier) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => class_method_param_loop rem mname name methods param_types param_names vis,
        fail _ => class_method_ret_type (tag ":" (skip_spaces orig)) mname name methods vis
    }

#[partial]
def class_method_param_loop (input : Text) (mname : Identifier) (name : Identifier) (methods : List ParseClassDef) (param_types : List ParseTerm) (param_names : List Identifier) (vis : Visibility) : ParseResult Text ParseDecl :=
    class_method_one_param (identifier (skip_spaces input)) input mname name methods param_types param_names vis

/// `group_start` is the position right after the group's `(`, before any
/// name has been consumed — kept around so that if this turns out to be
/// an unnamed/positional field (`(L A)`, e.g. `FromListLiteral.cons`'s
/// second param in init/prelude.mo) rather than `name(s) : Type`, the
/// whole group can be re-parsed from scratch as one bare type expression.
#[partial]
def class_method_one_param (r : ParseResult Text String) (orig : Text) (mname : Identifier) (name : Identifier) (methods : List ParseClassDef) (param_types : List ParseTerm) (param_names : List Identifier) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem pname => class_method_more_names rem mname name methods param_types param_names (List.cons (Identifier.id pname) List.empty) 1 orig vis,
        fail _ => class_method_unnamed_param orig mname name methods param_types param_names vis
    }

/// After the first name in a `(...)` param group, try MORE space-separated
/// names sharing one type (`(a b : A)`). `group_names` holds this group's names
/// (most-recent-first); `class_method_param_type` folds them onto `param_names`.
#[partial]
def class_method_more_names (input : Text) (mname : Identifier) (name : Identifier) (methods : List ParseClassDef) (param_types : List ParseTerm) (param_names : List Identifier) (group_names : List Identifier) (count : I64) (group_start : Text) (vis : Visibility) : ParseResult Text ParseDecl :=
    class_method_more_names_try (identifier (skip_spaces input)) input mname name methods param_types param_names group_names count group_start vis

#[partial]
def class_method_more_names_try (r : ParseResult Text String) (orig : Text) (mname : Identifier) (name : Identifier) (methods : List ParseClassDef) (param_types : List ParseTerm) (param_names : List Identifier) (group_names : List Identifier) (count : I64) (group_start : Text) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem pname => class_method_more_names rem mname name methods param_types param_names (List.cons (Identifier.id pname) group_names) (count + 1) group_start vis,
        fail _ => class_method_param_colon_or_unnamed (tag ":" (skip_spaces orig)) mname name methods param_types param_names group_names count group_start vis
    }

/// No `:` follows the names: re-parse from `group_start` as one bare type,
/// e.g. `(L A)` is an application, not two names.
#[partial]
def class_method_param_colon_or_unnamed (r : ParseResult Text String) (mname : Identifier) (name : Identifier) (methods : List ParseClassDef) (param_types : List ParseTerm) (param_names : List Identifier) (group_names : List Identifier) (count : I64) (group_start : Text) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ =>
            class_method_param_type (type_expression rem) mname name methods param_types param_names group_names count vis,
        fail _ => class_method_unnamed_param group_start mname name methods param_types param_names vis
    }

/// Parse a group as one bare type; its name is the empty-identifier placeholder.
#[partial]
def class_method_unnamed_param (input : Text) (mname : Identifier) (name : Identifier) (methods : List ParseClassDef) (param_types : List ParseTerm) (param_names : List Identifier) (vis : Visibility) : ParseResult Text ParseDecl :=
    class_method_param_type (type_expression input) mname name methods param_types param_names (List.cons (Identifier.id "") List.empty) 1 vis

#[partial]
def class_method_param_type (r : ParseResult Text ParseTerm) (mname : Identifier) (name : Identifier) (methods : List ParseClassDef) (param_types : List ParseTerm) (param_names : List Identifier) (group_names : List Identifier) (count : I64) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem typ => class_method_close_or_next rem mname name methods (push_n_terms typ count param_types) (push_ids group_names param_names) vis,
        fail e => fail e
    }

/// Cons `n` copies of `typ` onto `acc` — one per shared-type param name in
/// a `(a b c : Type)` group.
#[partial]
def push_n_terms (typ : ParseTerm) (n : I64) (acc : List ParseTerm) : List ParseTerm :=
    if I64.gt n 0 then push_n_terms typ (n - 1) (List.cons typ acc) else acc

/// `ids ++ acc`; both are most-recent-first, like `param_types`.
#[partial]
def push_ids (ids : List Identifier) (acc : List Identifier) : List Identifier :=
    match ids {
        List.empty => acc,
        List.cons hd rest => List.cons hd (push_ids rest acc),
    }

#[partial]
def class_method_close_or_next (input : Text) (mname : Identifier) (name : Identifier) (methods : List ParseClassDef) (param_types : List ParseTerm) (param_names : List Identifier) (vis : Visibility) : ParseResult Text ParseDecl :=
    class_method_try_close_param (tag ")" (skip_spaces input)) input mname name methods param_types param_names vis

#[partial]
def class_method_try_close_param (r : ParseResult Text String) (orig : Text) (mname : Identifier) (name : Identifier) (methods : List ParseClassDef) (param_types : List ParseTerm) (param_names : List Identifier) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => class_method_ret_or_more rem mname name methods param_types param_names vis,
        fail _ => class_method_next_param (tag "(" (skip_spaces orig)) orig mname name methods param_types param_names vis
    }

#[partial]
def class_method_ret_or_more (input : Text) (mname : Identifier) (name : Identifier) (methods : List ParseClassDef) (param_types : List ParseTerm) (param_names : List Identifier) (vis : Visibility) : ParseResult Text ParseDecl :=
    class_method_try_ret_type (tag ":" (skip_spaces input)) input mname name methods param_types param_names vis

#[partial]
def class_method_try_ret_type (r : ParseResult Text String) (orig : Text) (mname : Identifier) (name : Identifier) (methods : List ParseClassDef) (param_types : List ParseTerm) (param_names : List Identifier) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ =>
            class_method_ret_type_val (type_expression rem) mname name methods param_types param_names vis,
        fail _ => class_method_next_param (tag "(" (skip_spaces orig)) orig mname name methods param_types param_names vis
    }

/// Combine every explicit param's type (parsed via `(...)` groups) with
/// the trailing return type into a real Pi chain `T1 -> T2 -> ... -> Ret`.
/// Previously the param types parsed inside `(...)` groups were parsed
/// then thrown away entirely (`class_method_param_type`'s old body
/// discarded its own `Term` via `success rem _ => ...`), and the method's
/// stored type was just the bare trailing return type — e.g.
/// `def map (f: A -> B) : (F A) -> F B` would store type `(F A) -> F B`,
/// silently dropping `(f: A -> B) ->` — a correctness bug independent of,
/// and worse than, the multi-name parsing failure this fix also covers.
#[partial]
def class_method_ret_type_val (r : ParseResult Text ParseTerm) (mname : Identifier) (name : Identifier) (methods : List ParseClassDef) (param_types : List ParseTerm) (param_names : List Identifier) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem ret_typ => class_method_default_or_done rem mname (build_named_pi_chain param_types param_names ret_typ) param_names name methods vis,
        fail e => fail e
    }

/// Fold accumulated param types (most-recent-first / reverse declaration
/// order, same invariant `def`'s own `List Param` follows) with the
/// return type into a non-dependent Pi chain with anonymous binders.
/// `build_named_pi_chain` below is the class-method form, which names them.
#[partial]
def build_pi_chain (param_types : List ParseTerm) (ret : ParseTerm) : ParseTerm := match param_types {
    List.empty => ret,
    List.cons t rest => build_pi_chain rest (pt_pi Option.none t ret),
}

/// `build_pi_chain` with each binder named after its parameter (`""` for an
/// unnamed `(W A)` stays anonymous). Without the names, a dependent method
/// signature (`(m : M A) -> Path (M A) m m`) left `m` a free name, which the
/// signature check bound as a type variable at `Sort 0` (ISSUE-12). Both lists
/// are most-recent-first and the same length (`push_ids`/`push_n_terms`).
#[partial]
def build_named_pi_chain (param_types : List ParseTerm) (param_names : List Identifier) (ret : ParseTerm) : ParseTerm :=
    match param_types {
        List.empty => ret,
        List.cons t rest =>
            match param_names {
                List.empty => build_pi_chain param_types ret,
                List.cons n names =>
                    let binder : Option Identifier := if String.beq (match n { Identifier.id s => s }) "" then Option.none else Option.some n in
                    build_named_pi_chain rest names (pt_pi binder t ret),
            },
    }

#[partial]
def class_method_next_param (r : ParseResult Text String) (orig : Text) (mname : Identifier) (name : Identifier) (methods : List ParseClassDef) (param_types : List ParseTerm) (param_names : List Identifier) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => class_method_param_loop rem mname name methods param_types param_names vis,
        fail _ => fail (ParseError.custom "expected ) or another parameter" orig)
    }

#[partial]
def class_method_ret_type (r : ParseResult Text String) (mname : Identifier) (name : Identifier) (methods : List ParseClassDef) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ =>
            class_method_sig_type (type_expression rem) mname name methods vis,
        fail e => fail (ParseError.custom "expected : return type" (parse_error_remaining e))
    }

#[partial]
def class_method_sig_type (r : ParseResult Text ParseTerm) (mname : Identifier) (name : Identifier) (methods : List ParseClassDef) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem typ => class_method_default_or_done rem mname typ List.empty name methods vis,
        fail e => fail e
    }

#[partial]
def class_method_default_or_done (input : Text) (mname : Identifier) (typ : ParseTerm) (param_names : List Identifier) (name : Identifier) (methods : List ParseClassDef) (vis : Visibility) : ParseResult Text ParseDecl :=
    class_method_try_default (tag ":=" (skip_spaces input)) input mname typ param_names name methods vis

/// A method param as a `ParseParam`: no multiplicity, default or attrs.
def class_method_lam_param (pname : Identifier) (typ : ParseTerm) : ParseParam :=
    ParseParam.mk pname typ Multiplicity.many Option.none List.empty

/// Pair declaration-order `param_names` with `typ`'s leading Pi domains.
#[partial]
def class_method_lam_params_of (param_names : List Identifier) (typ : ParseTerm) : List ParseParam :=
    match param_names {
        List.empty => List.empty,
        List.cons pname rest =>
            match typ.kind {
                ParseTermKind.pi _b dom ret =>
                    List.cons (class_method_lam_param pname dom) (class_method_lam_params_of rest ret),
                _ => List.empty,
            },
    }

#[partial]
def class_method_try_default (r : ParseResult Text String) (orig : Text) (mname : Identifier) (typ : ParseTerm) (param_names : List Identifier) (name : Identifier) (methods : List ParseClassDef) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ =>
            class_method_default_val (expression (skip_docstrings (skip_spaces rem))) orig mname typ param_names name methods vis,
        fail _ =>
            let none_val : Option ParseTerm := Option.none in
            class_methods orig name (List.cons (ParseClassDef.mk mname typ none_val) methods) vis
    }

/// Lambda-wrap the default over the method's own param names, as an ordinary
/// `def` body is; `lam_params` reverses, so pass declaration order.
#[partial]
def class_method_default_val (r : ParseResult Text ParseTerm) (orig : Text) (mname : Identifier) (typ : ParseTerm) (param_names : List Identifier) (name : Identifier) (methods : List ParseClassDef) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem defval =>
            let wrapped : ParseTerm := lam_params (class_method_lam_params_of (list_reverse param_names) typ) defval in
            let some_val : Option ParseTerm := Option.some wrapped in
            class_methods rem name (List.cons (ParseClassDef.mk mname typ some_val) methods) vis,
        fail e => fail e
    }

#[partial]
def class_close (r : ParseResult Text String) (name : Identifier) (methods : List ParseClassDef) (vis : Visibility) : ParseResult Text ParseDecl :=
    match r {
        success rem _ =>
            let rev_methods : List ParseClassDef := list_reverse methods in
            let empty_params : List ParseParam := List.empty in
            let empty_constraints : List TypeConstraint := List.empty in
            // Placeholders — class_apply_params/class_apply_constraints
            // patch the real values in afterward (see class_params's doc
            // comment; same pattern instance_close uses for vis).
            success rem (pd_class_d (ParseClass.mk name empty_params empty_constraints rev_methods vis Option.none List.empty)),
        fail e => fail e
    }

// instance [constraints] Class args { def method := body }
//
// Same shape as class_parser above: optional `[...]` constraints, the
// class name, zero-or-more argument terms (instance_args_or_brace loop),
// then a brace-delimited list of `def name (params) := body` method
// implementations (instance_methods loop; instance_method_* parses one
// method).

/// Unlike `class`, `vis` is patched onto the already-built `Instance`
/// afterward (mirroring `instance_set_constraints` just below, which does
/// the same for `[...]` constraints) rather than threaded through the
/// whole method-parsing recursion — `instance_close` itself doesn't need
/// to know the real value, sidestepping adding a parameter to every
/// function in `instance_methods`' loop.
#[partial]
def instance_parser (input : Text) : ParseResult Text ParseDecl :=
    match vis_parser input {
        success rem vis => instance_apply_vis (instance_kw (tag "instance" rem)) vis,
        fail e => fail e
    }

#[partial]
def instance_apply_vis (dr : ParseResult Text ParseDecl) (vis : Visibility) : ParseResult Text ParseDecl :=
    match dr {
        success rem decl =>
            match decl.kind {
                instance_d inst =>
                    match inst {
                        ParseInstance.mk name cls constraints args _ implicit_params defs =>
                            success rem (pd_instance_d (ParseInstance.mk name cls constraints args vis implicit_params defs))
                    },
                _ => success rem decl
            },
        fail e => fail e
    }

#[partial]
def instance_kw (r : ParseResult Text String) : ParseResult Text ParseDecl :=
    match r {
        success rem _ =>
            let empty : List ParseParam := List.empty in
            instance_implicit_params_loop (skip_spaces rem) empty,
        fail e => fail e
    }

/// Parse zero or more `{name : Type}` implicit-binder clauses right after
/// the `instance` keyword (e.g. `instance {A : Type} Show A { ... }`),
/// mirroring the Rust reference's `implicit_params` (`fold_many0` over
/// `implicit_param`). Unlike `def`'s implicit params (`def_implicit_param`,
/// which deliberately discards its clause's content since `elaborate_def`
/// auto-generalizes free type vars anyway), these ARE captured for real:
/// `Instance.implicit_params` is load-bearing for instance resolution on
/// the Rust side (substitution-based matching against a lookup key's
/// args — see `Instance.params` in rust/core/src/term.rs), so there's no
/// auto-generalization step to fall back on here.
#[partial]
def instance_implicit_params_loop (input : Text) (params : List ParseParam) : ParseResult Text ParseDecl :=
    instance_implicit_try (tag "{" input) input params

#[partial]
def instance_implicit_try (r : ParseResult Text String) (orig : Text) (params : List ParseParam)
    : ParseResult Text ParseDecl :=
    match r {
        success rem _ => instance_implicit_param (identifier (skip_spaces rem)) rem params,
        fail _ =>
            let rev : List ParseParam := list_reverse params in
            instance_apply_params (instance_try_constraints (tag "[" (skip_spaces orig)) orig) rev
    }

#[partial]
def instance_implicit_param (r : ParseResult Text String) (brace_rem : Text) (params : List ParseParam) : ParseResult Text ParseDecl :=
    match r {
        success rem2 name => instance_implicit_more_names rem2 brace_rem (List.cons (Identifier.id name) List.empty) params,
        fail e => fail e
    }

/// After the first name in a `{...}` clause, try more space-separated
/// names sharing one type (`{K V : Type}`), same shape as
/// `def_explicit_more_names`.
#[partial]
def instance_implicit_more_names (input : Text) (brace_rem : Text) (names : List Identifier) (params : List ParseParam) : ParseResult Text ParseDecl :=
    instance_implicit_more_names_try (identifier (skip_spaces input)) input brace_rem names params

#[partial]
def instance_implicit_more_names_try (r : ParseResult Text String) (orig : Text) (brace_rem : Text) (names : List Identifier) (params : List ParseParam) : ParseResult Text ParseDecl :=
    match r {
        success rem2 name => instance_implicit_more_names rem2 brace_rem (List.cons (Identifier.id name) names) params,
        fail _ => instance_implicit_colon (tag ":" (skip_spaces orig)) names params
    }

#[partial]
def instance_implicit_colon (r : ParseResult Text String) (names : List Identifier) (params : List ParseParam) : ParseResult Text ParseDecl :=
    match r {
        success rem2 _ =>
            instance_implicit_type (type_expression rem2) names params,
        fail e => fail e
    }

#[partial]
def instance_implicit_type (r : ParseResult Text ParseTerm) (names : List Identifier) (params : List ParseParam) : ParseResult Text ParseDecl :=
    match r {
        success rem2 typ => instance_implicit_close (tag "}" rem2) names typ params,
        fail e => fail e
    }

/// Closes a `{name : type}` clause and loops back for another one (the
/// Rust reference's `fold_many0`) — unlike `def_implicit_close`, this
/// keeps what it parsed: builds one real `Param` per name via the shared
/// `params_for_names` helper and folds it into the accumulator before
/// retrying.
#[partial]
def instance_implicit_close (r : ParseResult Text String) (names : List Identifier) (typ : ParseTerm) (params : List ParseParam) : ParseResult Text ParseDecl :=
    match r {
        success rem2 _ =>
            instance_implicit_params_loop (skip_spaces rem2) (params_for_names (list_reverse names) typ params),
        fail e => fail e
    }

/// Patch the collected implicit params onto the fully-parsed `Instance`,
/// same "parse with a placeholder, patch the real value in afterward"
/// pattern already used for `vis` (`instance_apply_vis`) and constraints
/// (`instance_set_constraints`) — cheaper than threading `params` through
/// every function from here down to `instance_close`.
#[partial]
def instance_apply_params (dr : ParseResult Text ParseDecl) (params : List ParseParam) : ParseResult Text ParseDecl :=
    match dr {
        success rem decl =>
            match decl.kind {
                instance_d inst =>
                    match inst {
                        ParseInstance.mk name cls constraints args vis _ defs =>
                            success rem (pd_instance_d (ParseInstance.mk name cls constraints args vis params defs))
                    },
                _ => success rem decl
            },
        fail e => fail e
    }

/// Try to parse a named instance prefix `Name :` before the class name.
/// Returns the instance name (or `Identifier.id "_"` if unnamed) and the
/// remaining input to parse the class name from.
///
/// The name is a DOTTED path, matching the Rust host's `def_name`
/// (`alt((name_path_expression, map(name, NamePath::single)))`): the host
/// accepts `instance My.Greet : Greet I64` and this parser used to stop
/// at the first dot and reject the decl outright ("did not fully
/// parse"). The name is stored as the JOINED string `"My.Greet"`, which
/// is exactly how the one consumer that reads it renders a `NamePath` --
/// `qualified_def_name_str` (`codegen/qualify.mo`) calls
/// `bare_npath (show_identifier insname)`, whose dotted spelling is the
/// same string -- so the dictionary symbol is identical either way.
/// `Identifier.id "_"` remains the anonymous sentinel for the unnamed
/// form.
///
/// The ambiguity this introduces is resolved the way the host resolves
/// it, and the corpus depends on it: a dotted run NOT followed by `:` is
/// no name at all but the start of a dotted CLASS name --
/// `instance Json.Serializer Bool`, eight sites in `lang/src/json.mo` --
/// so the fallback re-parses from `input` unchanged.
def instance_try_named (input : Text) : Pair Identifier Text :=
    match dotted_identifier (skip_spaces input) {
        success after_name ids =>
            match tag ":" (skip_spaces after_name) {
                success after_colon _ => Pair.pair (Identifier.id (join_dotted_identifiers ids)) after_colon,
                fail _ => Pair.pair (Identifier.id "_") input
            },
        fail _ => Pair.pair (Identifier.id "_") input
    }

/// Patch the instance name onto a fully-parsed `ParseInstance`, same
/// "parse with placeholder, patch later" pattern as `instance_apply_vis`.
#[partial]
def instance_apply_name (dr : ParseResult Text ParseDecl) (name : Identifier) : ParseResult Text ParseDecl :=
    match dr {
        success rem decl =>
            match decl.kind {
                instance_d inst =>
                    match inst {
                        ParseInstance.mk _ cls constraints args vis implicit_params defs =>
                            success rem (pd_instance_d (ParseInstance.mk name cls constraints args vis implicit_params defs))
                    },
                _ => success rem decl
            },
        fail e => fail e
    }

#[partial]
def instance_try_constraints (r : ParseResult Text String) (orig : Text) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => instance_parse_bracket rem,
        fail _ => instance_name_with_named (skip_spaces orig)
    }

/// Parse the optional named-instance prefix (`Name :`) then the class name.
/// `instance_try_named` returns the name (or `_`) and the remaining input;
/// `instance_apply_name` patches the name onto the fully-parsed result.
def instance_name_with_named (input : Text) : ParseResult Text ParseDecl :=
    match instance_try_named input {
        Pair.pair name rem =>
            instance_apply_name (instance_name (name_path_parser (skip_spaces rem))) name
    }

#[partial]
def instance_parse_bracket (input : Text) : ParseResult Text ParseDecl :=
    instance_constraints_with_bracket (take_while is_not_bracket input) input

#[partial]
def instance_constraints_with_bracket (r : ParseResult Text String) (orig : Text) : ParseResult Text ParseDecl :=
    match r {
        success rem _ =>
            instance_constraints_then_name
                (type_constraint_list (Input.input_slice (Text.offset rem - Text.offset orig) orig)) rem,
        fail _ => fail (ParseError.custom "expected ]" orig)
    }

#[partial]
def instance_constraints_then_name (cr : ParseResult Text (List TypeConstraint)) (input : Text)
    : ParseResult Text ParseDecl :=
    match cr {
        success _ constraints =>
            instance_constraints_close_bracket (tag "]" input) constraints,
        fail _ =>
            let empty_cs : List TypeConstraint := List.empty in
            instance_constraints_close_bracket (tag "]" input) empty_cs
    }

#[partial]
def instance_constraints_close_bracket (r : ParseResult Text String) (constraints : List TypeConstraint) : ParseResult Text ParseDecl :=
    match r {
        success rem _ =>
            instance_set_constraints (instance_name_with_named (skip_spaces rem)) constraints,
        fail e => fail (ParseError.custom "expected ] after instance constraint" (parse_error_remaining e))
    }

#[partial]
def instance_set_constraints (dr : ParseResult Text ParseDecl) (constraints : List TypeConstraint)
    : ParseResult Text ParseDecl :=
    match dr {
        success rem decl =>
            match decl.kind {
                instance_d inst =>
                    match inst {
                        ParseInstance.mk name cls _ args vis implicit_params defs =>
                            success rem (pd_instance_d (ParseInstance.mk name cls constraints args vis implicit_params defs))
                    },
                _ => success rem decl
            },
        fail e => fail e
    }

#[partial]
def instance_name (r : ParseResult Text NamePath) : ParseResult Text ParseDecl :=
    match r {
        success rem path =>
            let empty_args : List ParseTerm := List.empty in
            instance_args_or_brace rem path empty_args,
        fail e => fail e
    }

#[partial]
def instance_args_or_brace (input : Text) (cls : NamePath) (args : List ParseTerm) : ParseResult Text ParseDecl :=
    instance_try_arg (atom_term (skip_spaces input)) input cls args

#[partial]
def instance_try_arg (r : ParseResult Text ParseTerm) (orig : Text) (cls : NamePath) (args : List ParseTerm) : ParseResult Text ParseDecl :=
    match r {
        success rem arg => instance_args_or_brace rem cls (List.cons arg args),
        fail _ => instance_brace (tag "{" (skip_spaces orig)) cls args
    }

#[partial]
def instance_brace (r : ParseResult Text String) (cls : NamePath) (args : List ParseTerm)
    : ParseResult Text ParseDecl :=
    match r {
        success rem _ =>
            let empty_methods : List ParseDef := List.empty in
            instance_methods rem cls args empty_methods,
        fail e => fail e
    }

#[partial]
def instance_methods (input : Text) (cls : NamePath) (args : List ParseTerm) (methods : List ParseDef) : ParseResult Text ParseDecl :=
    let cleaned : Text := skip_one_attr (skip_docstrings (skip_spaces input)) in
    instance_try_close_or_def (tag "def" cleaned) cleaned cls args methods

#[partial]
def instance_try_close_or_def (r : ParseResult Text String) (orig : Text) (cls : NamePath) (args : List ParseTerm) (methods : List ParseDef) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => instance_method_single rem cls args methods,
        fail _ => instance_close (tag "}" (skip_spaces orig)) cls args methods
    }

// Instance methods use a real, typed `def`-shaped signature in every real
// example in the corpus (`def beq (a b : Bool) : Bool := ...`), matching
// top-level `def` syntax exactly (implicit `{...}` params, explicit
// `(...)` params incl. multi-name groups, a `:` return type, then a body)
// — NOT bare untyped patterns. The previous implementation tried to parse
// each param as a pattern-style `atom_term` (no `:` support at all, so
// any typed param immediately failed) and always stored `Term.hole` as
// the method's type even when it did parse something. This reuses
// `def_params_loop` (the same parser `def` itself uses, so multi-name
// groups and implicit params work identically) and builds a real Pi-typed
// signature via `build_param_pi_chain`, with the body correctly wrapped
// in one lambda per param via the existing `lam_params`.
#[partial]
def instance_method_single (input : Text) (cls : NamePath) (args : List ParseTerm) (methods : List ParseDef) : ParseResult Text ParseDecl :=
    instance_method_name (dotted_def_name (skip_spaces input)) cls args methods

#[partial]
def instance_method_name (r : ParseResult Text String) (cls : NamePath) (args : List ParseTerm) (methods : List ParseDef) : ParseResult Text ParseDecl :=
    match r {
        success rem name => instance_method_params rem (Identifier.id name) cls args methods,
        fail e => fail e
    }

#[partial]
def instance_method_params (input : Text) (name : Identifier) (cls : NamePath) (args : List ParseTerm) (methods : List ParseDef) : ParseResult Text ParseDecl :=
    instance_method_params_done (def_params_loop (skip_spaces input) List.empty) name cls args methods

#[partial]
def instance_method_params_done (r : ParseResult Text (List ParsedParam)) (name : Identifier) (cls : NamePath) (args : List ParseTerm) (methods : List ParseDef) : ParseResult Text ParseDecl :=
    match r {
        success rem params => instance_method_ret_type (tag ":" (skip_spaces rem)) rem name params cls args methods,
        fail e => fail e
    }

/// The dominant real-corpus shape is a full `def`-style typed signature
/// (`def beq (a b : Bool) : Bool := ...`), handled by `def_params_loop`
/// above and the Pi-chain construction below. But an older, untyped
/// bare-pattern-args shape (`def show xs := "list"`, no parens, no `:`)
/// is also real, still-tested syntax — `def_params_loop` only recognizes
/// `{...}`/`(...)` groups, so on bare `xs := ...` it matches neither and
/// returns immediately with zero params and `rem` unmoved, landing here
/// with no `:` to find. Fall back to the untyped pattern-args loop in
/// that case instead of hard-failing.
#[partial]
def instance_method_ret_type (r : ParseResult Text String) (orig : Text) (name : Identifier) (params : List ParsedParam) (cls : NamePath) (args : List ParseTerm) (methods : List ParseDef) : ParseResult Text ParseDecl :=
    match r {
        // `tag ":"` also matches the leading character of `:=` (the
        // zero-arg untyped shape, `def m := a`) — check for that exact
        // case first so it doesn't get misread as "found a `:` return
        // type" and then fail trying to parse a type starting at `= a`.
        success rem _ => instance_method_ret_type_not_assign (tag "=" rem) orig rem name params cls args methods,
        fail _ => instance_method_untyped_args_loop orig List.empty name cls args methods
    }

#[partial]
def instance_method_ret_type_not_assign (r : ParseResult Text String) (orig : Text) (after_colon : Text) (name : Identifier) (params : List ParsedParam) (cls : NamePath) (args : List ParseTerm) (methods : List ParseDef) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => instance_method_untyped_args_loop orig List.empty name cls args methods,
        fail _ =>
            instance_method_ret_expr (type_expression after_colon) name params cls args methods
    }

/// Untyped fallback: bare pattern-style args (`f m := ...`, possibly
/// zero), matching the pre-existing (if semantically incomplete — the
/// parsed args were never bound as lambdas over the body even before
/// this fix, only ever checked for successful parsing, never evaluated)
/// behavior for this shape.
#[partial]
def instance_method_untyped_args_loop (input : Text) (body_args : List ParseTerm) (name : Identifier) (cls : NamePath) (args : List ParseTerm) (methods : List ParseDef) : ParseResult Text ParseDecl :=
    instance_method_untyped_args_next (atom_term (skip_spaces input)) input body_args name cls args methods

#[partial]
def instance_method_untyped_args_next (r : ParseResult Text ParseTerm) (orig : Text) (body_args : List ParseTerm) (name : Identifier) (cls : NamePath) (args : List ParseTerm) (methods : List ParseDef) : ParseResult Text ParseDecl :=
    match r {
        success rem arg => instance_method_untyped_args_loop rem (List.cons arg body_args) name cls args methods,
        fail _ => instance_method_untyped_finish (tag ":=" (skip_spaces orig)) name cls args methods
    }

#[partial]
def instance_method_untyped_finish (r : ParseResult Text String) (name : Identifier) (cls : NamePath) (args : List ParseTerm) (methods : List ParseDef) : ParseResult Text ParseDecl :=
    match r {
        success rem _ =>
            instance_method_untyped_body (expression (skip_docstrings (skip_spaces rem))) name cls args methods,
        fail e => fail (ParseError.custom "expected := in instance method" (parse_error_remaining e))
    }

#[partial]
def instance_method_untyped_body (r : ParseResult Text ParseTerm) (name : Identifier) (cls : NamePath) (args : List ParseTerm) (methods : List ParseDef) : ParseResult Text ParseDecl :=
    match r {
        success rem body =>
            let empty_constraints : List TypeConstraint := List.empty in
            let empty_attrs : List Attribute := List.empty in
            let d : ParseDef := ParseDef.mk (NamePath.mk (List.cons name List.empty)) (pt_hole) body empty_constraints empty_attrs Visibility.package_private List.empty in
            instance_methods rem cls args (List.cons d methods),
        fail e => fail e
    }

#[partial]
def instance_method_ret_expr (r : ParseResult Text ParseTerm) (name : Identifier) (params : List ParsedParam) (cls : NamePath) (args : List ParseTerm) (methods : List ParseDef) : ParseResult Text ParseDecl :=
    match r {
        success rem ret_typ => instance_method_body_start rem name params ret_typ cls args methods,
        fail e => fail e
    }

#[partial]
def instance_method_body_start (input : Text) (name : Identifier) (params : List ParsedParam) (ret_typ : ParseTerm) (cls : NamePath) (args : List ParseTerm) (methods : List ParseDef) : ParseResult Text ParseDecl :=
    instance_method_body_assign (tag ":=" (skip_spaces input)) name params ret_typ cls args methods

#[partial]
def instance_method_body_assign (r : ParseResult Text String) (name : Identifier) (params : List ParsedParam) (ret_typ : ParseTerm) (cls : NamePath) (args : List ParseTerm) (methods : List ParseDef) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => instance_method_body_block_or_expr rem name params ret_typ cls args methods,
        fail e => fail (ParseError.custom "expected := in instance method" (parse_error_remaining e))
    }

/// Body is either a `do { ... }` block or a bare expression — mirrors
/// `def`'s own `def_body_block_or_none`/`def_body_do` alternative.
#[partial]
def instance_method_body_block_or_expr (input : Text) (name : Identifier) (params : List ParsedParam) (ret_typ : ParseTerm) (cls : NamePath) (args : List ParseTerm) (methods : List ParseDef) : ParseResult Text ParseDecl :=
    instance_method_try_block (tag "{" (skip_spaces input)) input name params ret_typ cls args methods

#[partial]
def instance_method_try_block (r : ParseResult Text String) (orig : Text) (name : Identifier) (params : List ParsedParam) (ret_typ : ParseTerm) (cls : NamePath) (args : List ParseTerm) (methods : List ParseDef) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => instance_method_body_do (do_stmts rem) name params ret_typ cls args methods,
        fail _ =>
            instance_method_body_expr (expression (skip_docstrings (skip_spaces orig))) name params ret_typ cls args methods
    }

#[partial]
def instance_method_body_do (r : ParseResult Text (List DoStmt)) (name : Identifier) (params : List ParsedParam) (ret_typ : ParseTerm) (cls : NamePath) (args : List ParseTerm) (methods : List ParseDef) : ParseResult Text ParseDecl :=
    match r {
        success rem stmts => instance_method_finish rem name params ret_typ (pt_do stmts) cls args methods,
        fail e => fail e
    }

#[partial]
def instance_method_body_expr (r : ParseResult Text ParseTerm) (name : Identifier) (params : List ParsedParam) (ret_typ : ParseTerm) (cls : NamePath) (args : List ParseTerm) (methods : List ParseDef) : ParseResult Text ParseDecl :=
    match r {
        success rem body => instance_method_finish rem name params ret_typ body cls args methods,
        fail e => fail e
    }

#[partial]
def instance_method_finish (input : Text) (name : Identifier) (params : List ParsedParam) (ret_typ : ParseTerm) (body : ParseTerm) (cls : NamePath) (args : List ParseTerm) (methods : List ParseDef) : ParseResult Text ParseDecl :=
    let empty_constraints : List TypeConstraint := List.empty in
    let empty_attrs : List Attribute := List.empty in
    let explicit : List ParsedParam := explicit_params_of params in
    let full_typ :=
        build_param_pi_chain (parsed_params_as_params explicit) ret_typ in
    let d : ParseDef := ParseDef.mk (NamePath.mk (List.cons name List.empty)) full_typ (lam_parsed_params explicit body) empty_constraints empty_attrs Visibility.package_private (parsed_params_as_params params) in
    instance_methods input cls args (List.cons d methods)

/// Fold a `List Param` (already in left-to-right declaration order — the
/// `def_params_loop` result, same as `def` itself consumes) into a Pi
/// chain with the return type.
///
/// The parameter's NAME is threaded through (R2a'). A `ParseParam` has
/// always carried one; what was missing was a `Term.pi` field to hold it,
/// so this used to fold an anonymous chain and every parameter type and
/// the return type lowered at the SAME depth. A mention of an earlier
/// parameter therefore resolved to `sentinel` -- a free variable -- and
/// `elaborate_type` auto-generalized it into an unrelated implicit. This
/// is sigma-types' deferred step A4: `Eq.rec` and the body-less cubical
/// primitives are the four declarations in the corpus whose signature the
/// old discipline made a lie. Left-to-right with the head outermost gives
/// the same depth discipline `lam_parsed_params` already gives the body's
/// lambda chain.
#[partial]
def build_param_pi_chain (params : List ParseParam) (ret : ParseTerm) : ParseTerm := match params {
    List.empty => ret,
    List.cons p rest =>
        match p {
            ParseParam.mk pname typ mult default _attrs => pt_pi (Option.some pname) typ (build_param_pi_chain rest ret)
        },
}

#[partial]
def instance_close (r : ParseResult Text String) (cls : NamePath) (args : List ParseTerm) (methods : List ParseDef) : ParseResult Text ParseDecl :=
    match r {
        success rem _ =>
            let rev_methods : List ParseDef := list_reverse methods in
            let rev_args : List ParseTerm := list_reverse args in
            let empty_constraints : List TypeConstraint := List.empty in
            let empty_params : List ParseParam := List.empty in
            // Placeholder — instance_parser's instance_apply_vis and
            // instance_apply_params patch the real values in afterward.
            // `rev_methods` (this instance's own parsed method defs) is
            // NOT a placeholder — it's the real, final value, threaded
            // through the whole instance_methods/instance_try_close_or_def
            // loop above and kept from here on (previously built
            // correctly, then discarded outright — see Instance.defs's
            // own doc comment, lang/types.mo).
            success rem (pd_instance_d (ParseInstance.mk (Identifier.id "_") cls empty_constraints rev_args Visibility.package_private empty_params rev_methods)),
        fail e => fail e
    }

// ─── `defmacro` (both forms) ─────────────────────────────────────────────
//
// `defmacro name params := <term>` (Decl.def_macro_d) and `defmacro name
// params := decls { ... }` (Decl.decl_gen_d) share an identical prefix
// (`"defmacro" name params :=`) — parsed ONCE here (unlike the Rust
// reference's own fully-backtracking `alt(decl_gen_parser,
// defmacro_parser)`, which reparses the shared prefix twice), then a
// single dispatch point tries `decls {` first, falling back to a plain
// term. Matches this file's own existing "try A, fall back to B" idiom
// (`def_try_constraints`, above). Parsing/representation only — see
// `Decl.def_macro_d`/`decl_gen_d`'s own doc comments in lang/types.mo.

/// One macro parameter: a bare identifier (untyped, `typ = Term.hole`)
/// or a parenthesized `(x : T)` group. Mirrors the reference's own
/// `macro_param` (rust/core/src/parser.rs) -- reuses the same building
/// blocks `def`'s own explicit-param chain does, just without the
/// `{implicit}` alternative (defmacro has no implicit-param syntax) and
/// without
/// multi-name-sharing-one-type support (`(x y : T)`) -- confirmed via
/// the corpus's own 4 real `defmacro`s (std/derive.mo) that every one
/// uses a single bare-identifier param; multi-name support here would
/// be unverified complexity with nothing to test it against.
#[partial]
def macro_param (input : Text) : ParseResult Text ParseParam :=
    macro_param_try_paren (tag "(" input) input

#[partial]
def macro_param_try_paren (r : ParseResult Text String) (orig : Text) : ParseResult Text ParseParam :=
    match r {
        success rem _ => macro_param_paren_name (identifier (skip_spaces rem)),
        fail _ => macro_param_try_bare orig
    }

#[partial]
def macro_param_try_bare (input : Text) : ParseResult Text ParseParam :=
    match identifier input {
        success rem name => success rem (parse_param_many (Identifier.id name) pt_hole),
        fail e => fail e
    }

#[partial]
def macro_param_paren_name (r : ParseResult Text String) : ParseResult Text ParseParam :=
    match r {
        success rem name => macro_param_paren_colon (tag ":" (skip_spaces rem)) (Identifier.id name),
        fail e => fail e
    }

#[partial]
def macro_param_paren_colon (r : ParseResult Text String) (name : Identifier) : ParseResult Text ParseParam :=
    match r {
        success rem _ =>
            macro_param_paren_type (type_expression (skip_spaces rem)) name,
        fail e => fail e
    }

#[partial]
def macro_param_paren_type (r : ParseResult Text ParseTerm) (name : Identifier) : ParseResult Text ParseParam :=
    match r {
        success rem typ => macro_param_paren_close (tag ")" (skip_spaces rem)) name typ,
        fail e => fail e
    }

#[partial]
def macro_param_paren_close (r : ParseResult Text String) (name : Identifier) (typ : ParseTerm)
    : ParseResult Text ParseParam :=
    match r {
        success rem _ =>
            let none : Option ParseTerm := Option.none in
            let no_attrs : List Attribute := List.empty in
            success rem (ParseParam.mk name typ Multiplicity.many none no_attrs),
        fail e => fail e
    }

#[partial]
def macro_params (input : Text) : ParseResult Text (List ParseParam) :=
    macro_params_loop (skip_spaces input) List.empty

#[partial]
def macro_params_loop (input : Text) (acc : List ParseParam) : ParseResult Text (List ParseParam) :=
    match macro_param input {
        success rem p => macro_params_loop (skip_spaces rem) (List.cons p acc),
        fail _ => success input (list_reverse acc)
    }

// Attributes are captured here via `opt_attributes` and threaded through
// the chain to both payload sites — same "placeholder now, patch later"
// shape `type_parser`'s own `type_try_attrs` uses (and the same fix the
// Rust reference's `decl_gen_parser`/`defmacro_parser` got: `#[...]`
// previously didn't parse at all before `defmacro`, which is where
// `#[derive_handler <Name>]` registration rides).
#[partial]
def defmacro_parser (input : Text) : ParseResult Text ParseDecl :=
    defmacro_try_attrs (opt_attributes input) input

// Same `skip_docstrings (skip_spaces rem)` gap-fix as `type_try_attrs`:
// a `#[attr] // comment` line right before `defmacro` needs skipping
// between the attribute and the keyword.
#[partial]
def defmacro_try_attrs (r : ParseResult Text (List Attribute)) (orig : Text) : ParseResult Text ParseDecl :=
    match r {
        success rem attrs => defmacro_kw (tag "defmacro" (skip_docstrings (skip_spaces rem))) attrs,
        fail _ => defmacro_kw (tag "defmacro" orig) List.empty,
    }

#[partial]
def defmacro_kw (r : ParseResult Text String) (attrs : List Attribute) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => defmacro_ws1 (ws1 rem) attrs,
        fail e => fail e
    }

#[partial]
def defmacro_ws1 (r : ParseResult Text String) (attrs : List Attribute) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => defmacro_name (dotted_def_name (skip_spaces rem)) attrs,
        fail e => fail e
    }

#[partial]
def defmacro_name (r : ParseResult Text String) (attrs : List Attribute) : ParseResult Text ParseDecl :=
    match r {
        success rem name => defmacro_params_result (macro_params rem) (Identifier.id name) attrs,
        fail e => fail e
    }

#[partial]
def defmacro_params_result (r : ParseResult Text (List ParseParam)) (name : Identifier) (attrs : List Attribute) : ParseResult Text ParseDecl :=
    match r {
        success rem params => defmacro_assign (tag ":=" (skip_spaces rem)) name params attrs,
        fail e => fail e
    }

#[partial]
def defmacro_assign (r : ParseResult Text String) (name : Identifier) (params : List ParseParam) (attrs : List Attribute) : ParseResult Text ParseDecl :=
    match r {
        success rem _ =>
            let after_assign : Text := skip_spaces rem in
            defmacro_try_decls_block (tag "decls" after_assign) after_assign name params attrs,
        fail e => fail e
    }

#[partial]
def defmacro_try_decls_block (r : ParseResult Text String) (orig : Text) (name : Identifier) (params : List ParseParam) (attrs : List Attribute) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => defmacro_decls_open (tag "{" (skip_spaces rem)) name params attrs,
        fail _ => defmacro_term_body (type_expression (skip_docstrings (skip_spaces orig))) name params attrs
    }

#[partial]
def defmacro_term_body (r : ParseResult Text ParseTerm) (name : Identifier) (params : List ParseParam) (attrs : List Attribute) : ParseResult Text ParseDecl :=
    match r {
        success rem term =>
            let body : ParseTerm := lam_params params term in
            let np_ : NamePath := NamePath.mk (List.cons name List.empty) in
            let no_constraints : List TypeConstraint := List.empty in
            success rem (pd_def_macro_d (ParseDef.mk np_ pt_hole body no_constraints attrs Visibility.package_private List.empty)),
        fail e => fail e
    }

/// `decls { ... }` (Form A's body) reuses the EXISTING `decls_skip`
/// truncate-on-fail loop directly — the same one `decls_parser` (the
/// module-level decl-list parser) already uses. Confirmed structurally
/// identical to the reference's own `decls_until_end` (a hand-rolled
/// loop, not nom combinators there either), and confirmed the
/// reference's `decl_parser_no_macro`/`decl_parser` are byte-for-byte
/// the same alternation (both allow NESTED `defmacro`/macro-call decl_list
/// — needed since `std/derive.mo`'s own macros call `reflect_type_info!
/// T ...meta` inside their own `decl_list{}` bodies) — so reusing this
/// file's single, unified `decl_parser`/`decls_skip` here (rather than
/// inventing a separate "no-macro" variant) matches the reference
/// exactly, and needs no new termination-guarding machinery.
#[partial]
def defmacro_decls_open (r : ParseResult Text String) (name : Identifier) (params : List ParseParam) (attrs : List Attribute) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => defmacro_decls_result (decls_skip (skip_spaces rem) List.empty) name params attrs,
        fail e => fail e
    }

#[partial]
def defmacro_decls_result (r : ParseResult Text (List ParseDecl)) (name : Identifier) (params : List ParseParam) (attrs : List Attribute) : ParseResult Text ParseDecl :=
    match r {
        success rem decl_list => defmacro_decls_close (tag "}" (skip_spaces rem)) name params decl_list attrs,
        fail e => fail e
    }

#[partial]
def defmacro_decls_close (r : ParseResult Text String) (name : Identifier) (params : List ParseParam) (decl_list : List ParseDecl) (attrs : List Attribute) : ParseResult Text ParseDecl :=
    match r {
        success rem _ =>
            let np_ : NamePath := NamePath.mk (List.cons name List.empty) in
            success rem (pd_decl_gen_d np_ params decl_list attrs),
        fail e => fail (ParseError.custom "expected } to close decl_list block" (parse_error_remaining e))
    }

// ─── `with Dotted.Name { ... }` — a flat name-prefixing decl block ──────
//
// The block prefixes each inner decl's name (`Dotted.Name.<own name>`)
// and is OPEN inside its own body -- a bare sibling reference lowers to
// the prefixed name. Both are applied at lowering, not here (see
// `ParseDeclKind.with_d`'s own doc in `lang/types.mo` and
// `lang/parser/lower_parse.mo`). The inner decl list
// is parsed by the SAME `decls_skip` truncate-on-fail loop the module
// level uses -- the closing `}` is simply the first thing that fails
// `decl_parser`, exactly how `defmacro`'s `decls { ... }` block works
// directly above. The header is one dotted name (`dotted_def_name`,
// the same parser a def's own dotted name uses), held as one identifier
// ("Dotted.Name").

#[partial]
def with_parser (input : Text) : ParseResult Text ParseDecl :=
    with_kw (tag_keyword "with" input) input

#[partial]
def with_kw (r : ParseResult Text String) (input : Text) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => with_name (dotted_def_name (skip_spaces rem)),
        fail e => fail e
    }

#[partial]
def with_name (r : ParseResult Text String) : ParseResult Text ParseDecl :=
    match r {
        success rem name => with_open (tag "{" (skip_spaces rem)) (Identifier.id name),
        fail e => fail e
    }

#[partial]
def with_open (r : ParseResult Text String) (prefix : Identifier) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => with_decls (decls_skip (skip_spaces rem) List.empty) prefix,
        fail e => fail e
    }

#[partial]
def with_decls (r : ParseResult Text (List ParseDecl)) (prefix : Identifier) : ParseResult Text ParseDecl :=
    match r {
        success rem decl_list => with_close (tag "}" (skip_spaces rem)) prefix decl_list,
        fail e => fail e
    }

#[partial]
def with_close (r : ParseResult Text String) (prefix : Identifier) (decl_list : List ParseDecl)
    : ParseResult Text ParseDecl :=
    match r {
        success rem _ => success rem (pd_with_d prefix decl_list),
        fail e => fail (ParseError.custom "expected } to close with block" (parse_error_remaining e))
    }

#[test]
def test_with_block_prefixes_def_name : Bool :=
    match decls_parser (Text.of_string "with Cubical { def i0 : Cubical.I }") {
        success rem ds =>
            String.beq (Text.rest rem) ""
                && I64.beq (debug_decl_count ds) 1
                && match ds {
                    List.cons d _ =>
                        match d {
                            Decl.def_d def_ =>
                                String.beq (show_name_path def_.name) "Cubical.i0",
                            _ => false,
                        },
                    List.empty => false,
                },
        fail _ => false
    }

/// Two decls in one block splice out flat AND a decl after the block
/// still parses -- the block contributes its inner decls directly to
/// the stream, not as one wrapped declaration.
#[test]
def test_with_block_splices_inner_decls_flat : Bool :=
    match decls_parser (Text.of_string "with Ns { def a : I64 := 1\ndef b : I64 := 2 }\ndef c : I64 := 3") {
        success rem ds =>
            String.beq (Text.rest rem) ""
                && I64.beq (debug_decl_count ds) 3
                && match ds {
                    List.cons a rest =>
                        match a {
                            Decl.def_d da =>
                                match rest {
                                    List.cons b rest2 =>
                                        match b {
                                            Decl.def_d db =>
                                                match rest2 {
                                                    List.cons c _ =>
                                                        match c {
                                                            Decl.def_d dc =>
                                                                String.beq (show_name_path da.name) "Ns.a"
                                                                    && String.beq (show_name_path db.name) "Ns.b"
                                                                    && String.beq (show_name_path dc.name) "c",
                                                            _ => false,
                                                        },
                                                    List.empty => false,
                                                },
                                            _ => false,
                                        },
                                    List.empty => false,
                                },
                            _ => false,
                        },
                    List.empty => false,
                },
        fail _ => false
    }

/// A multi-segment header prefixes with the WHOLE dotted name, not just
/// the last segment.
#[test]
def test_with_block_dotted_prefix : Bool :=
    match decls_parser (Text.of_string "with Dotted.Name { def a : I64 := 1 }") {
        success _ ds =>
            match ds {
                List.cons d _ =>
                    match d {
                        Decl.def_d def_ =>
                            String.beq (show_name_path def_.name) "Dotted.Name.a",
                        _ => false,
                    },
                List.empty => false,
            },
        fail _ => false
    }

/// Every NAMED declaration form gets prefixed -- the block is not
/// def-only sugar. Classes, structs and instances carry `Identifier`
/// names; the prefix applies to them through the same one-string concat
/// (`prefix_ident`, `lang/parser/lower_parse.mo`).
#[test]
def test_with_block_prefixes_class_struct_instance : Bool :=
    match decls_parser (Text.of_string "with Ns { class K A { def m : A -> A }\nstruct S { f : I64 }\ninstance Inst : K I64 { def m (x : I64) : I64 := x } }") {
        success _ ds =>
            match ds {
                List.cons c rest =>
                    match c {
                        Decl.class_d k =>
                            match rest {
                                List.cons s rest2 =>
                                    match s {
                                        Decl.struct_d st =>
                                            match rest2 {
                                                List.cons i _ =>
                                                    match i {
                                                        Decl.instance_d ins =>
                                                            String.beq (show_identifier k.name) "Ns.K"
                                                                && String.beq (show_identifier st.name) "Ns.S"
                                                                && String.beq (show_identifier ins.name) "Ns.Inst",
                                                        _ => false,
                                                    },
                                                List.empty => false,
                                            },
                                        _ => false,
                                    },
                                List.empty => false,
                            },
                        _ => false,
                    },
                List.empty => false,
            },
        fail _ => false
    }

/// A nested block composes its prefixes -- `with A { with B { def c } }`
/// declares `A.B.c`. The composition happens on the INNER prefix at the
/// outer pass (`prefix_parse_decl_kind`'s `with_d` arm), so the inner
/// block's own lowering needs no outer knowledge.
#[test]
def test_nested_with_composes_prefixes : Bool :=
    match decls_parser (Text.of_string "with A { with B { def c : I64 := 1 } }") {
        success _ ds =>
            match ds {
                List.cons d _ =>
                    match d {
                        Decl.def_d def_ =>
                            String.beq (show_name_path def_.name) "A.B.c",
                        _ => false,
                    },
                List.empty => false,
            },
        fail _ => false
    }

/// The one expansion in `lower_parse_decls` must stay invisible to the
/// span/decl zip: one span per lowered decl, counting the block's inner
/// decls individually (`collect_decl_spans` splices the same way the
/// lowering does -- see its own doc comment in `lang/parser/lower_parse.mo`).
#[test]
def test_with_block_keeps_span_count_aligned : Bool :=
    match decls_skip (skip_docstrings (skip_spaces (Text.of_string "with Ns { def a : I64 := 1\ndef b : I64 := 2 }\ndef c : I64 := 3"))) List.empty {
        success _ ds =>
            I64.beq (List.length (collect_decl_spans ds List.empty))
                (debug_decl_count (lower_parse_decls lower_ctx_bare ds)),
        fail _ => false
    }

/// The strict parser reports an unclosed block at the block, with the
/// block-specific message -- not silently truncating the way the lenient
/// loop's documented gap does, and not relabeled to "unknown
/// declaration" (the `with` keyword DID match, so `decl_fail_to_unknown`
/// keeps the specific error).
#[test]
def test_with_block_unclosed_fails_strict : Bool :=
    match decls_parser_strict (Text.of_string "with Ns { def a : I64 := 1") {
        success _ _ => false,
        fail e => String.contains (render_parse_error "with Ns { def a : I64 := 1" Option.none e) "expected } to close with block",
    }

/// `tag_keyword`'s boundary check: `withdraw` is an ordinary identifier,
/// not a `with` block. A bare unknown decl like this fails strict
/// parsing outright rather than misbinding `draw` as a block prefix.
#[test]
def test_with_keyword_requires_word_boundary : Bool :=
    match decls_parser_strict (Text.of_string "withdraw") {
        success _ _ => false,
        fail e => Bool.not (String.contains (render_parse_error "withdraw" Option.none e) "close with block"),
    }

// ─── `with` opens its own names (Item 7) ────────────────────────────────
//
// Inside a block, a bare reference that names no local binder but does
// name a sibling declaration lowers to the sibling's prefixed spelling --
// the same `Term.var sentinel (DebugName.named "Ns.a")` a written
// `Ns.a` produces. Binder lookup comes FIRST: the corpus has sibling
// names that collide with match/parameter binders (`SqlError.message`),
// and an opened-first order would rebind them.

#[partial]
def test_with_def_body (nm : String) (ds : List Decl) : Option Term :=
    match ds {
        List.empty => Option.none,
        List.cons d rest =>
            match d {
                Decl.def_d def_ =>
                    if String.beq (show_name_path def_.name) nm
                    then Option.some def_.term
                    else test_with_def_body nm rest,
                _ => test_with_def_body nm rest,
            },
    }

#[partial]
def test_with_def_typ (nm : String) (ds : List Decl) : Option Term :=
    match ds {
        List.empty => Option.none,
        List.cons d rest =>
            match d {
                Decl.def_d def_ =>
                    if String.beq (show_name_path def_.name) nm
                    then Option.some def_.typ
                    else test_with_def_typ nm rest,
                _ => test_with_def_typ nm rest,
            },
    }

#[partial]
def test_term_is_global (t : Term) (nm : String) : Bool :=
    match t {
        Term.var idx dbg =>
            I64.beq idx sentinel
                && match dbg {
                    DebugName.named id => String.beq (show_identifier id) nm,
                    DebugName.unnamed => false,
                },
        _ => false,
    }

#[partial]
def test_body_is_global (def_name : String) (global_name : String) (ds : List Decl) : Bool :=
    match test_with_def_body def_name ds {
        Option.some body => test_term_is_global body global_name,
        Option.none => false,
    }

#[test]
def test_with_block_opens_a_bare_sibling : Bool :=
    match decls_parser (Text.of_string "with Ns { def a : I64 := 1\ndef b : I64 := a }") {
        success rem ds => String.beq (Text.rest rem) "" && test_body_is_global "Ns.b" "Ns.a" ds,
        fail _ => false
    }

#[test]
def test_with_block_opens_a_type_annotation : Bool :=
    match decls_parser (Text.of_string "with Ns { def T : Type := I64\ndef v : T := 1 }") {
        success rem ds =>
            String.beq (Text.rest rem) ""
                && match test_with_def_typ "Ns.v" ds {
                    Option.some typ => test_term_is_global typ "Ns.T",
                    Option.none => false,
                },
        fail _ => false
    }

/// A local binder always wins: `fn (a : I64) => a` binds `a`, so the
/// inner reference is de Bruijn 0, not the sibling `Ns.a`.
#[test]
def test_with_block_binder_shadows_the_sibling : Bool :=
    match decls_parser (Text.of_string "with Ns { def a : I64 := 1\ndef b : I64 := fn (a : I64) => a }") {
        success rem ds =>
            String.beq (Text.rest rem) ""
                && match test_with_def_body "Ns.b" ds {
                    Option.some body =>
                        match body {
                            Term.lam _ _ inner =>
                                match inner {
                                    Term.var idx _ => I64.beq idx 0,
                                    _ => false,
                                },
                            _ => false,
                        },
                    Option.none => false,
                },
        fail _ => false
    }

/// A nested block's names are its own, composed with the outer prefix.
#[test]
def test_nested_with_block_opens_its_sibling : Bool :=
    match decls_parser (Text.of_string "with A { with B { def c : I64 := 1\ndef d : I64 := c } }") {
        success rem ds => String.beq (Text.rest rem) "" && test_body_is_global "A.B.d" "A.B.c" ds,
        fail _ => false
    }

/// The outer block's names stay visible inside the nested one.
#[test]
def test_nested_with_block_sees_the_outer_names : Bool :=
    match decls_parser (Text.of_string "with A { def e : I64 := 1\nwith B { def f : I64 := e } }") {
        success rem ds => String.beq (Text.rest rem) "" && test_body_is_global "A.B.f" "A.e" ds,
        fail _ => false
    }

/// An inner declaration shadows the outer spelling of the same name.
#[test]
def test_nested_with_block_shadows_the_outer_name : Bool :=
    match decls_parser (Text.of_string "with A { def x : I64 := 1\nwith B { def x : I64 := 2\ndef y : I64 := x } }") {
        success rem ds => String.beq (Text.rest rem) "" && test_body_is_global "A.B.y" "A.B.x" ds,
        fail _ => false
    }

#[test]
def test_with_block_leaves_an_undeclared_name_bare : Bool :=
    match decls_parser (Text.of_string "with Ns { def a : I64 := z }") {
        success rem ds => String.beq (Text.rest rem) "" && test_body_is_global "Ns.a" "z" ds,
        fail _ => false
    }

/// A written qualified name is a name PATH, not a bare identifier, and
/// lowering leaves paths alone.
#[test]
def test_with_block_leaves_a_qualified_reference_alone : Bool :=
    match decls_parser (Text.of_string "with Ns { def a : I64 := 1\ndef b : I64 := Other.a }") {
        success rem ds => String.beq (Text.rest rem) "" && test_body_is_global "Ns.b" "Other.a" ds,
        fail _ => false
    }

/// The open stops at the closing brace.
#[test]
def test_with_block_does_not_leak_past_its_brace : Bool :=
    match decls_parser (Text.of_string "with Ns { def a : I64 := 1 }\ndef b : I64 := a") {
        success rem ds => String.beq (Text.rest rem) "" && test_body_is_global "b" "a" ds,
        fail _ => false
    }

/// A term-position macro reference resolves in the macro namespace by
/// its bare spelling, so an opened one carries the block's prefix too.
#[test]
def test_with_block_opens_a_term_macro_reference : Bool :=
    match decls_parser (Text.of_string "with A { defmacro m := 1\ndef b : I64 := m! }") {
        success rem ds =>
            String.beq (Text.rest rem) ""
                && match test_with_def_body "A.b" ds {
                    Option.some body =>
                        match body {
                            Term.var_macro _ dbg =>
                                match dbg {
                                    DebugName.named id => String.beq (show_identifier id) "A.m",
                                    DebugName.unnamed => false,
                                },
                            _ => false,
                        },
                    Option.none => false,
                },
        fail _ => false
    }

/// A declaration-position macro call keys the registry on its bare
/// spelling too.
#[partial]
def test_first_macro_call (ds : List Decl) : Option Identifier :=
    match ds {
        List.empty => Option.none,
        List.cons d rest =>
            match d {
                Decl.macro_call_d nm _ => Option.some nm,
                _ => test_first_macro_call rest,
            },
    }

#[test]
def test_with_block_opens_a_decl_macro_call : Bool :=
    match decls_parser (Text.of_string "with A { m! 1\ndef m : I64 := 1 }") {
        success rem ds =>
            String.beq (Text.rest rem) ""
                && match test_first_macro_call ds {
                    Option.some nm => String.beq (show_identifier nm) "A.m",
                    Option.none => false,
                },
        fail _ => false
    }

// ─── Declaration-position `name! args...` ───────────────────────────────
//
// Mirrors the reference's `macro_call_decl_parser`/`macro_call_decl_arg`
// (rust/core/src/parser.rs). Args are whitespace-separated terms (not a
// comma/paren-delimited call) parsed via a RESTRICTED atom set that
// deliberately excludes `macro_call_term`/general application, guarded
// by a lookahead so a second decl-level macro call on the next line
// doesn't get swallowed as an extra argument of the first — real
// corpus shape: `std/derive.mo`'s `reflect_type_info! T
// derive_lens_meta` (two bare-identifier args).

#[partial]
def macro_call_decl_arg (input : Text) : ParseResult Text ParseTerm :=
    macro_call_decl_arg_guard (peek_not_macro_call input) input

#[partial]
def macro_call_decl_arg_guard (r : ParseResult Text String) (input : Text) : ParseResult Text ParseTerm :=
    match r {
        success _ _ => macro_call_decl_arg_alt input,
        fail e => fail e
    }

/// `peek(not(pair(identifier, tag "!")))` — succeeds (consuming
/// nothing) unless `input` starts with `<identifier>!`, in which case
/// it fails, causing `macro_call_decl_arg` as a whole to fail (never
/// swallowing another macro call as an argument).
#[partial]
def peek_not_macro_call (input : Text) : ParseResult Text String :=
    match identifier input {
        success rem _ =>
            match tag "!" rem {
                success _ _ => fail (ParseError.custom "unexpected macro call in argument position" input),
                fail _ => success input ""
            },
        fail _ => success input ""
    }

#[partial]
def macro_call_decl_arg_alt (input : Text) : ParseResult Text ParseTerm :=
    alt_fold [quote_term_parser, do_parser, let_term_parser,
        if_parser, match_parser, variable,
        literal_parser, lambda_parser, paren_expr] input

#[partial]
def macro_call_decl_parser (input : Text) : ParseResult Text ParseDecl :=
    macro_call_decl_guard (peek_not_macro_call input) input

#[partial]
def macro_call_decl_guard (r : ParseResult Text String) (input : Text) : ParseResult Text ParseDecl :=
    match r {
        // `peek_not_macro_call` succeeding here (no `!`) means this ISN'T
        // a macro call at all -- correctly fail so `decl_parsers`' other
        // alternatives get a chance instead of misreporting "unexpected
        // macro call" for completely ordinary input.
        success _ _ => fail (ParseError.custom "not a macro call" input),
        fail _ => macro_call_decl_name (identifier input) input
    }

#[partial]
def macro_call_decl_name (r : ParseResult Text String) (orig : Text) : ParseResult Text ParseDecl :=
    match r {
        success rem name => macro_call_decl_bang (tag "!" rem) (Identifier.id name),
        fail e => fail e
    }

#[partial]
def macro_call_decl_bang (r : ParseResult Text String) (name : Identifier) : ParseResult Text ParseDecl :=
    match r {
        success rem _ => macro_call_decl_args (skip_spaces rem) name List.empty,
        fail e => fail e
    }

#[partial]
def macro_call_decl_args (input : Text) (name : Identifier) (acc : List ParseTerm) : ParseResult Text ParseDecl :=
    match macro_call_decl_arg input {
        success rem t => macro_call_decl_args (skip_spaces rem) name (List.cons t acc),
        fail _ => success input (pd_macro_call_d name (list_reverse acc))
    }

// Canonical decl dispatcher

// `#[partial]` needed now that `decl_parsers` is part of a genuine
// mutual-recursion cycle (decl_parsers -> defmacro_parser ->
// defmacro_decls_open -> decls_skip -> decl_parser -> decl_parsers,
// for a nested `decls { ... }` block) -- same reason `atom_parsers`
// above already carries it (that one cycles through the whole
// expression grammar the same way).
#[partial]
def decl_parsers : List (Text -> ParseResult Text ParseDecl) :=
    [mote_attr_parser, use_parser, open_parser, infix_parser, defmacro_parser, def_parser,
        struct_parser, type_parser, class_parser, instance_parser, with_parser, attributed_use_open_parser,
        macro_call_decl_parser]

/// `input` is the exact text the declaration starts at -- `decls_skip`
/// has already skipped the whitespace and docstrings ahead of it -- so
/// this stamp is where a declaration's real starting position comes
/// from, rather than anything re-deriving it by rescanning.
/// `test_decl_span_second_decl_starts_at_itself` is the check that it
/// lands on the declaration's own text and not on the previous one's
/// resting point.
#[partial]
def decl_parser (input : Text) : ParseResult Text ParseDecl :=
    decl_at input (decl_fail_to_unknown (alt_fold decl_parsers input) input)

/// Now that `alt_fold` tracks furthest-progress-wins across
/// `decl_parsers`'s alternatives (see `lang/parser/combinators.mo`'s
/// `furthest_error`), a failure that got partway into a real construct
/// (e.g. matched the `def` keyword, then failed inside its parameter
/// list) already carries a specific, correctly-positioned message —
/// relabeling it to "unknown declaration" would throw that away. Only
/// fall back to the generic message when NONE of `decl_parsers` got
/// any further than `decl_parser`'s own starting position (i.e. the
/// input didn't match the start of any known declaration form at all).
#[partial]
def decl_fail_to_unknown (r : ParseResult Text ParseDecl) (input : Text) : ParseResult Text ParseDecl :=
    match r {
        success rem out => success rem out,
        fail e =>
            if I64.beq (ParseError.error_offset e) (Input.input_offset input)
            then fail (ParseError.custom "unknown declaration" (parse_error_remaining e))
            else fail e
    }

// ─── Multiple declaration parser (file-level) ──────────────────────────
//
// THE lowering boundary. The grammar builds `ParseDecl` throughout -- named,
// not de Bruijn -- and these entry points are where it becomes the canonical
// `Decl` everything downstream consumes. `lang/module.mo` imports only
// `decls_parser`, `decls_parser_strict` and `decls_parser_located`, so
// this is the complete surface: nothing outside `lang/parser*` ever sees a
// `Parse*` type.

#[partial]
def lower_decls_result (r : ParseResult Text (List ParseDecl)) : ParseResult Text (List Decl) :=
    match lower_decls_result_s r {
        success rem ds => success rem (surface_decls_to_legacy ds),
        fail e => fail e,
    }

/// `lower_decls_result`'s SURFACE half: the same lowering, without the
/// embedding. S4 moves the embed out of the parser (into
/// `lang/module.mo`'s parse wrappers) so the passes before it can stay on
/// `DeclS`; every entry point here therefore needs a twin that hands back
/// what the lowering actually built. No `#[partial]`: this is not
/// recursive, and the style ratchet counts a `#[partial]` that never names
/// itself.
def lower_decls_result_s (r : ParseResult Text (List ParseDecl)) : ParseResult Text (List DeclS) :=
    match r {
        success rem ds => success rem (lower_parse_decls_s lower_ctx_bare (cfg_filter_parse_decls CfgEnv.empty ds)),
        fail e => fail e,
    }

#[partial]
pub def decls_parser (input : Text) : ParseResult Text (List Decl) :=
    lower_decls_result (decls_skip (skip_docstrings (skip_spaces input)) List.empty)

/// `decls_parser`'s surface twin: the plain grammar entry point, lowered
/// but NOT embedded.
pub def decls_parser_s (input : Text) : ParseResult Text (List DeclS) :=
    lower_decls_result_s (decls_skip (skip_docstrings (skip_spaces input)) List.empty)

// ─── The located parser ────────────────────────────────────────────────
//
// `decls_parser`'s twin, and the only entry point that builds location
// wrappers. THIS comment used to claim `check`, `test` and a non-debug
// `compile` "go through the plain one and produces byte-identical terms".
// Both halves are false, and have been since `parse_all_decls`
// (`lang/module.mo`) moved to this entry point on EVERY path -- see that
// function's own doc comment for why wrapper transparency has to be
// exercised continuously rather than only under `--debug`. This IS the
// production parse; `decls_parser` survives as the plain grammar entry
// point and for tests. Corrected rather than deleted because this is the
// comment a reader opens to decide which parser actually runs, and
// believing it is exactly how the language-server design goes wrong.
//
// Three linear passes, not one scan per term: collect the spans, resolve
// them all at once (one `resolve_offsets_in_file` call instead of a
// whole-file rescan per position -- AGENTS.md item 34), then lower with
// O(1) lookups.

#[partial]
pub def decls_parser_located (input : Text) : ParseResult Text (List Decl) :=
    decls_parser_located_cfg CfgEnv.empty input

/// `decls_parser_located`'s surface twin (with `CfgEnv.empty`), and the
/// cfg-taking pair below: `_s` is the one the S4 pipeline calls, `_cfg`
/// its legacy embedding.
pub def decls_parser_located_s (input : Text) : ParseResult Text (List DeclS) :=
    decls_parser_located_cfg_s CfgEnv.empty input

/// `decls_parser_located` under a feature set: declarations whose
/// `#[cfg]` is false under `env` are dropped before lowering.
#[partial]
pub def decls_parser_located_cfg (env : CfgEnv) (input : Text) : ParseResult Text (List Decl) :=
    match decls_parser_located_cfg_s env input {
        success rem ds => success rem (surface_decls_to_legacy ds),
        fail e => fail e,
    }

pub def decls_parser_located_cfg_s (env : CfgEnv) (input : Text) : ParseResult Text (List DeclS) :=
    locate_and_lower_s
        (Text.rest input) (cfg_filter_result env (decls_skip (skip_docstrings (skip_spaces input)) List.empty))

#[partial]
def cfg_filter_result (env : CfgEnv) (r : ParseResult Text (List ParseDecl)) : ParseResult Text (List ParseDecl) :=
    match r {
        success rem ds => success rem (cfg_filter_parse_decls env ds),
        fail e => fail e,
    }

/// `locate_and_lower_s`'s embedding -- the same located lowering, handed
/// back as core decls (`decls_parser_located_cfg` is its only caller).
#[partial]
def locate_and_lower (whole_file : String) (r : ParseResult Text (List ParseDecl)) : ParseResult Text (List Decl) :=
    match locate_and_lower_s whole_file r {
        success rem ds => success rem (surface_decls_to_legacy ds),
        fail e => fail e,
    }

/// The located lowering WITHOUT the embedding: S4's entry point.
def locate_and_lower_s (whole_file : String) (r : ParseResult Text (List ParseDecl)) : ParseResult Text (List DeclS) :=
    match r {
        success rem ds =>
            success rem (lower_parse_decls_s (lower_ctx_locating (build_loc_table whole_file ds)) ds),
        fail e => fail e,
    }

/// A located parse, as both things a consumer needs: the lowered
/// declarations, and one `SourceRange` per declaration IN THE SAME ORDER.
///
/// `SourceRange` rather than a fresh type because `lang/types.mo` already
/// has exactly this shape and -- until this milestone -- had no user at
/// all: nothing outside its own declaration mentioned it. Reusing it keeps
/// one vocabulary for "a span in a file" across the parser, the checker and
/// the language server, and `Location.offset` is there for any consumer
/// that wants byte arithmetic back.
///
/// `path` is `Option.none` throughout: the parser is handed text, never a
/// filename. A consumer that knows the file fills it in.
///
/// No `Parse*` type appears here, per the section comment above.
pub struct LocatedDecls {
    decl_list : List Decl,
    spans : List SourceRange,
}

/// `decls_parser_located`'s sibling: the same located parse, plus one
/// `SourceRange` per declaration.
///
/// A SEPARATE entry point on purpose. The ranges cost a second
/// `resolve_offsets_in_file` pass over the declaration spans, and the
/// production parse must not pay for a feature only navigation reads.
/// Nothing here changes `decls_parser_located`, `locate_and_lower` or
/// `build_loc_table`: `decl_list` is built by calling exactly those, so a
/// caller can swap one entry point for the other and the terms do not move.
///
/// The ranges are PRE-EXPANSION, deliberately. `parse_all_decls` runs
/// `expand_decls` after lowering and this does not, because an outline
/// should show the declarations the user wrote rather than the ones a
/// macro generated -- and because expansion changes the declaration COUNT,
/// which would break the one-per-declaration alignment below.
///
/// That alignment is positional and rests on `lower_parse_decls` being a
/// 1:1 map (see `collect_decl_spans`'s own comment for the full statement
/// of the contract and the test that pins it).
#[partial]
pub def decls_parser_located_with_ranges (input : Text) : ParseResult Text LocatedDecls :=
    located_decls_with_ranges (Text.rest input) (cfg_filter_result CfgEnv.empty (decls_skip (skip_docstrings (skip_spaces input)) List.empty))

#[partial]
def located_decls_with_ranges (whole_file : String) (r : ParseResult Text (List ParseDecl))
    : ParseResult Text LocatedDecls :=
    match r {
        success rem ds => success rem (build_located_decls whole_file ds),
        fail e => fail e,
    }

#[partial]
def build_located_decls (whole_file : String) (ds : List ParseDecl) : LocatedDecls :=
    LocatedDecls.mk
        (lower_parse_decls (lower_ctx_locating (build_loc_table whole_file ds)) ds)
        (build_decl_ranges whole_file ds)

/// Resolve every span in the parse tree to a position, keyed back by
/// `start_rem` so lowering needs no arithmetic per node.
///
/// `resolve_offsets_in_file` wants ASCENDING absolute offsets, and this
/// comment used to claim pre-order collection delivers them: a span's
/// `start_rem` is a remaining length, so larger means earlier, and a
/// pre-order walk visits nodes left to right. **That is wrong**, and the
/// counterexample is every infix expression: `a + b` parses to
/// `app (app (+) a) b`, so pre-order reaches the operator node -- whose span
/// starts at the `+` -- before the operand `a` that precedes it in the
/// source. `lang/types.mo` inverts at span index 244 of 1469.
///
/// It cost 164x on the located parse, because `resolve_offsets_in_file`
/// silently fell back to rescanning the whole file per offset. That function
/// now sorts instead; see its own doc comment for the measurements. Nothing
/// here needs to change, but do not re-derive the false invariant.
#[partial]
pub def build_loc_table (whole_file : String) (ds : List ParseDecl) : HashMap String Location :=
    let total : I64 := String.length whole_file in
    let rems : List I64 := list_reverse (collect_decl_rems ds List.empty) in
    let resolved : List (Pair I64 Location) :=
        resolve_offsets_in_file whole_file (rems_to_offsets total rems List.empty) in
    rekey_by_rem total resolved str_map_empty

#[partial]
pub def rems_to_offsets (total : I64) (rems : List I64) (acc : List I64) : List I64 := match rems {
    List.empty => list_reverse acc,
    List.cons r rest => rems_to_offsets total rest (List.cons (total - r) acc),
}

#[partial]
pub def rekey_by_rem (total : I64) (pairs : List (Pair I64 Location)) (acc : HashMap String Location) : HashMap String Location :=
    match pairs {
        List.empty => acc,
        List.cons p rest => rekey_by_rem total rest (rekey_one total p acc),
    }

#[partial]
def rekey_one (total : I64) (p : Pair I64 Location) (acc : HashMap String Location) : HashMap String Location :=
    match p {
        Pair.pair off loc => str_map_insert (I64.to_string (total - off)) loc acc,
    }

// ─── Declaration ranges (what navigation reads) ────────────────────────
//
// A SECOND table, built by a SECOND resolve pass, reached only through
// `decls_parser_located_with_ranges` above. The production parse calls
// none of this.

/// Resolve every declaration's start and end to a position, keyed by
/// ABSOLUTE offset.
///
/// Keyed by offset rather than by `start_rem` -- which is what
/// `build_loc_table` keys the term table by -- because the two are read
/// back differently. A term's wrapper is fetched by the offset the
/// lowering pass is holding as a `start_rem`; a declaration's range is
/// read out in declaration order and has to name BOTH ends, and the
/// absolute offset is the one key both ends share.
///
/// Duplicate offsets are harmless, for the reason
/// `resolve_offsets_in_file` documents: resolution is a pure function of
/// (file, offset), so two entries for one offset carry equal locations and
/// the later `str_map_insert` writes back the same value.
#[partial]
def build_offset_loc_table (whole_file : String) (ds : List ParseDecl) : HashMap String Location :=
    let total : I64 := String.length whole_file in
    let offsets : List I64 := span_offsets total (collect_decl_spans ds List.empty) List.empty in
    index_by_offset (resolve_offsets_in_file whole_file offsets) str_map_empty

/// `(start_rem, end_rem)` -> absolute `[start, end)`.
///
/// Nothing reverses `collect_decl_spans`'s accumulator here:
/// `resolve_offsets_in_file` sorts internally, so the order it is handed
/// does not matter.
///
/// The `-1` guard is `parse_span_unknown`'s sentinel. `decl_at`/`pd_at`
/// stamp every top-level declaration, so it does not fire today -- but an
/// unknown span must contribute NOTHING rather than be inverted into
/// `total + 1`, which is a real offset resolving to a real location: a
/// silently wrong range, which is worse than a missing one.
#[partial]
def span_offsets (total : I64) (spans : List (Pair I64 I64)) (acc : List I64) : List I64 :=
    match spans {
        List.empty => acc,
        List.cons p rest => match p {
            Pair.pair s e => span_offsets total rest (span_offsets_one total s e acc),
        },
    }

#[partial]
def span_offsets_one (total : I64) (s : I64) (e : I64) (acc : List I64) : List I64 :=
    if I64.beq s -1 then acc
    else if I64.beq e -1 then List.cons (total - s) acc
    else List.cons (total - s) (List.cons (total - e) acc)

#[partial]
def index_by_offset (pairs : List (Pair I64 Location)) (acc : HashMap String Location) : HashMap String Location :=
    match pairs {
        List.empty => acc,
        List.cons p rest => match p {
            Pair.pair off loc => index_by_offset rest (str_map_insert (I64.to_string off) loc acc),
        },
    }

/// The one place a `HashMap String Location` turns into an answer.
///
/// `V` is pinned to `Location` in the signature rather than left to be
/// inferred per call site: `str_map_lookup` is generic in its value type,
/// and this file's own import notes carry the warning that generic map
/// dispatch can resolve to the wrong instance. One def with the type
/// written down removes the question.
#[partial]
def loc_at_offset (table : HashMap String Location) (off : I64) : Option Location :=
    str_map_lookup (I64.to_string off) table

#[partial]
def offset_loc_or (table : HashMap String Location) (off : I64) (fallback : Location) : Location :=
    match loc_at_offset table off {
        Option.some l => l,
        Option.none => fallback,
    }

/// One declaration's `SourceRange`. `fallback` stands in for an end that
/// did not resolve -- `Location.mk 0 1 1`, the start of the file, which
/// reads as "unknown" to a human without being a sentinel the resolver
/// could itself produce.
#[partial]
def span_range (total : I64) (table : HashMap String Location) (fallback : Location) (s : I64) (e : I64) : SourceRange :=
    SourceRange.mk (offset_loc_or table (total - s) fallback) (offset_loc_or table (total - e) fallback) Option.none

/// One range per span, accumulated in reverse: the caller reverses once.
#[partial]
def ranges_of_spans (total : I64) (table : HashMap String Location) (fallback : Location)
    (spans : List (Pair I64 I64)) (acc : List SourceRange) : List SourceRange :=
    match spans {
        List.empty => acc,
        List.cons p rest => match p {
            Pair.pair s e =>
                ranges_of_spans total table fallback rest (List.cons (span_range total table fallback s e) acc),
        },
    }

/// Every top-level declaration's range, in DECLARATION ORDER -- i.e.
/// element-for-element with `lower_parse_decls`'s output for the same `ds`.
///
/// The reversals cancel exactly: `collect_decl_spans` accumulates in
/// reverse, `ranges_of_spans` accumulates in reverse, and one
/// `list_reverse` is applied to each.
#[partial]
def build_decl_ranges (whole_file : String) (ds : List ParseDecl) : List SourceRange :=
    let total : I64 := String.length whole_file in
    let table : HashMap String Location := build_offset_loc_table whole_file ds in
    let spans : List (Pair I64 I64) := list_reverse (collect_decl_spans ds List.empty) in
    list_reverse (ranges_of_spans total table (Location.mk 0 1 1) spans List.empty)

#[partial]
pub def decls_skip (input : Text) (acc : List ParseDecl) : ParseResult Text (List ParseDecl) :=
    decls_try (decl_parser input) input acc

#[partial]
def decls_try (r : ParseResult Text ParseDecl) (orig : Text) (acc : List ParseDecl)
    : ParseResult Text (List ParseDecl) :=
    match r {
        success rem decl => decls_skip (skip_docstrings (skip_spaces rem)) (List.cons decl acc),
        // KNOWN GAP: on a real parse failure with content still remaining
        // (not true end-of-file), this silently stops and reports success
        // with whatever was accumulated so far — every declaration from
        // here to EOF is discarded with no diagnostic. A line-by-line
        // resync-and-continue fix was tried and reached much further into
        // real files, but it can misparse an orphaned inner line of a
        // broken multi-line construct (e.g. a class method whose own
        // signature also happens to be valid as a standalone top-level
        // def) as a spurious extra declaration — confirmed to regress
        // `slow_tests/typecheck_init_tests.mo` /
        // `slow_tests/typecheck_std_tests.mo` (12 tests). Reverted until
        // resync can be scoped to not leak decl_list from inside a construct
        // that failed as a whole (e.g. only resync at genuine top-level
        // keyword boundaries AND validate recovered decl_list don't reference
        // names that were never in scope at the top level).
        fail _ => success orig (list_reverse acc)
    }

/// A `decls_parser` twin that actually propagates a real failure instead
/// of silently truncating (`decls_try`'s own doc comment above explains
/// why the lenient version can't just be flipped to strict in place: a
/// resync-and-continue attempt at making truncation itself smarter
/// regressed 12 typecheck tests by leaking a misparsed inner line as a
/// spurious top-level decl). This is a SEPARATE function, not a
/// replacement, specifically so nothing that already depends on the
/// lenient behavior (`lang.module`'s scope-building, and by extension
/// most of this corpus's own test suite) breaks. `lang/json.mo`/
/// `lang/toml.mo`/`std/map.mo` were the real files motivating this split
/// in the first place — confirmed (2026-08-19) to now fully self-parse
/// with `decls_parser` too (see `slow_tests/parser_file_tests.mo`'s
/// `test_json_fully_parses`/`test_toml_fully_parses`/
/// `test_map_fully_parses`), but the strict twin stays regardless since
/// the lenient parser can still silently truncate on OTHER not-yet-
/// encountered constructs, and a real diagnostic on failure is worth
/// having independent of any specific file's current status. Used only
/// where a real diagnostic is actually wanted: `lang.module`'s
/// `try_parse_decls_strict`, wired into `cli/src/main.mo`'s CLI
/// compile-failure path.
#[partial]
def decls_parser_strict (input : Text) : ParseResult Text (List Decl) :=
    match decls_parser_strict_s input {
        success rem ds => success rem (surface_decls_to_legacy ds),
        fail e => fail e,
    }

/// `decls_parser_strict`'s surface half (`try_parse_decls_strict_diag` is
/// the S4 caller; the legacy entry above keeps its `List Decl` contract).
def decls_parser_strict_s (input : Text) : ParseResult Text (List DeclS) :=
    lower_decls_result_s (decls_skip_strict (skip_docstrings (skip_spaces input)) List.empty)

#[partial]
def decls_skip_strict (input : Text) (acc : List ParseDecl) : ParseResult Text (List ParseDecl) :=
    if Input.at_end input
    then success input (list_reverse acc)
    else decls_try_strict (decl_parser input) acc

#[partial]
def decls_try_strict (r : ParseResult Text ParseDecl) (acc : List ParseDecl) : ParseResult Text (List ParseDecl) :=
    match r {
        success rem decl => decls_skip_strict (skip_docstrings (skip_spaces rem)) (List.cons decl acc),
        fail e => fail e
    }

// Top-level declaration dispatcher

#[test]
def test_tag_hello : Bool :=
    match tag "hello" (Text.of_string "hello world") {
        success rem out => String.beq (Text.rest rem) " world",
        fail _ => false
    }

#[test]
def test_identifier_abc : Bool :=
    match identifier (Text.of_string "abc def") {
        success rem out => String.beq out "abc" && String.beq (Text.rest rem) " def",
        fail _ => false
    }

#[test]
def test_identifier_rejects_keyword : Bool :=
    match identifier (Text.of_string "def x") {
        success _ _ => false,
        fail _ => true
    }

#[test]
def test_identifier_rejects_digit_start : Bool :=
    match identifier (Text.of_string "123abc") {
        success _ _ => false,
        fail _ => true
    }

#[test]
def test_number_42 : Bool :=
    match number (Text.of_string "42 abc") {
        success rem out => I64.beq out 42 && String.beq (Text.rest rem) " abc",
        fail _ => false
    }

/// Regression test for suffixed numeric literals: `33u64` used to
/// mis-parse as juxtaposed application (`app (lit 33 i64) (var "u64")`)
/// since `number_term` only ever built a bare i64 literal and left the
/// suffix as trailing text — a wrong AST rather than a parse failure, so
/// no `success`/`fail`-only test could have caught it. See
/// `numeric_literal`'s doc comment (lang/parser/number.mo).
#[test]
def test_numeric_literal_suffix_u64 : Bool :=
    match numeric_literal (Text.of_string "33u64") {
        success rem out =>
            String.beq (Text.rest rem) "" && (match out.kind {
                ParseTermKind.lit lit_val => match lit_val {
                    ParseLiteral.num n suffix => I64.beq n 33 && (match suffix {
                        NumSuffix.u64 => true,
                        _ => false
                    }),
                    _ => false
                },
                _ => false
            }),
        fail _ => false
    }

/// Hex integer literal (`0xBADBEEF`) — see `numeric_literal_digits`'s
/// `0x`/`0X`-prefix try in `lang/parser/number.mo`.
#[test]
def test_numeric_literal_hex : Bool :=
    match numeric_literal (Text.of_string "0xBADBEEF") {
        success rem out =>
            String.beq (Text.rest rem) "" && (match out.kind {
                ParseTermKind.lit lit_val => match lit_val {
                    ParseLiteral.num n suffix => I64.beq n 195935983 && (match suffix {
                        NumSuffix.i64 => true,
                        _ => false
                    }),
                    _ => false
                },
                _ => false
            }),
        fail _ => false
    }

/// Uppercase `0X` prefix variant.
#[test]
def test_numeric_literal_hex_uppercase_prefix : Bool :=
    match numeric_literal (Text.of_string "0XFF") {
        success rem out =>
            String.beq (Text.rest rem) "" && (match out.kind {
                ParseTermKind.lit lit_val => match lit_val {
                    ParseLiteral.num n suffix => I64.beq n 255 && (match suffix {
                        NumSuffix.i64 => true,
                        _ => false
                    }),
                    _ => false
                },
                _ => false
            }),
        fail _ => false
    }

/// Hex literal with a numeric suffix (`0xFFu32`).
#[test]
def test_numeric_literal_hex_suffix : Bool :=
    match numeric_literal (Text.of_string "0xFFu32") {
        success rem out =>
            String.beq (Text.rest rem) "" && (match out.kind {
                ParseTermKind.lit lit_val => match lit_val {
                    ParseLiteral.num n suffix => I64.beq n 255 && (match suffix {
                        NumSuffix.u32 => true,
                        _ => false
                    }),
                    _ => false
                },
                _ => false
            }),
        fail _ => false
    }

/// Negative hex literal (`-0x10`) — same leading-`-` handling as decimal.
#[test]
def test_numeric_literal_hex_negative : Bool :=
    match numeric_literal (Text.of_string "-0x10") {
        success rem out =>
            String.beq (Text.rest rem) "" && (match out.kind {
                ParseTermKind.lit lit_val => match lit_val {
                    ParseLiteral.num n suffix => I64.beq n (0 - 16) && (match suffix {
                        NumSuffix.i64 => true,
                        _ => false
                    }),
                    _ => false
                },
                _ => false
            }),
        fail _ => false
    }

/// Regression test for float literals: `3.0` used to mis-parse through
/// the registered `.` infix operator (juxtaposed int-dot-int
/// application) rather than as one literal. Unsuffixed floats default
/// to f64 (mirrors `float_suffix_parser`'s default, itself mirroring the
/// Rust reference).
#[test]
def test_numeric_literal_float : Bool :=
    match numeric_literal (Text.of_string "3.0") {
        success rem out =>
            String.beq (Text.rest rem) "" && (match out.kind {
                ParseTermKind.lit lit_val => match lit_val {
                    ParseLiteral.flt text suffix => String.beq text "3.0" && (match suffix {
                        NumSuffix.f64 => true,
                        _ => false
                    }),
                    _ => false
                },
                _ => false
            }),
        fail _ => false
    }

#[test]
def test_numeric_literal_float_suffix : Bool :=
    match numeric_literal (Text.of_string "3.14f32") {
        success rem out =>
            String.beq (Text.rest rem) "" && (match out.kind {
                ParseTermKind.lit lit_val => match lit_val {
                    ParseLiteral.flt text suffix => String.beq text "3.14" && (match suffix {
                        NumSuffix.f32 => true,
                        _ => false
                    }),
                    _ => false
                },
                _ => false
            }),
        fail _ => false
    }

/// Regression test for negative literals — this language's only form of
/// unary minus (see `numeric_literal`'s doc comment for why there's no
/// separate unary-negation operator). Before this fix `atom_term` had no
/// way to parse a bare `-1` at all; `lang/parser.mo` and
/// `lang/elaborate.mo`'s own `sentinel := -1` couldn't be re-parsed by
/// the self-hosted parser.
#[test]
def test_numeric_literal_negative : Bool :=
    match numeric_literal (Text.of_string "-1") {
        success rem out =>
            String.beq (Text.rest rem) "" && (match out.kind {
                ParseTermKind.lit lit_val => match lit_val {
                    ParseLiteral.num n _suffix => I64.beq n (-1),
                    _ => false
                },
                _ => false
            }),
        fail _ => false
    }

/// Confirms the negative-literal fix doesn't break binary subtraction:
/// `a - 1` (spaced, the universal style for infix operators) must still
/// take the operator-application path, not get swallowed as `app a
/// (-1)` by `expr_rest_ws`'s juxtaposition-first attempt. The `-` must
/// be immediately followed by a digit with no whitespace to count as a
/// negative literal, so `"- 1"` (space before the digit) correctly
/// fails `numeric_literal` and falls through to operator parsing.
#[test]
def test_expr_subtraction_not_negative_literal : Bool :=
    match expression (Text.of_string "a - 1") {
        success rem out => String.beq (Text.rest rem) "" && term_is_app_not_lit out,
        fail _ => false
    }

#[partial]
def term_is_app_not_lit (t : ParseTerm) : Bool :=
    match t.kind {
        ParseTermKind.app _ _ => true,
        _ => false
    }

#[test]
def test_number_fail_empty : Bool :=
    match number (Text.of_string "abc") {
        success _ _ => false,
        fail _ => true
    }

#[test]
def test_alt_tag : Bool :=
    match (alt (tag "foo") (tag "bar")) (Text.of_string "foobar") {
        success rem out => String.beq out "foo" && String.beq (Text.rest rem) "bar",
        fail _ => false
    }

#[test]
def test_many1_single : Bool :=
    match many1 (tag "a") (Text.of_string "a") {
        success rem out => String.beq (Text.rest rem) "",
        fail _ => false
    }

#[test]
def test_many1_multiple : Bool :=
    match many1 (tag "a") (Text.of_string "aaab") {
        success rem out => String.beq (Text.rest rem) "b",
        fail _ => false
    }

#[test]
def test_many1_fail : Bool :=
    match many1 (tag "a") (Text.of_string "b") {
        success _ _ => false,
        fail _ => true
    }

#[test]
def test_do_empty : Bool :=
    match do_parser (Text.of_string "do { }") {
        success rem _ => String.beq (Text.rest rem) "",
        fail _ => false
    }

#[test]
def test_do_return : Bool :=
    match do_parser (Text.of_string "do { return 42 }") {
        success rem _ => String.beq (Text.rest rem) "",
        fail _ => false
    }

#[test]
def test_do_bind : Bool :=
    match do_parser (Text.of_string "do { let x <- m; return x }") {
        success rem _ => String.beq (Text.rest rem) "",
        fail _ => false
    }

#[test]
def test_do_let : Bool :=
    match do_parser (Text.of_string "do { let x := 1; return x }") {
        success rem _ => String.beq (Text.rest rem) "",
        fail _ => false
    }

#[test]
def test_do_expr : Bool :=
    match do_parser (Text.of_string "do { println 42; return 0 }") {
        success rem _ => String.beq (Text.rest rem) "",
        fail _ => false
    }

#[test]
def test_do_chain : Bool :=
    match do_parser (Text.of_string "do { let a <- f x; let b <- g a; return b }") {
        success rem _ => String.beq (Text.rest rem) "",
        fail _ => false
    }

#[test]
def test_do_desugar_structure : Bool :=
    // Verify desugaring produces the right Term structure
    // do { return x }  →  app (var sentinel Monad.pure) x
    // But x is unbound, so it's var(sentinel, named "x")
    match do_parser (Text.of_string "do { return x }") {
        success rem out =>
            // `do` is preserved as syntax now, so assert on the DESUGARED
            // form -- which is what this test was always about.
            match (lower_parse_term lower_ctx_bare out) {
                Term.app f a => String.beq (Text.rest rem) "",
                _ => false
            },
        fail _ => false
    }

#[partial]
def id_str (s : String) : String := s

#[partial]
def str_len (s : String) : I64 := String.length s

#[partial]
def always_tag_y (a : String) (input : Text) : ParseResult Text String := tag "y" input

#[test]
def test_map_parse_tag : Bool :=
    match map_parse id_str (tag "x") (Text.of_string "xy") {
        success rem out => String.beq out "x",
        fail _ => false
    }

#[test]
def test_map_parse_fail : Bool :=
    match map_parse id_str (tag "x") (Text.of_string "y") {
        success rem out => false,
        fail e => true
    }

// Was two near-duplicate tests (test_map_parse_simple/test_map_parse_mapped)
// on the same input through the same parser, neither checking the mapped
// output — merged into one that checks both the remaining input and the
// actual transformed value, exercising map_parse's polymorphism (String ->
// String vs String -> I64) with real signal instead of two weak copies.
#[test]
def test_map_parse_transforms_output : Bool :=
    match map_parse str_len identifier (Text.of_string "abc def") {
        success rem out => String.beq (Text.rest rem) " def" && I64.beq out 3,
        fail _ => false
    }

#[test]
def test_bind_parse : Bool :=
    match bind_parse (tag "x") always_tag_y (Text.of_string "xyz") {
        success rem out => String.beq (Text.rest rem) "z",
        fail _ => false
    }

#[test]
def test_bind_parse_fail_first : Bool :=
    match bind_parse (tag "x") always_tag_y (Text.of_string "abc") {
        success rem out => false,
        fail e => true
    }

#[test]
def test_bind_parse_fail_second : Bool :=
    match bind_parse (tag "x") always_tag_y (Text.of_string "xab") {
        success rem out => false,
        fail e => true
    }

#[test]
def test_alt_fold_first : Bool :=
    match alt_fold (List.cons (tag "a") (List.cons (tag "b") (List.cons (tag "c") List.empty))) (Text.of_string "abc") {
        success rem out => String.beq (Text.rest rem) "bc",
        fail _ => false
    }

#[test]
def test_alt_fold_second : Bool :=
    match alt_fold (List.cons (tag "x") (List.cons (tag "y") (List.cons (tag "z") List.empty))) (Text.of_string "y") {
        success rem out => String.beq (Text.rest rem) "",
        fail _ => false
    }

#[test]
def test_alt_fold_none : Bool :=
    match alt_fold (List.cons (tag "x") (List.cons (tag "y") List.empty)) (Text.of_string "abc") {
        success rem out => false,
        fail e => true
    }

#[test]
def test_preceded_by : Bool :=
    match preceded_by (tag "(") (tag "x") (Text.of_string "(x") {
        success rem out => String.beq (Text.rest rem) "",
        fail _ => false
    }

#[test]
def test_preceded_by_fail : Bool :=
    match preceded_by (tag "(") (tag "x") (Text.of_string "x") {
        success rem out => false,
        fail e => true
    }

#[test]
def test_terminated_by : Bool :=
    match terminated_by (tag "x") (tag ")") (Text.of_string "x)") {
        success rem out => String.beq (Text.rest rem) "",
        fail _ => false
    }

#[test]
def test_terminated_by_fail : Bool :=
    match terminated_by (tag "x") (tag ")") (Text.of_string "x(") {
        success rem out => false,
        fail e => true
    }

#[test]
def test_delimited_by : Bool :=
    match delimited_by (tag "(") (tag "x") (tag ")") (Text.of_string "(x)") {
        success rem out => String.beq (Text.rest rem) "",
        fail _ => false
    }

#[test]
def test_delimited_by_fail_open : Bool :=
    match delimited_by (tag "(") (tag "x") (tag ")") (Text.of_string "x)") {
        success rem out => false,
        fail e => true
    }

#[test]
def test_delimited_by_fail_close : Bool :=
    match delimited_by (tag "(") (tag "x") (tag ")") (Text.of_string "(x(") {
        success rem out => false,
        fail e => true
    }

#[test]
def test_separated_by_single : Bool :=
    match separated_by (tag ",") (tag "a") (Text.of_string "a") {
        success rem out => String.beq (Text.rest rem) "",
        fail _ => false
    }

#[test]
def test_separated_by_multi : Bool :=
    match separated_by (tag ",") (tag "a") (Text.of_string "a,a,a") {
        success rem out => String.beq (Text.rest rem) "",
        fail _ => false
    }

#[test]
def test_separated_by_empty : Bool :=
    match separated_by (tag ",") (tag "a") (Text.of_string "b") {
        success rem out => String.beq (Text.rest rem) "b",
        fail e => false
    }

#[test]
def test_opt_some : Bool :=
    match opt (tag "x") (Text.of_string "xy") {
        success rem out => match out {
            Option.some val => String.beq val "x",
            Option.none => false
        },
        fail _ => false
    }

#[test]
def test_opt_none : Bool :=
    match opt (tag "x") (Text.of_string "yz") {
        success rem out => match out {
            Option.some val => false,
            Option.none => String.beq (Text.rest rem) "yz"
        },
        fail _ => false
    }

#[test]
def test_ws0 : Bool :=
    match ws0 (Text.of_string "  abc") {
        success rem out => String.beq (Text.rest rem) "abc",
        fail _ => false
    }

#[test]
def test_ws0_empty : Bool :=
    match ws0 (Text.of_string "abc") {
        success rem out => String.beq (Text.rest rem) "abc",
        fail _ => false
    }

#[test]
def test_ws1 : Bool :=
    match ws1 (Text.of_string "  abc") {
        success rem out => String.beq (Text.rest rem) "abc",
        fail _ => false
    }

#[test]
def test_ws1_fail : Bool :=
    match ws1 (Text.of_string "abc") {
        success rem out => false,
        fail e => true
    }

// --- Position tracking tests (Phase 1.2) ---

#[test]
def test_new_span : Bool :=
    let span : LocatedSpan := new_span "hello" in
    let frag : String := span_fragment span in
    I64.beq (String.length frag) 5

#[test]
def test_new_span_location : Bool :=
    let span : LocatedSpan := new_span "x" in
    let loc : Location := span_location span in
    match loc {
        mk off line col => I64.beq off 0 && I64.beq line 1 && I64.beq col 1
    }

#[test]
def test_consume_no_newline : Bool :=
    let span : LocatedSpan := new_span "hello world" in
    let next : LocatedSpan := consume_span span 5 in
    let loc : Location := span_location next in
    match loc {
        mk off line col => I64.beq off 5 && I64.beq line 1 && I64.beq col 6
    }

#[test]
def test_consume_single_newline : Bool :=
    let span : LocatedSpan := new_span "a\nb" in
    let next : LocatedSpan := consume_span span 2 in
    let loc : Location := span_location next in
    match loc {
        mk off line col => I64.beq off 2 && I64.beq line 2 && I64.beq col 1
    }

#[test]
def test_consume_multi_newline : Bool :=
    let span : LocatedSpan := new_span "a\n\nb" in
    let next : LocatedSpan := consume_span span 3 in
    let loc : Location := span_location next in
    match loc {
        mk off line col => I64.beq off 3 && I64.beq line 3 && I64.beq col 1
    }

/// Regression test for the `advance_location` bug found while activating
/// this dead code for `location_of_remaining`: consuming *past* a
/// newline (not stopping exactly at one, unlike every existing test
/// above) used to reset column to 1 and then ignore every character
/// after the last newline entirely — `"a\nbc"` produced column 1
/// instead of the correct 3.
#[test]
def test_consume_newline_then_more_chars : Bool :=
    let span : LocatedSpan := new_span "a\nbcd" in
    let next : LocatedSpan := consume_span span 4 in
    let loc : Location := span_location next in
    match loc {
        mk off line col => I64.beq off 4 && I64.beq line 2 && I64.beq col 3
    }

#[test]
def test_location_of_remaining_no_consumption : Bool :=
    let loc : Location := location_of_remaining "hello world" "hello world" in
    match loc {
        mk off line col => I64.beq off 0 && I64.beq line 1 && I64.beq col 1
    }

#[test]
def test_location_of_remaining_single_line : Bool :=
    let loc : Location := location_of_remaining "def add (a) : I64" ") : I64" in
    match loc {
        mk off line col => I64.beq off 10 && I64.beq line 1 && I64.beq col 11
    }

#[test]
def test_location_of_remaining_multi_line : Bool :=
    let loc : Location := location_of_remaining "def f :=\n  bad" "bad" in
    match loc {
        mk off line col => I64.beq off 11 && I64.beq line 2 && I64.beq col 3
    }

/// `location_of_remaining` must correctly account for a multi-byte
/// character already consumed when computing the column of what's left
/// — the same UTF-8 codepoint-vs-byte distinction `utf8_char_width`
/// fixed for scanning itself (lang/parser/combinators.mo).
#[test]
def test_location_of_remaining_utf8 : Bool :=
    let loc : Location := location_of_remaining "// — x" "x" in
    match loc {
        // "// — " is 5 *characters* (the em dash is 3 bytes but 1
        // character) even though it's 7 bytes, so column 6 (1-indexed),
        // not the byte-count-derived 8.
        mk off line col => I64.beq off 7 && I64.beq line 1 && I64.beq col 6
    }

#[test]
def test_span_fragment_after_consume : Bool :=
    let span : LocatedSpan := new_span "hello world" in
    let next : LocatedSpan := consume_span span 6 in
    let rest : String := span_fragment next in
    String.beq rest "world"

// ─── Recorded spans ────────────────────────────────────────────────────
//
// `span_text` reads a recorded span back out of the source it came from,
// so each of these asserts the exact substring a construct claims to
// cover — which is the property that matters for a diagnostic and the
// one an off-by-one would break invisibly.

#[partial]
def span_text_of_term (r : ParseResult Text ParseTerm) (src : String) : String :=
    match r {
        success _ t => span_text src t.span,
        fail _ => "<parse failed>",
    }

#[test]
def test_span_covers_atom_only : Bool :=
    // The atom stops at `foo`; the rest of the line is not its extent.
    String.beq (span_text_of_term (atom_term (Text.of_string "foo bar")) "foo bar") "foo"

#[test]
def test_span_covers_whole_application : Bool :=
    String.beq (span_text_of_term (expression (Text.of_string "f x y")) "f x y") "f x y"

#[test]
def test_span_covers_infix_from_left_operand : Bool :=
    // Nothing threads the start of `a` down to where the `+` application
    // is built — `pt_from` reads it back off the left operand's own span.
    String.beq (span_text_of_term (expression (Text.of_string "a + b")) "a + b") "a + b"

/// A parenthesised expression's span includes its parentheses: that is
/// what was written at this position.
#[test]
def test_span_covers_parens : Bool :=
    String.beq (span_text_of_term (atom_term (Text.of_string "(a + b)")) "(a + b)") "(a + b)"

/// The compound's span must not overwrite its operands'. `a + b` builds
/// `app (app (var "+") a) b`, so two `app` layers down on the left is
/// the original `a` atom, which has to still claim just `a`.
#[test]
def test_span_of_nested_operand_is_its_own : Bool :=
    match expression (Text.of_string "foo + 1") {
        success _ t =>
            match t.kind {
                ParseTermKind.app f _ =>
                    match f.kind {
                        ParseTermKind.app _ lhs => String.beq (span_text "foo + 1" lhs.span) "foo",
                        _ => false,
                    },
                _ => false,
            },
        fail _ => false,
    }

/// Multi-byte source: spans are byte lengths throughout, so a span
/// recorded after an em dash still slices back to exactly its construct.
#[test]
def test_span_after_multibyte_char : Bool :=
    let src : String := "// — comment\nfoo" in
    // The comment is skipped BEFORE parsing, exactly as `decls_skip` does
    // -- `expression` itself skips whitespace only. The span is still
    // measured against the full `src`, which is the whole point: both
    // remainders are suffixes of the same string, so the byte arithmetic
    // has to survive the 3-byte em dash sitting in the skipped part.
    String.beq (span_text_of_term (expression (skip_docstrings (skip_spaces (Text.of_string src)))) src) "foo"

// --- The located parser -----------------------------------------------
//
// `decls_parser_located` is the only entry point that builds `Term.ctx`
// wrappers. These assert its contract directly, because the end-to-end
// signal (a DWARF line table) does not move until codegen consumes them --
// so without these, "wrappers are being built" and "wrappers are silently
// not being built" look identical.

/// A def body lowered through the located parser carries a position, and
/// it is the position of the BODY, not of the `def` line.
#[test]
def test_located_parser_records_a_position : Bool :=
    // `1` sits on line 2, column 5; `def` is on line 1.
    match decls_parser_located (Text.of_string "def f : I64 :=\n    1\n") {
        success _ ds => first_def_body_at ds 2,
        fail _ => false,
    }

/// The plain parser records nothing -- the `--debug` gate is structural,
/// and this is what says so.
#[test]
def test_plain_parser_records_nothing : Bool :=
    match decls_parser (Text.of_string "def f : I64 :=\n    1\n") {
        success _ ds => first_def_body_unlocated ds,
        fail _ => false,
    }

#[partial]
def first_def_body_at (ds : List Decl) (want_line : I64) : Bool := match ds {
    List.empty => false,
    List.cons d _ => decl_body_line_is d want_line,
}

#[partial]
def decl_body_line_is (d : Decl) (want_line : I64) : Bool := match d {
    Decl.def_d def_ => term_loc_line_is def_.term want_line,
    _ => false,
}

#[partial]
def term_loc_line_is (t : Term) (want_line : I64) : Bool := match term_loc t {
    Option.some loc => I64.beq loc.line want_line,
    Option.none => false,
}

#[partial]
def first_def_body_unlocated (ds : List Decl) : Bool := match ds {
    List.empty => false,
    List.cons d _ => decl_body_unlocated d,
}

#[partial]
def decl_body_unlocated (d : Decl) : Bool := match d {
    Decl.def_d def_ => term_is_unlocated def_.term,
    _ => false,
}

#[partial]
def term_is_unlocated (t : Term) : Bool := match term_loc t {
    Option.some _ => false,
    Option.none => true,
}

/// `(n : I64) -> Vec n` BINDS `n` over its body. This is the only arrow
/// in the grammar that binds. `Term.pi` carries the name on its `Binder`
/// now (R2a), but the parse stage still records it separately in
/// `ParseTermKind.pi`'s `arg_name`, because what lowering needs is not the
/// name alone but the fact that the SOURCE wrote one -- which is what
/// decides whether `n` resolves to index 0 rather than `sentinel`.
///
/// Regression test in the literal sense: this branch shipped without it
/// and dropped the binder. Nothing else caught that -- the 251 parser
/// tests and `slow_tests/parser_file_tests.mo` assert parse SUCCESS, and
/// the term still parses fine with `n` silently unbound. The corpus hit
/// is real: `init/prelude.mo`'s `Eq.rec (A : Sort 1) (a : A)
/// (P : (b : A) -> Eq A a b -> Sort 1)` loses `b`.
// --- do-notation desugaring order regression -------------------------
//
// Moved here from `lang/tests/types_tests.mo` when desugaring moved into
// lowering, and strengthened on the way: it used to hand-build a
// `List DoStmt` of ready-made `Term`s, which could only check the SHAPE
// of the fold. Driving it from source text checks the thing that
// actually broke -- the de Bruijn indices the fold produces.

/// Desugaring folds in SOURCE order: the first `let x <- e1` is the
/// OUTERMOST `bind`, and the statements after it sit inside its lambda.
/// That is the only ordering that keeps a later statement's reference to
/// an earlier binding INSIDE that binding's binder. Reversing the fold
/// (a real past bug) put the last statement outermost and left `x`'s own
/// reference outside `x`'s binder -- a spurious out-of-range `bound_var`.
///
/// Here `e1` is free (`sentinel`) and the second statement references
/// `x`, so the outermost bind's value must be the FREE `e1`, never the
/// bound `x`.
#[test]
def test_do_desugars_in_source_order : Bool :=
    match do_parser (Text.of_string "do { let x <- e1; x }") {
        success _ out => do_outer_bind_value_is_free (lower_parse_term lower_ctx_bare out),
        fail _ => false,
    }

/// The continuation's own reference to `x` must resolve to index 0: it
/// sits directly under the lambda the `bind` introduces. This is the
/// half that a shape-only assertion could not see.
#[test]
def test_do_bound_name_resolves_in_continuation : Bool :=
    match do_parser (Text.of_string "do { let x <- e1; x }") {
        success _ out => do_continuation_var_idx (lower_parse_term lower_ctx_bare out) 0,
        fail _ => false,
    }

#[partial]
def do_outer_bind_value_is_free (t : Term) : Bool :=
    match t {
        Term.app bind_app _lam => do_bind_app_value_is_free bind_app,
        _ => false,
    }

#[partial]
def do_bind_app_value_is_free (bind_app : Term) : Bool :=
    match bind_app {
        Term.app _head value => dep_pi_var_idx value sentinel,
        _ => false,
    }

#[partial]
def do_continuation_var_idx (t : Term) (want : I64) : Bool :=
    match t {
        Term.app _bind_app lam_term => do_lam_body_var_idx lam_term want,
        _ => false,
    }

#[partial]
def do_lam_body_var_idx (lam_term : Term) (want : I64) : Bool :=
    match lam_term {
        Term.lam _dbg _typ body => dep_pi_var_idx body want,
        _ => false,
    }

#[test]
def test_dep_pi_binds_its_own_name : Bool :=
    match type_expression (Text.of_string "(n : I64) -> Vec n") {
        success _ out => dep_pi_body_arg_idx (lower_parse_term lower_ctx_bare out) 0,
        fail _ => false,
    }

/// The de Bruijn index of the argument in a pi body of the shape
/// `Term.pi _ (Term.app _ (Term.var i _))`. Nested patterns are not
/// supported, hence the ladder.
#[partial]
def dep_pi_body_arg_idx (t : Term) (want : I64) : Bool :=
    match t {
        Term.pi _ _arg ret => dep_pi_app_arg_idx ret want,
        _ => false,
    }

#[partial]
def dep_pi_app_arg_idx (ret : Term) (want : I64) : Bool :=
    match ret {
        Term.app _f a => dep_pi_var_idx a want,
        _ => false,
    }

#[partial]
def dep_pi_var_idx (a : Term) (want : I64) : Bool :=
    match a {
        Term.var i _ => I64.beq i want,
        _ => false,
    }

/// R2a' — a `def`'s DECLARED signature is dependent when it says it is.
/// `build_param_pi_chain` folds `def pick (A : Type) (a : A) : A` into
/// `Term.pi A (Sort Type) (Term.pi a (var 0) (var 1))`: the first
/// parameter is bound by the OUTER pi, so the return type refers to it at
/// index 1 from inside the inner pi's body, and the second parameter's own
/// type at index 0 from its own domain. Before R2a' the fold had no names
/// to pass — `pt_pi` hardcoded `Option.none` — so every parameter type and
/// the return type lowered at depth 0 and this mention resolved to
/// `sentinel`, a free variable that `elaborate_type` then auto-generalized
/// into an unrelated implicit.
///
/// This is sigma-types A4, and it is the half of R2 whose evidence cannot
/// be "the error counts are unchanged": it changes RESOLUTION, so it needs
/// a pin that fails when the name is dropped. Reverting
/// `Option.some pname` to `Option.none` in `build_param_pi_chain` makes
/// this pin report `sentinel` instead of 1.
#[test]
def test_param_pi_chain_binds_earlier_params : Bool :=
    match def_parser (Text.of_string "def pick (A : Type) (a : A) : A := a") {
        success _ d => List.any (fn (ld : Decl) => def_sig_ret_var_idx ld 1) (lower_parse_decl lower_ctx_bare d),
        fail _ => false,
    }

/// The return type of a lowered `def`'s signature chain, reached as
/// `Term.pi _ _ (Term.pi _ _ ret)`. No field ACCESS on the `Def` inside a
/// `#[test]` def — that form miscompiles (the def takes the field's own
/// LLVM type); the struct pattern is what the neighbouring
/// destructured-param test uses for the same reason. All seven fields are
/// spelled rather than left to `..`, which would bind each discarded
/// field's name into scope.
def def_sig_ret_var_idx (d : Decl) (want : I64) : Bool :=
    match d {
        Decl.def_d def_ =>
            match def_ {
                Def.mk {
                    name := _dname,
                    typ := sig,
                    term := _dterm,
                    constraints := _dcons,
                    attrs := _dattrs,
                    vis := _dvis,
                    params := _dparams,
                } => sig_inner_ret_var_idx sig want,
            },
        _ => false,
    }

def sig_inner_ret_var_idx (t : Term) (want : I64) : Bool :=
    match t {
        Term.pi _b1 _arg1 inner => sig_ret_var_idx inner want,
        _ => false,
    }

def sig_ret_var_idx (t : Term) (want : I64) : Bool :=
    match t {
        Term.pi _b2 _arg2 ret => dep_pi_var_idx ret want,
        _ => false,
    }

/// The dependent arrow's span must start at its own `(`, not at the
/// inner type after `(n : `. A span that starts mid-construct is not
/// reported as unknown, so a consumer cannot tell it from a real one.
#[test]
def test_dep_pi_span_starts_at_the_paren : Bool :=
    let src : String := "(n : I64) -> Vec n" in
    String.beq (span_text_of_term (type_expression (Text.of_string src)) src) src

#[test]
def test_decl_span_covers_declaration : Bool :=
    let src : String := "def f : I64 := 1" in
    match decl_parser (Text.of_string src) {
        success _ d => String.beq (span_text src d.span) src,
        fail _ => false,
    }

/// The second of two declarations: its span must start at its own text,
/// not at the file. A `Location`-level twin of this used to exist over
/// `decls_parser_with_locs`; when that dead projection was removed this
/// became the sole guard, which is the right level anyway -- the span is
/// what `build_loc_table` actually reads.
#[test]
def test_decl_span_second_decl_starts_at_itself : Bool :=
    let src : String := "def a : I64 := 1\n\ndef b : I64 := 2" in
    match decls_skip (skip_docstrings (skip_spaces (Text.of_string src))) List.empty {
        // Nested patterns are not supported by this parser, so the tail
        // is destructured by a second match rather than `cons _ (cons ..)`.
        success _ ds =>
            match ds {
                List.cons _ rest => second_decl_span_is src rest,
                List.empty => false,
            },
        fail _ => false,
    }

#[partial]
def second_decl_span_is (src : String) (rest : List ParseDecl) : Bool :=
    match rest {
        List.cons second _ => String.beq (span_text src second.span) "def b : I64 := 2",
        List.empty => false,
    }

// ─── Sort forms: `Prop`, `Pred`, `Type`, `Sort N`, `Sort u` ────────────
//
// Before this, none of these were syntax: `Sort`/`Prop`/`Type`/`Pred` were
// registered as `Term.hole`-signatured free variables (`add_builtin_*`,
// lang/scope.mo), so `Sort 1` parsed as an ordinary APPLICATION of the
// global `Sort` to the literal `1`, checked by `type_check_app` --
// permissive by construction, because the callee's signature is
// `Term.hole`. That made the Type-in-Type hole W1.0/W1.2 closed
// UNREACHABLE from source: the same shape built internally as
// `Term.sort (SortLevel.concrete 1)` is rejected, but
// `def bad : Sort 1 := Sort 1` in text was
// accepted. Measured fail-first, before this change:
//   `def bad : Sort 1 := Sort 1`  -> ACCEPTED (must be refused)
//   `def bad2 : Prop := Prop`     -> ACCEPTED (must be refused)
//   `def u : Sort 2 := Sort 1`    -> accepted (correct, must stay)
//
// The levels mirror the Rust reference's own keyword table exactly
// (`known_sort_keyword_level`, rust/core/src/core_unify.rs: `"Prop" | "Pred" =>
// Some(0)`, `"Type" => Some(1)`), so the two compilers cannot disagree
// about what `Type` denotes even though only the self-hosted one
// implements the rest of universe polymorphism.
//
// `Sort N` and `Sort u` each have an arm of their own
// (`sort_form_sort_num`, `sort_form_sort_var`); the level-variable arm is
// what gives `SortLevel.var` a parse-level representation at all. The two
// arms' own docs below carry the ordering and fall-through details.
//
// WHERE the hook sits is load-bearing. These parsers are deliberately NOT
// entries in `atom_parsers` (whose own comment records that its
// alternation order is correctness-critical); they are reached from
// `variable_try_path`'s failure branch, after `path_variable` has already
// declined. Three things fall out of that:
//   - `Type.foo`/`Sort.foo` stay dotted PATH references, because
//     `path_variable` is tried first and succeeds on them, so the keyword
//     rule never sees them. Rejecting a following `.` in the boundary
//     check would be the wrong fix: the dotted path is the more specific
//     reading of the two.
//   - every position that already calls `variable` gets the new forms,
//     with NO alternation-order change anywhere. There are three:
//     `atom_parsers`, `macro_call_decl_arg_alt`, and `struct_update_try`.
//   - `tag_keyword` (not `tag`) supplies the word boundary, so an ordinary
//     identifier that merely STARTS with a keyword -- `TypeAlias`,
//     `Sortish`, `Proper` -- still parses as a variable. It also means
//     these stay out of `kw_list` (lang/parser/core.mo), which is what
//     keeps them usable as plain names.
#[partial]
def sort_form_parser (input : Text) : ParseResult Text ParseTerm :=
    alt_fold [sort_form_prop, sort_form_pred, sort_form_type, sort_form_sort] input

#[partial]
def sort_form_prop (input : Text) : ParseResult Text ParseTerm :=
    sort_form_prop_kw (tag_keyword "Prop" input)

#[partial]
def sort_form_prop_kw (r : ParseResult Text String) : ParseResult Text ParseTerm :=
    match r {
        success rem _ => success rem (pt_sort (SortLevel.concrete 0)),
        fail e => fail e
    }

/// `Pred` is a plain alias for `Prop` -- level 0, same as the Rust
/// reference's own table.
#[partial]
def sort_form_pred (input : Text) : ParseResult Text ParseTerm :=
    sort_form_pred_kw (tag_keyword "Pred" input)

#[partial]
def sort_form_pred_kw (r : ParseResult Text String) : ParseResult Text ParseTerm :=
    match r {
        success rem _ => success rem (pt_sort (SortLevel.concrete 0)),
        fail e => fail e
    }

#[partial]
def sort_form_type (input : Text) : ParseResult Text ParseTerm :=
    sort_form_type_kw (tag_keyword "Type" input)

#[partial]
def sort_form_type_kw (r : ParseResult Text String) : ParseResult Text ParseTerm :=
    match r {
        success rem _ => success rem (pt_sort (SortLevel.concrete 1)),
        fail e => fail e
    }

#[partial]
def sort_form_sort (input : Text) : ParseResult Text ParseTerm :=
    sort_form_sort_kw (tag_keyword "Sort" input)

#[partial]
def sort_form_sort_kw (r : ParseResult Text String) : ParseResult Text ParseTerm :=
    match r {
        success rem _ => sort_form_sort_level (skip_spaces rem),
        fail e => fail e
    }

/// `Sort` takes a NUMERAL (`Sort 2`), a level VARIABLE (`Sort u`), or a
/// parenthesized level EXPRESSION (`Sort (max u v)`). The numeral is
/// tried first so every existing `Sort N` in the corpus takes exactly the
/// path it always took; only input that is not a numeral can reach the
/// other two arms.
///
/// A bare `Sort` with neither still falls through to the ordinary
/// variable path, because every arm fails and `variable_try_sort_alt`
/// discards this error -- that is what keeps the hole-typed `Sort`
/// global working as it did before any of this.
#[partial]
def sort_form_sort_level (rem : Text) : ParseResult Text ParseTerm :=
    sort_form_sort_num (number rem) rem

#[partial]
def sort_form_sort_num (r : ParseResult Text I64) (rem : Text) : ParseResult Text ParseTerm :=
    match r {
        success rest n => success rest (pt_sort (SortLevel.concrete n)),
        fail _ => sort_form_sort_paren (tag "(" rem) rem
    }

/// `Sort (…)`. The parenthesis is only consumed when its content is a
/// well-formed LEVEL expression and the `)` closes it; any other shape
/// leaves the whole sort form failing, so `Sort (anything else)` keeps
/// parsing exactly as it did before this arm existed (an application of
/// the `Sort` global), with no separate fallback needed.
#[partial]
def sort_form_sort_paren (r : ParseResult Text String) (rem : Text) : ParseResult Text ParseTerm :=
    match r {
        success rest _ => sort_form_sort_paren_level (sort_level_expr (skip_spaces rest)),
        fail _ => sort_form_sort_var (identifier rem)
    }

#[partial]
def sort_form_sort_paren_level (r : ParseResult Text SortLevel) : ParseResult Text ParseTerm :=
    match r {
        success rest l => sort_form_sort_paren_close (tag ")" (skip_spaces rest)) l,
        fail e => fail e
    }

#[partial]
def sort_form_sort_paren_close (r : ParseResult Text String) (l : SortLevel) : ParseResult Text ParseTerm :=
    match r {
        success rest _ => success rest (pt_sort l),
        fail e => fail e
    }

/// One level expression: `max <atom> <atom>` or a bare atom.
///
/// `max` is matched with `tag_keyword`, so `Sort (maxish u v)` is not a
/// level expression at all and keeps the pre-existing application
/// reading. The operands are ATOMS, and an atom may itself be a
/// parenthesized level expression, which is what makes
/// `Sort (max (max u v) w)` parse.
///
/// `Sort (u + 1)` has no production here; `SortLevel.succ` stays
/// internally synthesized (`type_check_sort_full`) for now.
#[partial]
def sort_level_expr (input : Text) : ParseResult Text SortLevel :=
    sort_level_try_max (tag_keyword "max" input) input

#[partial]
def sort_level_try_max (r : ParseResult Text String) (orig : Text) : ParseResult Text SortLevel :=
    match r {
        success rem _ => sort_level_max_left (sort_level_atom (skip_spaces rem)) (skip_spaces rem),
        fail _ => sort_level_atom orig
    }

#[partial]
def sort_level_max_left (r : ParseResult Text SortLevel) (after_max : Text) : ParseResult Text SortLevel :=
    match r {
        success rem left => sort_level_max_right left (sort_level_atom (skip_spaces rem)),
        fail e => fail e
    }

/// A `max` whose left operand is missing is not a level expression; the
/// `max` reading has already been committed to, so this fails rather than
/// re-reading the text as a bare atom.
#[partial]
def sort_level_max_right (left : SortLevel) (r : ParseResult Text SortLevel) : ParseResult Text SortLevel :=
    match r {
        success rem right => success rem (SortLevel.max left right),
        fail e => fail e
    }

#[partial]
def sort_level_atom (input : Text) : ParseResult Text SortLevel :=
    sort_level_atom_paren (tag "(" input) input

#[partial]
def sort_level_atom_paren (r : ParseResult Text String) (orig : Text) : ParseResult Text SortLevel :=
    match r {
        success rem _ => sort_level_atom_inner (sort_level_expr (skip_spaces rem)),
        fail _ => sort_level_atom_num (number orig) orig
    }

#[partial]
def sort_level_atom_inner (r : ParseResult Text SortLevel) : ParseResult Text SortLevel :=
    match r {
        success rest l => sort_level_atom_close (tag ")" (skip_spaces rest)) l,
        fail e => fail e
    }

#[partial]
def sort_level_atom_close (r : ParseResult Text String) (l : SortLevel) : ParseResult Text SortLevel :=
    match r {
        success rest _ => success rest l,
        fail e => fail e
    }

#[partial]
def sort_level_atom_num (r : ParseResult Text I64) (orig : Text) : ParseResult Text SortLevel :=
    match r {
        success rest n => success rest (SortLevel.concrete n),
        fail _ => sort_level_atom_var (identifier orig)
    }

#[partial]
def sort_level_atom_var (r : ParseResult Text String) : ParseResult Text SortLevel :=
    match r {
        success rest name => success rest (SortLevel.var (Identifier.id name)),
        fail e => fail e
    }

/// The level-variable arm. `identifier` already rejects reserved
/// keywords and validates the start character, so `Sort match` does not
/// become a level named `match`.
#[partial]
def sort_form_sort_var (r : ParseResult Text String) : ParseResult Text ParseTerm :=
    match r {
        success rest name =>
            success rest (pt_sort (SortLevel.var (Identifier.id name))),
        fail e => fail e
    }

#[partial]
def variable (input : Text) : ParseResult Text ParseTerm :=
    variable_try_qualified (qualified_variable input) input

#[partial]
def variable_try_qualified (r : ParseResult Text NameRef) (input : Text) : ParseResult Text ParseTerm :=
    match r {
        success rem nref => success rem (pt_var nref),
        fail _ => variable_try_path (name_path_variable input) input
    }

#[partial]
def variable_try_path (r : ParseResult Text NameRef) (input : Text) : ParseResult Text ParseTerm :=
    match r {
        success rem nref => success rem (pt_var nref),
        fail _ => variable_try_sort input
    }

/// The fallback once a dotted path has declined: one of the four sort
/// forms, else an ordinary identifier (which is what every one of them
/// was before W1.1b).
#[partial]
def variable_try_sort (input : Text) : ParseResult Text ParseTerm :=
    variable_try_sort_alt (sort_form_parser input) input

#[partial]
def variable_try_sort_alt (r : ParseResult Text ParseTerm) (input : Text) : ParseResult Text ParseTerm :=
    match r {
        success rem t => success rem t,
            fail _ => variable_got (identifier input)
    }

#[partial]
def variable_got (r : ParseResult Text String) : ParseResult Text ParseTerm :=
    match r {
        success rem out =>
            if String.beq out "_"
            then success rem pt_hole
            else success rem (pt_var (NameRef.nid (Identifier.id out))),
        fail e => fail e
    }

// ─── Canonical literal parser (Phase 10) ───────────────────────────────

// `numeric_literal` (lang.parser.numeric_literal) handles the full
// `[-]digits[.digits][suffix]` shape — int/float, sign, and suffix all
// in one parser. See its doc comment for why the sign lives here rather
// than as a separate unary-minus operator.
#[partial]
def literal_parser (input : Text) : ParseResult Text ParseTerm :=
    alt_fold [string_parse, numeric_literal] input

// Skip // and /// comment lines (consumed as whitespace). Named
// `skip_docstrings` for historical reasons (it originally only matched
// `///`), but a bare `tag "///"` left plain `//` header/inline comments
// unconsumed — anything from `//` onward would then hit `decl_parser` as
// if it were a declaration and fail, which (before `decls_try`'s
// resync fix) silently truncated the rest of the file's decl_list. Matching
// on `"//"` (a prefix of `"///"` too) skips both forms uniformly.
#[partial]
pub def skip_docstrings (input : Text) : Text :=
    skip_docstrings_block_try (skip_docstrings_try (tag "//" input) input) input

#[partial]
def skip_docstrings_try (r : ParseResult Text String) (orig : Text) : Text :=
    match r {
        success rem _ => skip_docstrings_eol (take_while is_not_newline rem) rem,
        fail _ => orig
    }

#[partial]
def skip_docstrings_eol (r : ParseResult Text String) (orig : Text) : Text :=
    let after_eol : Text := skip_spaces_match r orig in
    skip_docstrings_try_newline (tag "\n" after_eol) after_eol

#[partial]
def skip_docstrings_try_newline (r : ParseResult Text String) (orig : Text) : Text :=
    match r {
        success rem _ => skip_docstrings (skip_spaces rem),
        fail _ => orig
    }

// --- `/* ... */` block comments ---
//
// `skip_docstrings` originally only handled `//`/`///` line comments. A
// `/* ... */` block comment sitting anywhere `skip_docstrings` is used
// (between decls, in match arms, in def bodies, and -- via the
// list-literal comment-skip fix -- between list-literal elements) would
// leak through and break the following parse. Block comments are non-
// nesting (matching the Rust reference, `rust/core/src/parser.rs`); a missing
// closing `*/` consumes the rest of the input rather than emitting a
// confusing error deep in an unrelated decl, the same way an unterminated
// `//` line comment simply runs to EOF.

/// If the `//` line-comment branch consumed a comment (returned something
/// other than `orig`), keep its already-recursive result; otherwise fall
/// back to a `/* ... */` block comment. `String.beq after_line orig`
/// distinguishes "matched a `//` comment" from "no match" because
/// `skip_docstrings_try` returns `orig` unchanged on no match.
#[partial]
def skip_docstrings_block_try (after_line : Text) (orig : Text) : Text :=
    if I64.beq (Text.offset after_line) (Text.offset orig) then skip_docstrings_block orig else after_line

/// Skip a `/* ... */` block comment and then continue skipping any
/// following whitespace + comments. Returns `orig` unchanged when it does
/// not start with `/*` (mirroring `skip_docstrings_try`'s no-match
/// contract). `is_prefix` (rather than `tag`) is used so this stays a
/// plain `String -> String` skipper matching `skip_spaces`/`skip_docstrings`.
#[partial]
def skip_docstrings_block (input : Text) : Text :=
    skip_docstrings_block_body (Input.input_starts_with "/*" input) input

#[partial]
def skip_docstrings_block_body (starts_block : Bool) (orig : Text) : Text :=
    match starts_block {
        Bool.true => skip_docstrings (skip_spaces (skip_block_comment_end (Input.input_advance 2 orig))),
        Bool.false => orig
    }

/// Scan forward for the closing `*/` of a block comment, returning the
/// remainder after it. The leading `/*` has already been consumed by
/// `skip_docstrings_block_body`. `String.drop 1` advances one byte at a
/// time; this is safe for locating the ASCII `*/` even through multibyte
/// UTF-8 content (a continuation byte never equals `*` or `/`), and the
/// alternative (`String.to_list`/`String.get_char`) would be slower. On an
/// unterminated block comment, returns the empty string.
#[partial]
def skip_block_comment_end (input : Text) : Text :=
    if I64.beq (Input.input_len input) 0 then input
    else if Input.input_starts_with "*/" input then Input.input_advance 2 input
    else skip_block_comment_end (Input.input_advance 1 input)

// ─── Term atom ──────────────────────────────────────────────────────────

// ─── General `let ... in ...` term (previously do-block-only) ─────────
//
// `let name [: Type] := value in body` desugars to an immediately-
// applied lambda (`(fn name : Type => body) value`, mirroring the Rust
// reference's `lets()`/`let_term()`, rust/core/src/term.rs) — no new `Term`
// variant needed, this is purely a parser-level construction, same as
// `lambda_parser`'s own `fn`/`ꟛ`/`\` desugaring right below it.
//
// Previously `let` was ONLY ever recognized inside `do { }` blocks
// (`do_stmt_try_let` above) — as a general expression usable anywhere a
// term is expected (a def's body, inside `if`/`then`/`else` branches,
// inside match arms, ...) it was entirely unparseable by this
// self-hosted parser, despite being the single most common expression
// form in the whole corpus (including this very file's own source, and
// `lang/json.mo`/`lang/toml.mo`, whose truncated self-hosted parse this
// fix was found while chasing down). Multiple chained `let`s
// (`let a := 1 in let b := 2 in body`) fall out for free from ordinary
// recursion — `body` below is a general `expression`, which can itself
// be another `let_term_parser` match — matching how virtually all real
// code writes multi-binding lets anyway (one `let ... in` per line, not
// the Rust grammar's `many1`-per-single-`let` alternative shape).
#[partial]
def let_term_parser (input : Text) : ParseResult Text ParseTerm :=
    let_term_kw (tag "let" input)

#[partial]
def let_term_kw (r : ParseResult Text String) : ParseResult Text ParseTerm :=
    match r {
        success rem _ => let_term_name (identifier (skip_spaces rem)),
        fail e => fail e
    }

/// Tries `:=` (no type annotation) BEFORE `:` (annotation present) —
/// not the other way around. `:` is a literal prefix of `:=`, so
/// checking `:` first would wrongly "match" the leading colon of a
/// bare `:=` too (`tag ":" ":= 1"` succeeds, leaving `"= 1"` — which
/// then fails trying to parse `=` as a type expression). Trying `:=`
/// first is unambiguous either way: it only matches when there's
/// genuinely no annotation (`: T := v` doesn't start with the two
/// characters `:=`, so this attempt correctly fails and falls through).
#[partial]
def let_term_name (r : ParseResult Text String) : ParseResult Text ParseTerm :=
    match r {
        success rem name => let_term_try_assign_no_type (tag ":=" (skip_spaces rem)) rem (Identifier.id name),
        fail e => fail e
    }

#[partial]
def let_term_try_assign_no_type (r : ParseResult Text String) (orig : Text) (name : Identifier)
    : ParseResult Text ParseTerm :=
    match r {
        success rem _ => let_term_value (expression (skip_docstrings (skip_spaces rem))) name pt_hole,
        fail _ => let_term_try_type (tag ":" (skip_spaces orig)) orig name
    }

#[partial]
def let_term_try_type (r : ParseResult Text String) (orig : Text) (name : Identifier) : ParseResult Text ParseTerm :=
    match r {
        success rem _ => let_term_type (type_expression rem) name,
        fail e => fail (ParseError.custom "expected ':' or ':=' in let expression" (parse_error_remaining e))
    }

#[partial]
def let_term_type (r : ParseResult Text ParseTerm) (name : Identifier) : ParseResult Text ParseTerm :=
    match r {
        success rem typ => let_term_assign (tag ":=" (skip_spaces rem)) name typ,
        fail e => fail e
    }

#[partial]
def let_term_assign (r : ParseResult Text String) (name : Identifier) (typ : ParseTerm) : ParseResult Text ParseTerm :=
    match r {
        success rem _ => let_term_value (expression (skip_docstrings (skip_spaces rem))) name typ,
        fail e => fail (ParseError.custom "expected := in let expression" (parse_error_remaining e))
    }

#[partial]
def let_term_value (r : ParseResult Text ParseTerm) (name : Identifier) (typ : ParseTerm)
    : ParseResult Text ParseTerm :=
    match r {
        // Try `;` (multi-binding) before `in`: `let x := a; y := b in body`.
        // On `;`, parse another `name [: Type] := value` binding (without the
        // `let` keyword), then recurse. Each level wraps the body one
        // `Lam`/`App` deeper, matching the Rust host's `lets()`.
        success rem value =>
            let_term_semi (tag ";" (skip_docstrings (skip_spaces rem))) name typ value,
        fail e => fail e
    }

/// Try `;` for another binding; on failure, proceed to `in`.
#[partial]
def let_term_semi (r : ParseResult Text String) (name : Identifier) (typ : ParseTerm) (value : ParseTerm) : ParseResult Text ParseTerm :=
    match r {
        success rem _ =>
            let_term_wrap_rest (let_rest_name (identifier (skip_spaces rem))) name typ value,
        fail e =>
            let_term_in (tag "in" (skip_docstrings (skip_spaces (parse_error_remaining e)))) name typ value
    }

/// Wrap a recursive binding-parse result: `App(Lam(name, inner), value)`.
#[partial]
def let_term_wrap_rest (r : ParseResult Text ParseTerm) (name : Identifier) (typ : ParseTerm) (value : ParseTerm) : ParseResult Text ParseTerm :=
    match r {
        success rem inner =>
            let lam : ParseTerm := pt_lam name typ inner in
            success rem (pt_app lam value),
        fail e => fail e
    }

// ─── Subsequent let bindings (no `let` keyword) ───────────────────────
// `let x := a; y := b; z := c in body` desugars to
//   `App(Lam(x, App(Lam(y, App(Lam(z, body), c)), b)), a)`.
// Each `;` triggers a recursive `let_rest_name`; the result is wrapped
// by `let_term_wrap_rest` at each level.

#[partial]
def let_rest_name (r : ParseResult Text String) : ParseResult Text ParseTerm :=
    match r {
        success rem name =>
            let_rest_assign (tag ":=" (skip_spaces rem)) rem (Identifier.id name),
        fail e => fail e
    }

#[partial]
def let_rest_assign (r : ParseResult Text String) (orig : Text) (name : Identifier) : ParseResult Text ParseTerm :=
    match r {
        success rem _ =>
            let_rest_value (expression (skip_docstrings (skip_spaces rem))) name pt_hole,
        fail _ => let_rest_type (tag ":" (skip_spaces orig)) orig name
    }

#[partial]
def let_rest_type (r : ParseResult Text String) (orig : Text) (name : Identifier) : ParseResult Text ParseTerm :=
    match r {
        success rem _ =>
            let_rest_type_done (type_expression rem) name,
        fail e => fail (ParseError.custom "expected ':' or ':=' in let expression" (parse_error_remaining e))
    }

#[partial]
def let_rest_type_done (r : ParseResult Text ParseTerm) (name : Identifier) : ParseResult Text ParseTerm :=
    match r {
        success rem typ =>
            let_rest_assign_typed (tag ":=" (skip_spaces rem)) name typ,
        fail e => fail e
    }

#[partial]
def let_rest_assign_typed (r : ParseResult Text String) (name : Identifier) (typ : ParseTerm)
    : ParseResult Text ParseTerm :=
    match r {
        success rem _ =>
            let_rest_value (expression (skip_docstrings (skip_spaces rem))) name typ,
        fail e => fail (ParseError.custom "expected := in let expression" (parse_error_remaining e))
    }

#[partial]
def let_rest_value (r : ParseResult Text ParseTerm) (name : Identifier) (typ : ParseTerm)
    : ParseResult Text ParseTerm :=
    match r {
        success rem value =>
            let_rest_semi (tag ";" (skip_docstrings (skip_spaces rem))) name typ value,
        fail e => fail e
    }

/// After a subsequent value, try `;` for another binding or `in` for the body.
#[partial]
def let_rest_semi (r : ParseResult Text String) (name : Identifier) (typ : ParseTerm) (value : ParseTerm) : ParseResult Text ParseTerm :=
    match r {
        success rem _ =>
            let_term_wrap_rest (let_rest_name (identifier (skip_spaces rem))) name typ value,
        fail e =>
            let_rest_in (tag "in" (skip_docstrings (skip_spaces (parse_error_remaining e)))) name typ value
    }

#[partial]
def let_rest_in (r : ParseResult Text String) (name : Identifier) (typ : ParseTerm) (value : ParseTerm) : ParseResult Text ParseTerm :=
    match r {
        success rem _ =>
            let_rest_body (expression (skip_docstrings (skip_spaces rem))) name typ value,
        fail e => fail (ParseError.custom "expected 'in' in let expression" (parse_error_remaining e))
    }

#[partial]
def let_rest_body (r : ParseResult Text ParseTerm) (name : Identifier) (typ : ParseTerm) (value : ParseTerm) : ParseResult Text ParseTerm :=
    match r {
        success rem body =>
            let lam : ParseTerm := pt_lam name typ body in
            success rem (pt_app lam value),
        fail e => fail e
    }

#[partial]
def let_term_in (r : ParseResult Text String) (name : Identifier) (typ : ParseTerm) (value : ParseTerm) : ParseResult Text ParseTerm :=
    match r {
        success rem _ => let_term_body (expression (skip_docstrings (skip_spaces rem))) name typ value,
        fail e => fail (ParseError.custom "expected 'in' in let expression" (parse_error_remaining e))
    }

#[partial]
def let_term_body (r : ParseResult Text ParseTerm) (name : Identifier) (typ : ParseTerm) (value : ParseTerm) : ParseResult Text ParseTerm :=
    match r {
        success rem body =>
            let lam_term : ParseTerm := pt_lam name typ body in
            success rem (pt_app lam_term value),
        fail e => fail e
    }

// ─── List literal (`[e1, e2, e3]`) ──────────────────────────────────────
//
// Desugars to `FromListLiteral.cons e1 (FromListLiteral.cons e2
// (FromListLiteral.cons e3 FromListLiteral.empty))` — a right fold using
// the `FromListLiteral` class's methods (`init/prelude.mo`), not the raw
// `List.cons`/`List.empty` constructors directly, exactly mirroring the
// Rust reference's `desugar_list_literal` (rust/core/src/parser.rs). Bracket
// syntax (`[`) was previously only ever recognized for class/instance
// `[Constraint A]` clauses (`class_try_constraints`/
// `instance_try_constraints`) — as a general term/expression, list
// literals were entirely unparseable by this self-hosted parser, despite
// being used constantly throughout the corpus (including this very
// file's own `op_table`/`decl_parsers`/`atom_parsers` list literals).
// `pt_var (NameRef.nid (Identifier.id "..."))` for a
// qualified free-variable reference mirrors `variable_try_path`'s own
// representation for a dotted path (`Foo.bar` as one joined
// `Identifier`, not a structured `ModulePath`) — the established
// convention elsewhere in this file, not a new one invented here.
#[partial]
def list_literal_parser (input : Text) : ParseResult Text ParseTerm :=
    list_literal_open (tag "[" input)

#[partial]
def list_literal_open (r : ParseResult Text String) : ParseResult Text ParseTerm :=
    match r {
        success rem _ =>
            let empty_acc : List ParseTerm := List.empty in
            // `skip_docstrings (skip_spaces rem)`, not bare `skip_spaces rem`
            // -- a `//`/`///` comment can sit right after `[` (before the first
            // element) just as it can between elements; this matches the
            // comment-aware whitespace skip used in match arms
            // (`match_case_args`/`match_case_arrow`) and `def` bodies.
            list_literal_elements (skip_docstrings (skip_spaces rem)) empty_acc,
        fail e => fail e
    }

#[partial]
def list_literal_elements (input : Text) (acc : List ParseTerm) : ParseResult Text ParseTerm :=
    match tag "]" input {
        success rem _ => success rem (build_list_literal (list_reverse acc)),
        fail _ => list_literal_element (expression input) acc
    }

#[partial]
def list_literal_element (r : ParseResult Text ParseTerm) (acc : List ParseTerm) : ParseResult Text ParseTerm :=
    match r {
        // `skip_docstrings (skip_spaces rem)` -- a `//`/`///` comment can sit
        // right after an element (before the comma/`]`), not only between
        // top-level decls; same convention as `match_case_arrow`.
        success rem elem => list_literal_sep (skip_docstrings (skip_spaces rem)) (List.cons elem acc),
        fail e => fail e
    }

/// A trailing comma before `]` is optional (`[1, 2, 3,]` and
/// `[1, 2, 3]` both valid) — mirrors the Rust reference's
/// `opt(char(','))`.
#[partial]
def list_literal_sep (input : Text) (acc : List ParseTerm) : ParseResult Text ParseTerm :=
    match tag "," input {
        // `skip_docstrings (skip_spaces rem)` -- a `//`/`///` comment can sit
        // right after `,` (before the next element). This is the fix for
        // `lang/parser/core.mo`'s `op_table`, whose inline `//` comments
        // between list elements (lines 65-74, 80-81) left bare `skip_spaces`
        // unable to skip them, so `op_table` failed to parse and `decls_try`
        // truncated `core.mo` at that point, dropping every def after
        // `op_chars` (notably `is_empty`, the last def). Same convention as
        // `match_case_arrow`/`def`-body comment skipping.
        success rem _ => list_literal_elements (skip_docstrings (skip_spaces rem)) acc,
        fail _ => list_literal_close (tag "]" input) acc
    }

#[partial]
def list_literal_close (r : ParseResult Text String) (acc : List ParseTerm) : ParseResult Text ParseTerm :=
    match r {
        success rem _ => success rem (build_list_literal (list_reverse acc)),
        fail e => fail e
    }

#[partial]
def build_list_literal (elems : List ParseTerm) : ParseTerm :=
    match elems {
        List.empty => pt_var (NameRef.nid (Identifier.id "FromListLiteral.empty")),
        List.cons e rest =>
            let cons_var : ParseTerm := pt_var (NameRef.nid (Identifier.id "FromListLiteral.cons")) in
            pt_app (pt_app cons_var e) (build_list_literal rest),
    }

/// Desugar a tuple literal's element list into right-nested `Pair.pair`
/// applications: `[a, b, c]` -> `Pair.pair a (Pair.pair b c)`. A single
/// element `[a]` yields just `a` (so `(a,)` and `(a)` both parse to `a`),
/// matching the Rust reference's `desugar_tuple_literal`
/// (rust/core/src/parser.rs:831-840). `Pair.pair` is the `Pair` inductive's
/// sole constructor (`init/prelude.mo:204`); the sentinel-var-with-dotted-
/// debug-name representation mirrors `build_list_literal`'s own
/// `FromListLiteral.cons` convention (and `variable_try_path`'s dotted-path
/// representation, see the comment on `build_list_literal` above).
#[partial]
def build_tuple_literal (elems : List ParseTerm) : ParseTerm :=
    match elems {
        List.empty => pt_hole,
        List.cons e rest =>
            match rest {
                List.empty => e,
                List.cons _ _ =>
                    let pair_var : ParseTerm := pt_var (NameRef.nid (Identifier.id "Pair.pair")) in
                    pt_app (pt_app pair_var e) (build_tuple_literal rest),
            },
    }

// ─── Struct-literal parser (`{ field := value, ... [: TypeExpr] }`) ────
//
// Mirrors the Rust reference's `struct_or_update_parser`/
// `struct_val_field_parser` (rust/core/src/parser.rs) — a bare `{` atom
// distinct from `struct`'s own DECLARATION syntax (`field : Type`, no
// `:=`) and from `do { ... }` (which requires the literal keyword `do`
// before its own `{`, so there's no grammar collision with a bare `{`
// atom here). `StructUpdate` (`{ base with field := v, ... }`, tried
// FIRST — see `struct_update_try` just below) IS implemented, parsing
// into a real `Literal.struct_update` — this comment used to say
// "deliberately not implemented", which was true when it was written
// but has since landed; `lang/typecheck/infer.mo`'s
// `type_check_struct_update` desugars it into an ordinary `Term.con`
// (mirroring plain struct literals, just below), so it compiles too.
#[partial]
def struct_lit_parser (input : Text) : ParseResult Text ParseTerm :=
    struct_lit_open (tag "{" input)

#[partial]
def struct_lit_open (r : ParseResult Text String) : ParseResult Text ParseTerm :=
    match r {
        success rem _ => struct_update_try (struct_update_base (skip_docstrings (skip_spaces rem))) rem,
        fail e => fail e
    }

/// The base of a `{ base with field := v }`: a bare identifier, or a
/// PARENTHESIZED expression.
///
/// `variable` alone was the whole rule, so the base could only ever be a
/// name -- `{ (Response.ok_text msg) with status := 400u16 }` did not fail
/// with a message about struct updates, it failed with
/// "did not fully parse", which reads like a paren-counting mistake
/// anywhere else in the file
/// (`plans/implementations/2026-10-04-struct-update-paren-base-fails-to-
/// parse.md`). Parens are the only way a call result can appear here at
/// all, since an unparenthesized application would swallow the `with`.
///
/// A failure here still backtracks: `struct_update_try`'s `fail` arm
/// re-parses from the `{` as an ordinary struct literal, which is what
/// keeps `{ x := 1 }` (whose first field name parses as a variable) working.
#[partial]
def struct_update_base (input : Text) : ParseResult Text ParseTerm :=
    match variable input {
        success rem base => success rem base,
        fail _ => paren_expr input,
    }

/// `{ base with field := value, ... }` is tried FIRST (mirrors the
/// reference's own `alt((parse_struct_update, ...))` ordering,
/// `struct_or_update_parser`, rust/core/src/parser.rs) — if `base` parses as
/// a variable but no literal `with` keyword follows, this is an
/// ordinary struct literal whose first field's NAME happens to also be
/// a valid bare variable reference (e.g. `{ x := 1 }`'s `x`); back off
/// entirely to `orig` (right after the opening `{`) and parse it as
/// such, discarding whatever `variable` matched.
#[partial]
def struct_update_try (r : ParseResult Text ParseTerm) (orig : Text) : ParseResult Text ParseTerm :=
    match r {
        success rem base => struct_update_with (tag "with" (skip_docstrings (skip_spaces rem))) base orig,
        fail _ =>
            let empty_acc : List ParseStructLitField := List.empty in
            struct_lit_fields (skip_docstrings (skip_spaces orig)) empty_acc,
    }

#[partial]
def struct_update_with (r : ParseResult Text String) (base : ParseTerm) (orig : Text) : ParseResult Text ParseTerm :=
    match r {
        success rem _ =>
            let empty_acc : List ParseStructLitField := List.empty in
            struct_update_fields (skip_docstrings (skip_spaces rem)) base empty_acc,
        fail _ =>
            let empty_acc : List ParseStructLitField := List.empty in
            struct_lit_fields (skip_docstrings (skip_spaces orig)) empty_acc,
    }

#[partial]
def struct_update_fields (input : Text) (base : ParseTerm) (acc : List ParseStructLitField)
    : ParseResult Text ParseTerm :=
    match struct_lit_field input {
        success rem field => struct_update_field_sep (skip_docstrings (skip_spaces rem)) base (List.cons field acc),
        fail _ => struct_update_finish input base (list_reverse acc)
    }

/// A trailing comma before the closing `}` is optional, same as
/// `struct_lit_field_sep`.
#[partial]
def struct_update_field_sep (input : Text) (base : ParseTerm) (acc : List ParseStructLitField) : ParseResult Text ParseTerm :=
    match tag "," input {
        success rem _ => struct_update_fields (skip_docstrings (skip_spaces rem)) base acc,
        fail _ => struct_update_finish input base (list_reverse acc)
    }

/// Unlike `struct_lit_close`, there is no trailing `: TypeExpr`
/// self-annotation for a struct update — `base`'s own type already
/// determines the result type. Mirrors `parse_struct_update`
/// (rust/core/src/parser.rs), which closes directly with `}`.
#[partial]
def struct_update_finish (input : Text) (base : ParseTerm) (fields : List ParseStructLitField) : ParseResult Text ParseTerm :=
    match tag "}" (skip_docstrings (skip_spaces input)) {
        success rem _ => success rem (pt_lit (ParseLiteral.struct_update base fields)),
        fail e => fail (ParseError.custom "expected } to close struct update" input)
    }

#[partial]
def struct_lit_fields (input : Text) (acc : List ParseStructLitField) : ParseResult Text ParseTerm :=
    match struct_lit_field input {
        success rem field => struct_lit_field_sep (skip_docstrings (skip_spaces rem)) (List.cons field acc),
        fail _ => struct_lit_close input (list_reverse acc)
    }

/// A trailing comma before the closing `}`/`:` is optional, same as the
/// list-literal parser's own `list_literal_sep`.
#[partial]
def struct_lit_field_sep (input : Text) (acc : List ParseStructLitField) : ParseResult Text ParseTerm :=
    match tag "," input {
        success rem _ => struct_lit_fields (skip_docstrings (skip_spaces rem)) acc,
        fail _ => struct_lit_close input (list_reverse acc)
    }

#[partial]
def struct_lit_field (input : Text) : ParseResult Text ParseStructLitField :=
    match identifier input {
        success rem name => struct_lit_field_eq (tag ":=" (skip_docstrings (skip_spaces rem))) (Identifier.id name),
        fail e => fail e
    }

#[partial]
def struct_lit_field_eq (r : ParseResult Text String) (name : Identifier) : ParseResult Text ParseStructLitField :=
    match r {
        success rem _ => struct_lit_field_val (expression (skip_docstrings (skip_spaces rem))) name,
        fail e => fail e
    }

#[partial]
def struct_lit_field_val (r : ParseResult Text ParseTerm) (name : Identifier) : ParseResult Text ParseStructLitField :=
    match r {
        success rem value => success rem (ParseStructLitField.mk name value),
        fail e => fail e
    }

/// After the field list: an optional `: TypeExpr` self-annotation, then
/// the mandatory closing `}`.
#[partial]
def struct_lit_close (input : Text) (fields : List ParseStructLitField) : ParseResult Text ParseTerm :=
    match tag ":" (skip_docstrings (skip_spaces input)) {
        success rem _ => struct_lit_type_name (type_expression (skip_docstrings (skip_spaces rem))) fields,
        fail _ =>
            let none_typ : Option ParseTerm := Option.none in
            struct_lit_finish input fields none_typ
    }

#[partial]
def struct_lit_type_name (r : ParseResult Text ParseTerm) (fields : List ParseStructLitField)
    : ParseResult Text ParseTerm :=
    match r {
        success rem typ => struct_lit_finish rem fields (Option.some typ),
        fail e => fail e
    }

#[partial]
def struct_lit_finish (input : Text) (fields : List ParseStructLitField) (type_name : Option ParseTerm) : ParseResult Text ParseTerm :=
    match tag "}" (skip_docstrings (skip_spaces input)) {
        success rem _ => success rem (pt_lit (ParseLiteral.struct_lit fields type_name)),
        fail e => fail (ParseError.custom "expected } to close struct literal" input)
    }

// ─── Recording source positions ────────────────────────────────────────
//
// A span is recorded at the two points every parsed construct passes
// through -- `atom_term` for terms, `decl_parser` for declarations --
// and NOT at the ~77 individual `pt_*`/`pd_*` construction sites. Both
// of those are handed the input at exactly the point their construct
// begins and hand back the remainder where it ends, so both ends of the
// span are already in hand there and no threading is needed.
//
// Most individual construction sites could not do this even if each
// were edited: they sit in continuation helpers (`type_dep_body`,
// `struct_lit_fields_end`, ...) whose own `input` parameter is somewhere
// in the MIDDLE of the construct being built, so stamping there would
// record a confidently wrong position. Sites that genuinely cannot see
// their own start keep `parse_span_unknown` -- a wrong location is worse
// for debugging than an absent one, and `parse_span_is_unknown` lets a
// consumer tell the two apart.
//
// The one shape that needs neither is a compound built bottom-up from
// an already-located left operand (application, infix, arrow): `pt_from`
// reads the start back off that operand. See its doc comment in
// `lang/types.mo`.

#[partial]
def term_at (input : Text) (r : ParseResult Text ParseTerm) : ParseResult Text ParseTerm :=
    match r {
        success rem t => success rem (pt_at input rem t.kind),
        fail e => fail e,
    }

#[partial]
def decl_at (input : Text) (r : ParseResult Text ParseDecl) : ParseResult Text ParseDecl :=
    match r {
        success rem d => success rem (pd_at input rem d.kind),
        fail e => fail e,
    }

/// The source text a span covers. A `ParseSpan` stores remaining-input
/// LENGTHS, so recovering the text means converting both ends back
/// against the full source: the start offset is `total - start_rem` and
/// the length is `start_rem - end_rem`. Byte-exact, which is what makes
/// it a usable assertion over multi-byte source too.
#[partial]
def span_text (whole_file : String) (sp : ParseSpan) : String :=
    let total : I64 := String.length whole_file in
    let start : I64 := I64.sub total sp.start_rem in
    String.slice (String.drop start whole_file) 0 (I64.sub sp.start_rem sp.end_rem)

/// Every atom -- variable, literal, `match`, `if`, `do`, lambda, list
/// and struct literal, and a parenthesised expression -- reaches the
/// grammar through here, so this single stamp locates all eleven
/// `atom_parsers` plus the two fallbacks. A parenthesised expression's
/// span deliberately INCLUDES its parentheses: that is the extent of the
/// atom as written, and the inner expression is not what appeared at
/// this position.
#[partial]
def atom_term (input : Text) : ParseResult Text ParseTerm :=
    term_at input (atom_term_unlocated input)

#[partial]
def atom_term_unlocated (input : Text) : ParseResult Text ParseTerm :=
    match alt_fold (atom_parsers) input {
        success rem out => success rem out,
        fail _ =>
            match lambda_parser input {
                success rem out => success rem out,
                fail _ => paren_expr input
            }
    }

// ─── `quote { <term> }` (syntax as data) ────────────────────────────────
//
// Mirrors the Rust reference's `quote_parser` (rust/core/src/parser.rs):
// `"quote"` keyword, mandatory whitespace, `{`, one full (unrestricted)
// term, `}`. Parsing/representation only -- see `Term.quote_`'s own doc
// comment in lang/types.mo for what's deliberately NOT done here yet
// (no expansion, `unquote` resolution, or hygiene). `quote` is already
// a reserved word in this parser's own keyword list (`kw_list`,
// lang/parser/core.mo) -- `identifier` (lang/parser/identifier.mo)
// already rejects it, so there's no ambiguity between this atom and a
// bare-`quote`-named variable to worry about; nothing needed here
// beyond adding the new atom parser itself.
#[partial]
def quote_term_parser (input : Text) : ParseResult Text ParseTerm :=
    quote_term_kw (tag "quote" input)

#[partial]
def quote_term_kw (r : ParseResult Text String) : ParseResult Text ParseTerm :=
    match r {
        success rem _ => quote_term_ws1 (ws1 rem),
        fail e => fail e
    }

#[partial]
def quote_term_ws1 (r : ParseResult Text String) : ParseResult Text ParseTerm :=
    match r {
        success rem _ => quote_term_open (tag "{" rem),
        fail e => fail e
    }

#[partial]
def quote_term_open (r : ParseResult Text String) : ParseResult Text ParseTerm :=
    match r {
        success rem _ => quote_term_body (expression (skip_spaces rem)),
        fail e => fail e
    }

#[partial]
def quote_term_body (r : ParseResult Text ParseTerm) : ParseResult Text ParseTerm :=
    match r {
        success rem t => quote_term_finish (tag "}" (skip_spaces rem)) t rem,
        fail e => fail e
    }

#[partial]
def quote_term_finish (r : ParseResult Text String) (t : ParseTerm) (orig : Text) : ParseResult Text ParseTerm :=
    match r {
        success rem _ => success rem (pt_quote_ t),
        fail e => fail (ParseError.custom "expected } to close quote" orig)
    }

// ─── Term-position `name!` (`foo!`, `foo! 1 2`) ─────────────────────────
//
// Mirrors the Rust reference's `macro_call` (rust/core/src/parser.rs):
// `identifier` immediately (no space) followed by `!`. Produces
// `Term.var_macro` -- see that variant's own doc comment in
// lang/types.mo. `foo! 1 2` then falls out of the ordinary
// application-of-atoms machinery already in this file for free, once
// `foo!` itself parses as one atom -- no separate application-level
// change needed, unlike the reference's own `application` parser
// (which explicitly lists `macro_call` as a function-head alternative
// alongside `variable`) purely because self-hosted's own atom-then-
// juxtaposed-application loop already treats every atom uniformly this
// way.
//
// MUST be tried before `variable ctx` in `atom_parsers` below -- this
// is the one place in the whole metaprogramming-grammar plan where
// alternation order is load-bearing for *correctness*, not just style.
// `variable ctx` alone would happily match just `foo` on input
// `foo! 1 2`, leaving `! 1 2` unconsumed -- which the operator-
// precedence climber would then try (and typically fail, or worse,
// silently misparse against some unrelated `!`-prefixed grammar) to
// consume as a trailing infix operator, rather than this atom ever
// getting a chance to recognize the whole `foo!` token. See this
// file's own `test_macro_call_term_ordering_hazard_is_real` for a
// standalone repro proving this isn't a hypothetical.
#[partial]
def macro_call_term (input : Text) : ParseResult Text ParseTerm :=
    macro_call_term_name (identifier input)

#[partial]
def macro_call_term_name (r : ParseResult Text String) : ParseResult Text ParseTerm :=
    match r {
        success rem name => macro_call_term_bang (tag "!" rem) name,
        fail e => fail e
    }

#[partial]
def macro_call_term_bang (r : ParseResult Text String) (name : String) : ParseResult Text ParseTerm :=
    match r {
        success rem _ => success rem (pt_var_macro (NameRef.nid (Identifier.id name))),
        fail e => fail e
    }

// ─── Term-position `f #Named.Instance args` (dict override hint) ────────
//
// A `#` in EXPRESSION position is otherwise unbound (`#` only starts
// decl-level `#[...]`/`#![]` attributes), so this atom stakes no claim
// against any existing grammar. The callee is parsed by `variable`
// itself (the same qualified/dotted/sort-fallback chain every bare
// variable goes through), then a `#` and a dotted identifier run name
// the instance to dispatch through. Emitted as ONE atom
// `app <callee> (dict_hint <name>)` so the hint rides the application
// spine as its first argument -- exactly where the dict-resolution pass
// expects dictionary arguments -- and `f #My.Ord xs` then applies `xs`
// (and everything after) through the ordinary juxtaposition loop for
// free, the same way `foo! 1 2` does (`macro_call_term`, above).
//
// MUST be tried before `variable` in `atom_parsers` below: `variable`
// alone would match just `f` on input `f #My.Ord x`, leaving
// `#My.Ord x` unconsumed -- the same alternation-order hazard as
// `macro_call_term` (see its own comment and
// `test_macro_call_term_ordering_hazard_is_real`).
//
// The hint has no semantics of its own: the checker's app path strips
// and validates the marker arguments (`try_type_check_def_call`,
// lang/typecheck/infer.mo), and the dict-resolution pass uses the named
// instance instead of carrier matching (`resolve_class_calls_decls`,
// lang/scope.mo).
#[partial]
def dict_hint_term (input : Text) : ParseResult Text ParseTerm :=
    dict_hint_var (variable input) input

#[partial]
def dict_hint_var (r : ParseResult Text ParseTerm) (input : Text) : ParseResult Text ParseTerm :=
    match r {
        success rem t => dict_hint_hash (tag "#" (skip_spaces rem)) t,
        fail e => fail e
    }

/// The callee must be a bare variable atom -- `dict_hint_var` ran
/// `variable`, which also answers sort forms (`Sort u`) and `_`; those
/// are not hintable callees.
#[partial]
def dict_hint_hash (r : ParseResult Text String) (callee : ParseTerm) : ParseResult Text ParseTerm :=
    match r {
        success rem _ => dict_hint_name (dotted_identifier (skip_spaces rem)) callee,
        fail e => fail e
    }

/// `dotted_identifier`'s success remainder is the rest of the input; the
/// name is the JOINED dotted string, the same spelling a named
/// instance's own name is stored as (`instance_try_named` above).
#[partial]
def dict_hint_name (r : ParseResult Text (List String)) (callee : ParseTerm) : ParseResult Text ParseTerm :=
    match r {
        success rem ids =>
            success rem (pt_app callee (pt_dict_hint (Identifier.id (join_dotted_identifiers ids)))),
        fail e => fail e
    }

/// Does the term contain the `__hint_<name>` marker var anywhere? The
/// lowered marker is a sentinel var, so a shallow walk suffices.
#[partial]
def term_has_hint_name (t : Term) (nm : String) : Bool :=
    match t {
        Term.var _ dbg =>
            match dbg {
                DebugName.named id => String.beq (show_identifier id) nm,
                DebugName.unnamed => false,
            },
        Term.app f a => term_has_hint_name f nm || term_has_hint_name a nm,
        Term.lam _ _ b => term_has_hint_name b nm,
        _ => false,
    }

/// `f #Named.Instance x` lowers to `(f marker) x` -- the marker rides the
/// innermost argument slot, the one spelling the checker's app path and
/// the dict pass peel back off the spine's head.
#[test]
def test_dict_hint_lowers_to_marker_arg : Bool :=
    match decls_parser (Text.of_string "def pick (x : I64) : String := show #ShowB x") {
        success _ ds =>
            match ds {
                List.cons d _ =>
                    match d {
                        Decl.def_d df => term_has_hint_name df.term "__hint_ShowB",
                        _ => false,
                    },
                List.empty => false,
            },
        fail _ => false
    }

/// A dotted instance name stays joined: the hint names
/// `My.Ord`, not `My` applied to `Ord`.
#[test]
def test_dict_hint_keeps_dotted_name : Bool :=
    match decls_parser (Text.of_string "def q (x : I64) : String := show #My.Ord x") {
        success _ ds =>
            match ds {
                List.cons d _ =>
                    match d {
                        Decl.def_d df => term_has_hint_name df.term "__hint_My.Ord",
                        _ => false,
                    },
                List.empty => false,
            },
        fail _ => false
    }

/// A `#` NOT following a variable callee is not a hint: no atom accepts
/// it, so the strict decl parse fails rather than silently dropping it.
#[test]
def test_dict_hint_requires_variable_callee : Bool :=
    match decls_parser_strict (Text.of_string "def q : I64 := #Solo") {
        success _ _ => false,
        fail _ => true,
    }

#[partial]
def atom_parsers : List (Text -> ParseResult Text ParseTerm) :=
    // `raw_string_parse` MUST be tried before `variable ctx`: `r` is a valid
    // identifier, so without this `r"..."` / `r#"..."#` would have `r`
    // consumed as a bare variable and the juxtaposition-application loop
    // (`expr_climb_rest` -> `atom_term`) would then parse the opening `"...`
    // as an ordinary string literal applied to `r` (`App(r, "...")`).
    // `raw_string_parse` fails fast for anything not starting with `r"` /
    // `r#"`, so a real identifier named `r` or `regex` falls through to
    // `variable ctx` unchanged.
    //
    // `do_parser` wires do-notation blocks (`do { ... }`) into the generic
    // expression grammar -- without it, `do { ... }` is only reachable via
    // a *keyword-less* bare `{ ... }` special case in a def/instance-method
    // body (see `def_body_block_or_none`/`instance_method_body_block_or_expr`),
    // never as a nested expression (an if/then/else branch, a match-arm
    // body, or an explicit `:= do { ... }` def body) -- see
    // `plans/bootstrapping/self-hosted-compiler.md` for the corpus impact
    // this had (137 real `do {` usages across cli/src/main.mo and
    // lang/module.mo, all previously unparseable).
    [raw_string_parse, char_literal, quote_term_parser, macro_call_term, dict_hint_term, variable, literal_parser, match_parser, if_parser, do_parser, let_term_parser, list_literal_parser, struct_lit_parser]

// ─── Field-pattern match-case grammar (`plans/implementations/
// struct-field-destructuring.md`'s Phase 6) ─────────────────────────────
//
// `{ field, other := binder, .. }` -- shared by the bare (`{ ... } =>
// ...`) and named-constructor (`ConsName { ... } => ...`) match-case
// forms below. Mirrors the Rust reference's `struct_pattern_parser`
// (`rust/core/src/parser.rs`).

#[partial]
def field_pattern_item (input : Text) : ParseResult Text FieldPatternEntry :=
    field_pattern_item_name (identifier input)

#[partial]
def field_pattern_item_name (r : ParseResult Text String) : ParseResult Text FieldPatternEntry :=
    match r {
        success rem name => field_pattern_item_rename (tag ":=" (skip_spaces rem)) (Identifier.id name) rem,
        fail e => fail e
    }

/// Punned (`x`, no `:=`) vs. renamed (`x := px`) -- mirrors
/// `field_pattern_item`'s own Rust reference twin exactly: on no `:=`,
/// resume from `orig` (right after the field name) with `binder ==
/// name`.
#[partial]
def field_pattern_item_rename (r : ParseResult Text String) (name : Identifier) (orig : Text) : ParseResult Text FieldPatternEntry :=
    match r {
        success rem _ => field_pattern_item_binder (identifier (skip_spaces rem)) name,
        fail _ => success orig (FieldPatternEntry.mk name name)
    }

#[partial]
def field_pattern_item_binder (r : ParseResult Text String) (name : Identifier) : ParseResult Text FieldPatternEntry :=
    match r {
        success rem binder => success rem (FieldPatternEntry.mk name (Identifier.id binder)),
        fail e => fail e
    }

/// `{` field_pattern_item,* (`,`? `..`)? `}` -- `separated_by` alone
/// (not `many1`) since `{ }` (destructuring a zero-field constructor) is
/// legal, matching a zero-param constructor's existing `mk =>` pattern.
#[partial]
def field_pattern_parser (input : Text) : ParseResult Text FieldPattern :=
    field_pattern_open (tag "{" (skip_spaces input))

#[partial]
def field_pattern_open (r : ParseResult Text String) : ParseResult Text FieldPattern :=
    match r {
        success rem _ => field_pattern_fields (skip_spaces rem),
        fail e => fail e
    }

#[partial]
def field_pattern_fields (input : Text) : ParseResult Text FieldPattern :=
    match separated_by (tag ",") (preceded_by ws0 field_pattern_item) input {
        success rem fields => field_pattern_close rem fields,
        fail e => fail e
    }

/// After the field list (`separated_by`'s own trailing-comma-tolerant
/// stop point, see its doc comment), try a trailing `..` before the
/// closing `}`.
#[partial]
def field_pattern_close (input : Text) (fields : List FieldPatternEntry) : ParseResult Text FieldPattern :=
    field_pattern_try_rest (tag ".." (skip_spaces input)) input fields

#[partial]
def field_pattern_try_rest (r : ParseResult Text String) (orig : Text) (fields : List FieldPatternEntry) : ParseResult Text FieldPattern :=
    match r {
        success rem _ => field_pattern_final_close (tag "}" (skip_spaces rem)) fields true,
        fail _ => field_pattern_final_close (tag "}" (skip_spaces orig)) fields false
    }

#[partial]
def field_pattern_final_close (r : ParseResult Text String) (fields : List FieldPatternEntry) (rest : Bool) : ParseResult Text FieldPattern :=
    match r {
        success rem _ => success rem (FieldPattern.mk fields rest),
        fail e => fail e
    }

/// Each entry's `binder`, in written order -- the names a field-pattern
/// case's own `MatchCase.args`/`ctx`-extension use (mirrors
/// `id_list_of`'s own role for the ordinary positional form).
#[partial]
def field_pattern_binder_names (fp : FieldPattern) : List Identifier :=
    match fp { FieldPattern.mk fields _ => field_pattern_entries_binders fields }

#[partial]
def field_pattern_entries_binders (entries : List FieldPatternEntry) : List Identifier :=
    match entries {
        List.empty => List.empty,
        List.cons e rest =>
            match e { FieldPatternEntry.mk _ binder => List.cons binder (field_pattern_entries_binders rest) },
    }

// ─── Canonical match case parser (Phase 9) ─────────────────────────────
//
// Three alternatives, tried in order, no ambiguity: bare-`{`-first
// (starts on `{`, distinct from the other two which both start on an
// identifier); then named+brace vs. named+positional, which diverge
// right after the constructor name (`{` vs. an identifier or `=>`).
// Mirrors the Rust reference's own three-alternative `match_case_parser`
// (`rust/core/src/parser.rs`) exactly, adapted to this file's hand-written
// CPS style (an explicit try-then-fall-through step per alternative,
// rather than `nom`'s automatic `alt` backtracking).

#[partial]
def match_case_parser (input : Text) : ParseResult Text ParseMatchCase :=
    match_case_try_bare_field_pattern (field_pattern_parser (skip_docstrings (skip_spaces input))) (skip_docstrings (skip_spaces input))

#[partial]
def match_case_try_bare_field_pattern (r : ParseResult Text FieldPattern) (orig : Text)
    : ParseResult Text ParseMatchCase :=
    match r {
        success rem fp =>
            let bare_name : Identifier := Identifier.id "" in
            match_case_field_pattern_arrow (tag "=>" (skip_docstrings (skip_spaces rem))) bare_name fp,
        fail _ => match_case_name (match_case_name_parts (skip_docstrings (skip_spaces orig)))
    }

/// `a::AType.mk` / `a::AType` as a qualified path: the `::`-chain split at
/// its last segment (module half first), each half re-split on `.`.
pub def parse_qualified_path_test (s : String) : Option (Pair ModulePath NamePath) :=
    match qualified_variable (Text.of_string s) {
        success rem nref =>
            match nref {
                NameRef.nqn qn => Option.some (Pair.pair qn.qmod qn.qname),
                _ => Option.none,
            },
        fail _ => Option.none,
    }

#[partial]
def match_case_field_pattern_arrow (r : ParseResult Text String) (name : Identifier) (fp : FieldPattern) : ParseResult Text ParseMatchCase :=
    match_case_field_pattern_arrow_typed r name fp Option.none

#[partial]
def match_case_field_pattern_arrow_typed (r : ParseResult Text String) (name : Identifier) (fp : FieldPattern)
    (owner : Option NamePath) : ParseResult Text ParseMatchCase :=
    match r {
        success rem _ =>
            let binders : List Identifier := field_pattern_binder_names fp in
            match_case_field_pattern_body_typed (expression (skip_docstrings (skip_spaces rem))) name binders fp owner,
        fail e => fail e
    }

#[partial]
def match_case_field_pattern_body (r : ParseResult Text ParseTerm) (name : Identifier) (binders : List Identifier) (fp : FieldPattern) : ParseResult Text ParseMatchCase :=
    match_case_field_pattern_body_typed r name binders fp Option.none

#[partial]
def match_case_field_pattern_body_typed (r : ParseResult Text ParseTerm) (name : Identifier) (binders : List Identifier)
    (fp : FieldPattern) (owner : Option NamePath) : ParseResult Text ParseMatchCase :=
    match r {
        success rem body =>
            let some_fp : Option FieldPattern := Option.some fp in
            success (match_case_tail rem) (ParseMatchCase.mk name binders body some_fp owner),
        fail e => fail e
    }

/// A match case's constructor name, in either spelling:
///
///   * `AType.mk`    -- dotted, owner-qualified
///   * `a::AType.mk` -- module- AND owner-qualified
///   * `mk`          -- bare
///
/// Returns the constructor's own names plus its OWNER (the type, with any
/// written module qualifier) when a qualifier was written. A `::` prefix is
/// the ONLY way to name the owner across modules: `dotted_identifier` stops
/// at the first `::` and the whole dotted chain is read first, so
/// `a::AType.mk` used to fail here with "expected `(`", and the dotted
/// qualifier was dropped -- two modules declaring the same type name could
/// not be destructured at all.
///
/// The owner EXCLUDES the constructor's own name: `a::AType.mk`'s owner is
/// `a::AType`, matching what `MatchCase.typ_name` holds everywhere else.
#[partial]
def match_case_name_parts (input : Text) : ParseResult Text (Pair (List String) (Option NamePath)) :=
    // A DOTTED chain is tried first, but only if no `::` follows it: the
    // dotted reader succeeds greedily on the FIRST segment of
    // `a::AType.mk`, leaving `::AType.mk` unparsed behind it (which then
    // surfaced as "expected `(`" at the leftover). A `::` after the chain
    // means the source is qualified, so hand it to the qualified reader.
    match dotted_identifier input {
        success rem ids =>
            match tag "::" rem {
                success _ _ => match_qualified_case_name input,
                fail _ => success rem (Pair.pair ids Option.none),
            },
        fail _ => match_qualified_case_name input,
    }

#[partial]
def match_qualified_case_name (input : Text) : ParseResult Text (Pair (List String) (Option NamePath)) :=
    match qualified_variable input {
        success rem nref =>
            match nref {
                NameRef.nqn qn =>
                    // The last segment of the `::` chain leads the NAME half,
                    // and the dotted tail after it is part of that name
                    // (`a::AType.mk` -> qname `[AType, mk]`), which
                    // `qualified_variable` itself already consumed.
                    match qn.qname {
                        NamePath.mk nids =>
                            let owner : NamePath :=
                                NamePath.mk (List.append (module_ids_of qn.qmod) (npath_init_of nids)) in
                            success rem (Pair.pair (List.map show_identifier nids) (Option.some owner)),
                    },
                _ => fail (ParseError.custom "not a qualified constructor" rem),
            },
        fail e => fail e,
    }

/// A `ModulePath`'s segments, for splicing onto a name path.
#[partial]
def module_ids_of (mp : ModulePath) : List Identifier :=
    match mp { ModulePath.mk ids => ids }

#[partial]
def npath_ids_of (np : NamePath) : List Identifier :=
    match np { NamePath.mk ids => ids }

/// Every segment but the last, in order.
#[partial]
def npath_init_of (ids : List Identifier) : List Identifier :=
    match ids {
        List.empty => List.empty,
        List.cons hd rest => match rest {
            List.empty => List.empty,
            List.cons _ _ => List.cons hd (npath_init_of rest),
        },
    }

#[partial]
def match_case_name (r : ParseResult Text (Pair (List String) (Option NamePath))) : ParseResult Text ParseMatchCase :=
    match r {
        success rem parts =>
            match parts {
                Pair.pair names owner =>
                    let name : Identifier := Identifier.id (list_last_or "" names) in
                    match_case_try_named_field_pattern_typed (field_pattern_parser rem) rem name owner,
            },
        fail e => fail e
    }

/// `ConsName { ... }` -- tried before the pre-existing positional form
/// (`match_case_args`/`match_case_arg_names`), which starts on the same
/// position (right after the constructor name) but never on a `{` --
/// `field_pattern_parser` itself fails cleanly and immediately on
/// anything else, so falling through to the unchanged positional path is
/// always safe.
#[partial]
def match_case_try_named_field_pattern (r : ParseResult Text FieldPattern) (orig : Text) (name : Identifier) : ParseResult Text ParseMatchCase :=
    match_case_try_named_field_pattern_typed r orig name Option.none

/// `match_case_try_named_field_pattern` carrying the constructor's written
/// owner (`a::AType` from `a::AType.mk`) through to the case it builds.
/// The owner is what tells two same-named types' constructors apart, so
/// dropping it here is what made a qualified pattern useless even once it
/// parsed.
#[partial]
def match_case_try_named_field_pattern_typed (r : ParseResult Text FieldPattern) (orig : Text)
    (name : Identifier) (owner : Option NamePath) : ParseResult Text ParseMatchCase :=
    match r {
        success rem fp =>
            match_case_field_pattern_arrow_typed
                (tag "=>" (skip_docstrings (skip_spaces rem))) name fp owner,
        fail _ =>
            // A guard's `if` sits exactly here, before the positional
            // binder list would try to parse it as an identifier. Report
            // it at the guard, not as a later `=>` failure.
            if is_guard_start (skip_spaces orig)
            then fail (ParseError.custom "match guards are not supported (write an `if` before the match, or a helper def)" (skip_spaces orig))
            else match_case_args_typed (match_case_arg_names orig) name owner
    }

/// Last element of a non-empty `List String`, or `default` if empty.
#[partial]
def list_last_or (default : String) (xs : List String) : String := match xs {
    List.empty => default,
    List.cons x rest => if List.is_empty rest then x else list_last_or default rest,
}

/// The constructor's bound-variable names (`List.cons x rest => ...`
/// binds `x` and `rest`) — zero or more space-separated identifiers
/// before `=>`. Previously `many0 identifier (skip_spaces rem)` only
/// skipped whitespace ONCE, before the *first* identifier attempt, not
/// between each one `many0` itself tries — since `identifier` doesn't
/// skip its own leading whitespace, that meant any pattern with 2+
/// bound names (`List.cons x rest`, the single most common shape in
/// this entire codebase) could only ever parse the first one, silently
/// leaving " rest => ..." dangling and then failing at the `=>` tag
/// right after — this was a genuine self-hosted-parser blocker, not
/// specific to any one file (confirmed: `list_rev_loop`'s own canonical
/// `List.cons x rest => ...` pattern, straight out of lang/types.mo,
/// failed to parse via this self-hosted parser before this fix).
#[partial]
def match_case_arg_names (input : Text) : ParseResult Text (List String) :=
    match_case_arg_names_loop input List.empty

#[partial]
def match_case_arg_names_loop (input : Text) (acc : List String) : ParseResult Text (List String) :=
    match identifier (skip_spaces input) {
        success rem name => match_case_arg_names_loop rem (List.cons name acc),
        fail _ => success input (list_reverse acc)
    }

/// Whether the text starts with the `if` KEYWORD (a guard position).
/// `iffy` is an identifier, not a guard.
#[partial]
def is_guard_start (input : Text) : Bool :=
    match tag "if" input {
        success rem _ =>
            match Input.input_head rem {
                Option.some b =>
                    U8.beq b 32u8 || U8.beq b 9u8 || U8.beq b 10u8 || U8.beq b 13u8,
                Option.none => false,
            },
        fail _ => false,
    }

#[partial]
def match_case_args (r : ParseResult Text (List String)) (name : Identifier) : ParseResult Text ParseMatchCase :=
    match_case_args_typed r name Option.none

#[partial]
def match_case_args_typed (r : ParseResult Text (List String)) (name : Identifier)
    (owner : Option NamePath) : ParseResult Text ParseMatchCase :=
    match r {
        // `skip_docstrings (skip_spaces rem)` -- a comment can sit right
        // before `=>` too (documenting a case's binder args), not only
        // right after it (`match_case_arrow`'s own fix, above).
        success rem names =>
            if is_guard_start rem
            then fail (ParseError.custom "match guards are not supported (write an `if` before the match, or a helper def)" rem)
            else match_case_arrow_typed (tag "=>" (skip_docstrings (skip_spaces rem))) name (id_list_of names) owner,
        fail e => fail e
    }

#[partial]
def id_list_of (names : List String) : List Identifier :=
    match names {
        List.cons n rest => List.cons (Identifier.id n) (id_list_of rest),
        List.empty => List.empty,
    }

/// Extends `ctx` with `args` (via `lambda_extend_ctx` — same "last
/// name = innermost = index 0" fold `lambda_extend_ctx`'s own doc
/// comment describes, and the exact convention
/// `lang/typecheck/infer.mo`'s `prepend_holes`/`prepend_local_vars`
/// independently use when building the matching `LocalScope`/
/// `local_types` for typecheck — both sides have to agree on the same
/// ordering or a body reference resolves to the WRONG bound variable
/// instead of just failing loudly) before parsing the arm's body —
/// otherwise a match arm's body referencing its own bound names
/// (`mk name _ _ => name`, `examples/optics.mo`'s own `get_name`)
/// resolves `name` as an unbound free variable instead of a properly-
/// indexed bound one: it still PARSES (free-variable references are
/// never a parse error), but fails to self-hosted-typecheck.
#[partial]
def match_case_arrow (r : ParseResult Text String) (name : Identifier) (args : List Identifier) : ParseResult Text ParseMatchCase :=
    match_case_arrow_typed r name args Option.none

#[partial]
def match_case_arrow_typed (r : ParseResult Text String) (name : Identifier) (args : List Identifier)
    (owner : Option NamePath) : ParseResult Text ParseMatchCase :=
    match r {
        // `skip_docstrings (skip_spaces rem)`, not bare `skip_spaces rem`
        // -- a `//`/`///` comment right after `=>`, before the arm's body
        // expression (e.g. an inline comment documenting the branch about
        // to be taken), must be skipped like whitespace here too, same as
        // `match_cases_parse`'s own comment-between-arms fix elsewhere in
        // this file.
        success rem _ => match_case_body_typed (expression (skip_docstrings (skip_spaces rem))) name args owner,
        fail e => fail e
    }

/// `args`, parsed by `match_case_arg_names` above, are threaded into
/// the final `MatchCase.mk` for real now — a previous version always
/// hardcoded an empty list here regardless of what was actually parsed,
/// silently dropping the constructor's bound-variable names (used
/// downstream by `lang/typecheck/infer.mo`'s `type_check_match_case` to
/// bind them as locals, and by `lang/pretty.mo`'s printer).
#[partial]
def match_case_body (r : ParseResult Text ParseTerm) (name : Identifier) (args : List Identifier) : ParseResult Text ParseMatchCase :=
    match_case_body_typed r name args Option.none

#[partial]
def match_case_body_typed (r : ParseResult Text ParseTerm) (name : Identifier) (args : List Identifier)
    (owner : Option NamePath) : ParseResult Text ParseMatchCase :=
    match r {
        success rem body =>
            let no_fp : Option FieldPattern := Option.none in
            success (match_case_tail rem) (ParseMatchCase.mk name args body no_fp owner),
        fail e => fail e
    }

/// Skips a trailing `,` after a match arm's body, plus any whitespace
/// AND `//`/`///` comments before the next arm (or the closing `}`) —
/// previously only `skip_spaces`, which left a comment line's `//`
/// sitting right where `match_case_parser`'s next attempt (or
/// `match_cases_parse`'s `}` check) expected a case pattern or the
/// closing brace, breaking on ANY comment between match arms
/// (unrelated to UTF-8 — a plain-ASCII `// comment` reproduces it too).
/// Found via `check_file`/`decls_parser_strict` failing to strict-parse
/// `lang/parser/combinators.mo`'s own `utf8_char_width`, which has
/// exactly this shape.
#[partial]
def match_case_tail (input : Text) : Text :=
    match take_while_byte is_space_byte input {
        success after_sp _ =>
            match tag "," after_sp {
                success rem _ => skip_docstrings (skip_spaces rem),
                fail _ => after_sp
            },
        fail _ => input
    }

// ─── Canonical match expression parser (Phase 9) ───────────────────────

#[partial]
def match_parser (input : Text) : ParseResult Text ParseTerm :=
    match_kw (tag "match" input)

#[partial]
def match_kw (r : ParseResult Text String) : ParseResult Text ParseTerm :=
    match r {
        success rem _ => match_scrutinee (expression (skip_docstrings (skip_spaces rem))),
        fail e => fail e
    }

#[partial]
def match_scrutinee (r : ParseResult Text ParseTerm) : ParseResult Text ParseTerm :=
    match r {
        success rem scrutinee => match_brace_open (tag "{" (skip_spaces rem)) scrutinee,
        fail e => fail e
    }

#[partial]
def match_brace_open (r : ParseResult Text String) (scrutinee : ParseTerm) : ParseResult Text ParseTerm :=
    match r {
        success rem _ => match_cases_parse (many1 (match_case_parser) rem) scrutinee,
        fail e => fail e
    }

#[partial]
def match_cases_parse (r : ParseResult Text (List ParseMatchCase)) (scrutinee : ParseTerm)
    : ParseResult Text ParseTerm :=
    match r {
        success rem cases => match_close (tag "}" (skip_docstrings (skip_spaces rem))) scrutinee cases,
        fail e => fail e
    }

#[partial]
def match_close (r : ParseResult Text String) (scrutinee : ParseTerm) (cases : List ParseMatchCase) : ParseResult Text ParseTerm :=
    match r {
        success rem _ => success rem (pt_lit (ParseLiteral.match_ scrutinee cases)),
        fail e => fail e
    }

// ─── Canonical if expression parser (Phase 9) ─────────────────────────

#[partial]
def if_parser (input : Text) : ParseResult Text ParseTerm :=
    if_kw (tag "if" input)

// `skip_docstrings (skip_spaces rem)`, not bare `skip_spaces rem`, at each
// of `if`/`then`/`else`'s sub-expression entry points below -- a comment
// directly after any of these three keywords (documenting the condition,
// the then-branch, or the else-branch) must be skipped like whitespace
// here too, same as `match_case_arrow`'s/`match_cases_parse`'s own
// comment fixes elsewhere in this file.
#[partial]
def if_kw (r : ParseResult Text String) : ParseResult Text ParseTerm :=
    match r {
        success rem _ => if_cond (expression (skip_docstrings (skip_spaces rem))),
        fail e => fail e
    }

// `skip_docstrings (skip_spaces rem)` before `tag "then"`/`tag "else"`
// too, not just after them -- a comment can sit right BEFORE the keyword
// itself (e.g. a `// Check base names` line documenting the next `else
// if` branch, codegen/emit.mo's `constructor_tag`), not only right
// after it.
#[partial]
def if_cond (r : ParseResult Text ParseTerm) : ParseResult Text ParseTerm :=
    match r {
        success rem cond => if_then_kw (tag "then" (skip_docstrings (skip_spaces rem))) cond,
        fail e => fail e
    }

#[partial]
def if_then_kw (r : ParseResult Text String) (cond : ParseTerm) : ParseResult Text ParseTerm :=
    match r {
        success rem _ => if_then_branch (expression (skip_docstrings (skip_spaces rem))) cond,
        fail e => fail e
    }

#[partial]
def if_then_branch (r : ParseResult Text ParseTerm) (cond : ParseTerm) : ParseResult Text ParseTerm :=
    match r {
        success rem then_b => if_else_kw (tag "else" (skip_docstrings (skip_spaces rem))) cond then_b,
        fail e => fail e
    }

#[partial]
def if_else_kw (r : ParseResult Text String) (cond : ParseTerm) (then_b : ParseTerm) : ParseResult Text ParseTerm :=
    match r {
        success rem _ => if_else_branch (expression (skip_docstrings (skip_spaces rem))) cond then_b,
        fail e => fail e
    }

#[partial]
def if_else_branch (r : ParseResult Text ParseTerm) (cond : ParseTerm) (then_b : ParseTerm)
    : ParseResult Text ParseTerm :=
    match r {
        success rem else_b => success rem (pt_lit (ParseLiteral.if_ cond then_b else_b)),
        fail e => fail e
    }

#[partial]
def paren_expr (input : Text) : ParseResult Text ParseTerm :=
    match tag "(" input {
        success rem _ => paren_inner (type_expression rem),
        fail e => fail e
    }

#[partial]
def paren_inner (r : ParseResult Text ParseTerm) : ParseResult Text ParseTerm :=
    match r {
        success rem out => paren_try_tuple (skip_spaces rem) out,
        fail e => fail e
    }

/// Tuple-literal probe — after the first parenthesized expression, look for
/// a `,`. On comma, this is a tuple literal `(a, b, c)` desugared to nested
/// `Pair.pair` applications (mirrors the Rust reference's
/// `tuple_or_parens`/`desugar_tuple_literal`, rust/core/src/parser.rs:813-840,
/// and this file's own `build_list_literal` for `[...]`); on no comma, fall
/// through to the existing single-element `(e)` / `(e : T)` path
/// (`paren_try_ann`). A single-element `(x,)` desugars to just `x`, matching
/// the reference's own `desugar_tuple_literal([x])`.
#[partial]
def paren_try_tuple (input : Text) (out : ParseTerm) : ParseResult Text ParseTerm :=
    match tag "," input {
        success rem _ => paren_tuple_rest (skip_spaces rem) (List.cons out List.empty),
        fail _ => paren_try_ann input out
    }

/// Collect remaining comma-separated tuple elements (trailing comma
/// optional: `(a, b,)` is legal), mirroring `list_literal_elements`/
/// `list_literal_sep`/`list_literal_close`'s own `]`-terminated shape.
#[partial]
def paren_tuple_rest (input : Text) (acc : List ParseTerm) : ParseResult Text ParseTerm :=
    match tag ")" input {
        success rem _ => success rem (build_tuple_literal (list_reverse acc)),
        fail _ => paren_tuple_element (type_expression input) acc
    }

#[partial]
def paren_tuple_element (r : ParseResult Text ParseTerm) (acc : List ParseTerm) : ParseResult Text ParseTerm :=
    match r {
        success rem elem => paren_tuple_sep (skip_spaces rem) (List.cons elem acc),
        fail e => fail e
    }

#[partial]
def paren_tuple_sep (input : Text) (acc : List ParseTerm) : ParseResult Text ParseTerm :=
    match tag "," input {
        success rem _ => paren_tuple_rest (skip_spaces rem) acc,
        fail _ => paren_tuple_end (tag ")" input) acc
    }

#[partial]
def paren_tuple_end (r : ParseResult Text String) (acc : List ParseTerm) : ParseResult Text ParseTerm :=
    match r {
        success rem _ => success rem (build_tuple_literal (list_reverse acc)),
        fail e => fail e
    }

/// Optional `: Type` type ascription inside parens (`(List.empty : List
/// String)`) — DESUGARED, not discarded (`paren_ann_value`). This
/// self-hosted `Term` has no `Ann` variant (unlike the Rust reference's
/// `Term::Ann`, rust/core/src/parser.rs's `ann_parser`), so an ascription
/// that is merely *kept* has nowhere to live; it previously parsed the
/// type and threw it away, matching `def_implicit_close`'s "parse for
/// correctness, discard" pattern for implicit param clauses. That is
/// wrong here, because downstream genuinely needs this type.
///
/// Measured cost of the discard (2026-09-19): `std/src/map_tests.mo`
/// writes `(Map.empty : BTreeMap String I64)`, and with the ascription
/// dropped the codegen's syntactic class-call pass has no carrier for
/// `Map.empty` — it falls to `class_default_carrier` and emits the class
/// DEFAULT instance `Map_HashMap_empty`. The IR showed `%t124 = call i64
/// @"std.map::Map_HashMap_empty"()` immediately followed by `%t125 =
/// call i64 @"std.map::BTreeMap.to_list"(i64 %t124)` — a HashMap handed
/// to `BTreeMap.to_list`, and the driver crashed (exit 139). The same
/// shape is what `lang/json.mo`'s `(List.empty : List String)` relies on
/// to disambiguate an unconstrained polymorphic empty list.
///
/// So the type is threaded through as a term instead — see
/// `paren_ann_value` for the desugaring and why it needs no de Bruijn
/// shift. As in the Rust reference, the ascription is only reached in
/// EXPRESSION position: a `(name : typ)` written in a TYPE position is
/// consumed earlier by `type_dep_arrow_tag` (`type_try_dep` runs before
/// `type_plain`), so this arm cannot corrupt a type expression.
#[partial]
def paren_try_ann (input : Text) (out : ParseTerm) : ParseResult Text ParseTerm :=
    match tag ":" input {
        success rem _ => paren_ann_type (type_expression (skip_docstrings (skip_spaces rem))) out,
        fail _ => paren_close (tag ")" input) out
    }

#[partial]
def paren_ann_type (r : ParseResult Text ParseTerm) (out : ParseTerm) : ParseResult Text ParseTerm :=
    match r {
        success rem typ => paren_close (tag ")" (skip_spaces rem)) (paren_ann_value typ out),
        fail e => fail e
    }

/// `(e : T)` desugars to `(fn __ann_asc (x : T) => x) e` — the identity
/// function at `T`, applied to `e`. Chosen because it is exactly the
/// shape an ANNOTATED BINDING already lowers to (`DoStmt.let_s` in
/// `lang/parser/lower_parse.mo`: `Term.app (Term.lam name T body)
/// value`), so every consumer that already reads an expected type off a
/// binding reads it off an ascription for free: the checker's
/// `app_arg_expected_type` checks `e` against `T`, and the codegen's
/// syntactic class-call pass takes the carrier from `lam_param_hints`.
///
/// No de Bruijn shift is needed, and this is the one place the identity
/// trick is cheaper than the binding shape it copies: the bound value
/// sits OUTSIDE the binder here (`app (lam x T x) e`), whereas a `let`
/// splices its continuation INSIDE the binder (which is what forces
/// `lower_parse_do_inner` to shift). Nothing under the lambda refers to
/// anything but the lambda's own parameter.
///
/// The synthesised `lam`/`app`/`var` leave their span unrecorded, like
/// the other grammar-synthesised nodes (`pt_lam`'s doc comment,
/// `lang/types.mo`). The name `__ann_asc` needs no hygiene pass: its
/// binder's scope is the lambda's own body, a bare `var` referring to
/// that binder and nothing else, and the applied `value` is outside it
/// -- so no user name can capture it and it can capture no user name.
#[partial]
def paren_ann_value (typ : ParseTerm) (value : ParseTerm) : ParseTerm :=
    pt_app (pt_lam (Identifier.id "__ann_asc") typ (pt_var (NameRef.nid (Identifier.id "__ann_asc")))) value

#[partial]
def paren_close (r : ParseResult Text String) (out : ParseTerm) : ParseResult Text ParseTerm :=
    match r {
        success rem _ => success rem out,
        fail e => fail e
    }

// ─── Term lambda ────────────────────────────────────────────────────────

/// `fn a b c => body` — multiple curried params sugar (mirrors the Rust
/// reference's `many1(lam_param)` + `lams()`, rust/core/src/parser.rs/
/// term.rs) for `fn a => fn b => fn c => body`. Previously only a
/// single name was ever accepted (`lambda_name_outer_got` went straight
/// to `=>` after one `identifier`), so any multi-param lambda —
/// extremely common throughout the corpus, e.g. `std/map.mo`'s `fn r ka
/// va => ...` — failed to parse at all: `def_parser`/`decls_parser`
/// wouldn't even get partway through, since a failed lambda anywhere
/// inside an expression fails the whole enclosing declaration.
#[partial]
def lambda_parser (input : Text) : ParseResult Text ParseTerm :=
    lambda_kw (alt (alt (tag "fn") (tag "ꟛ")) (tag "\\") input)

#[partial]
def lambda_kw (r : ParseResult Text String) : ParseResult Text ParseTerm :=
    match r {
        success rem _ => lambda_dispatch (skip_spaces rem),
        fail e => fail e
    }

/// `fn (a:T) (b:T) => body` (explicit per-param types) vs. `fn a b c =>
/// body` (bare names, `Term.hole` placeholder types, the pre-existing
/// path below) -- dispatched on whether the token right after
/// `fn`/`\`/`ꟛ` is `(` (can only start a typed param group; a bare
/// identifier never does). The self-hosted parser previously had NO
/// support for typed lambda params at all -- confirmed via a minimal
/// standalone repro AND directly on `std/map_tests.mo`'s own already-
/// existing `BTreeMap.fold (fn (acc: I64) (k: I64) (v: I64) => acc + v)
/// 0 m`, which self-hosted-parsed to a hard failure (0 decls, total
/// file truncation via `decls_parser`'s own "any decl failure means no
/// more decls" convention) despite working fine through the Rust
/// reference parser and being ordinary, unremarkable, pre-existing
/// corpus code. Surfaced while trying to give `std/map.mo`'s `instance
/// [BOrd K] Map BTreeMap`'s own `with_node` callback explicit param
/// types so `lang.scope`'s dictionary-passing pass could see them.
#[partial]
def lambda_dispatch (input : Text) : ParseResult Text ParseTerm :=
    match tag "(" input {
        success _ _ => lambda_typed_params input,
        fail _ =>
            let empty_names : List Identifier := List.empty in
            lambda_names input empty_names,
    }

/// One or more `(name : Type)` groups, then `=>` and the body -- `ctx`
/// stays FIXED throughout param-group parsing (a param's own type isn't
/// expected to reference an earlier param's value name; mirrors
/// `type_cons_group_colon`'s identical "one threaded through the
/// whole group chain" convention for constructor param groups), and is
/// only extended once, for the body itself (`lambda_typed_extend_ctx`,
/// the typed sibling of `lambda_extend_ctx` just below).
#[partial]
def lambda_typed_params (input : Text) : ParseResult Text ParseTerm :=
    lambda_typed_arrow (lambda_typed_params_loop input List.empty)

#[partial]
def lambda_typed_params_loop (input : Text) (acc : List ParseParam) : ParseResult Text (List ParseParam) :=
    match lambda_typed_param_group (skip_spaces input) {
        success rem p => lambda_typed_params_loop rem (List.cons p acc),
        fail e =>
            if List.is_empty acc
            then fail e
            else success input (list_reverse acc),
    }

#[partial]
def lambda_typed_arrow (r : ParseResult Text (List ParseParam)) : ParseResult Text ParseTerm :=
    match r {
        success rem params => lambda_typed_arrow_tag (tag "=>" (skip_spaces rem)) params,
        fail e => fail e,
    }

#[partial]
def lambda_typed_arrow_tag (r : ParseResult Text String) (params : List ParseParam) : ParseResult Text ParseTerm :=
    match r {
        success rem _ => lambda_typed_body (expression (skip_docstrings (skip_spaces rem))) params,
        fail e => fail e,
    }

#[partial]
def lambda_typed_body (r : ParseResult Text ParseTerm) (params : List ParseParam) : ParseResult Text ParseTerm :=
    match r {
        // `lam_params` (already defined below, used by `def`'s own body
        // parsing) builds the SAME outermost-first `Term.lam` nesting
        // `build_nested_lambdas` does for the untyped path, just with
        // each param's REAL declared type instead of the `Term.hole`
        // placeholder.
        success rem body => success rem (lam_params params body),
        fail e => fail e,
    }

/// One `(name : Type)` lambda param group -- deliberately single-name
/// only (unlike `def`'s own multi-name-per-group support,
/// `type_cons_group_more_names`'s sibling): no corpus lambda uses
/// `(a b : T)` sharing syntax, and keeping this minimal matches the
/// narrow, targeted scope of this fix.
#[partial]
def lambda_typed_param_group (input : Text) : ParseResult Text ParseParam :=
    lambda_typed_param_open (tag "(" input)

#[partial]
def lambda_typed_param_open (r : ParseResult Text String) : ParseResult Text ParseParam :=
    match r {
        success rem _ => lambda_typed_param_name (identifier (skip_spaces rem)),
        fail e => fail e,
    }

#[partial]
def lambda_typed_param_name (r : ParseResult Text String) : ParseResult Text ParseParam :=
    match r {
        success rem name => lambda_typed_param_colon (tag ":" (skip_spaces rem)) name,
        fail e => fail e,
    }

#[partial]
def lambda_typed_param_colon (r : ParseResult Text String) (name : String) : ParseResult Text ParseParam :=
    match r {
        success rem _ => lambda_typed_param_type (type_expression (skip_spaces rem)) name,
        fail e => fail e,
    }

#[partial]
def lambda_typed_param_type (r : ParseResult Text ParseTerm) (name : String) : ParseResult Text ParseParam :=
    match r {
        success rem typ => lambda_typed_param_close (tag ")" (skip_spaces rem)) name typ,
        fail e => fail e,
    }

#[partial]
def lambda_typed_param_close (r : ParseResult Text String) (name : String) (typ : ParseTerm)
    : ParseResult Text ParseParam :=
    match r {
        success rem _ => success rem (parse_param_many (Identifier.id name) typ),
        fail e => fail e,
    }

#[partial]
def lambda_names (input : Text) (acc : List Identifier) : ParseResult Text ParseTerm :=
    match identifier input {
        success rem name => lambda_names (skip_spaces rem) (List.cons (Identifier.id name) acc),
        fail _ => lambda_names_done input acc
    }

#[partial]
def lambda_names_done (input : Text) (acc : List Identifier) : ParseResult Text ParseTerm :=
    if List.is_empty acc
    then fail (ParseError.custom "expected at least one lambda parameter" input)
    else lambda_arrow (tag "=>" input) (list_reverse acc)

#[partial]
def lambda_arrow (r : ParseResult Text String) (names : List Identifier) : ParseResult Text ParseTerm :=
    match r {
        success rem2 _ => lambda_body (expression (skip_docstrings (skip_spaces rem2))) names,
        fail e => fail e
    }

#[partial]
def lambda_body (r : ParseResult Text ParseTerm) (names : List Identifier) : ParseResult Text ParseTerm :=
    match r {
        success rem body => success rem (build_nested_lambdas names body),
        fail e => fail e
    }

/// `[a, b, c]`, `body` → `fn a => (fn b => (fn c => body))` — mirrors
/// the Rust reference's `lams()` fold exactly (first param outermost).
///
/// The param type is `Term.hole`, not a sort such as `Type`/`Sort 1`: the
/// reference's own bare-name lambda param is `param(i, Hole)`
/// (`rust/core/src/parser.rs:464-466`'s `lam_param` first alternative, and
/// `:1881` for macro params), so an ABSENT annotation and a WRITTEN `_`
/// are the same construct there.
///
/// Writing a sort here was wrong, and not because it collided with another
/// spelling of one. The three sites that DO write a sort for an omitted
/// KIND (`:1372`/`:1423`/`:2667`, each `SortLevel.concrete 1`) mark a TYPE
/// BINDER's default -- a different question from an omitted annotation on a
/// value's parameter. Written here it ASSERTED a type no source had said.
///
/// Two consequences, both real. It made the `param_typ` test in the
/// reference's `App(Lam{param_typ: Hole}, arg)` arm false for
/// `fn x => x`, so that arm -- which INFERS the argument rather than
/// checking it (`rust/core/src/core_check.rs:1582-1593`, twin at `:946-964`)
/// and so rejects a hole with `InferError::CannotInferHole` (`:884`) --
/// could not fire, and the self-hosted compiler accepted
/// `def k : I64 := (fn x => x) _` where the host reports "cannot infer the
/// type of a hole; add a type annotation". And it gave the argument a
/// nonsense expected type, since `app_arg_expected_type` hands a lam's
/// `param_typ` straight to its argument: `(fn x => x) arg` was checking
/// `arg` against a sort.
///
/// Which is why the repair belongs here rather than in the guard: the
/// guard's premise was true of the reference and false of the port, so the
/// honest fix is to make the value match, not to teach a predicate which
/// wrong value to tolerate.
///
/// The sort at `:1372`/`:1423`/`:2667` stays: there the param IS a type
/// binder whose kind defaults to `Type`, which is exactly what the
/// reference writes.
#[partial]
def build_nested_lambdas (names : List Identifier) (body : ParseTerm) : ParseTerm :=
    match names {
        List.cons n rest => pt_lam n pt_hole (build_nested_lambdas rest body),
        List.empty => body,
    }

// ─── Term expression (application + operators) ─────────────────────────
//
// Real precedence-climbing (a linear-time Pratt parser), threading a
// `min_prec` floor through the recursion:
// 1. Parse one atom as the left-hand side (expr_climb_first).
// 2. Repeatedly try to parse another atom and apply it (juxtaposition,
//    e.g. `f x y`) — expr_climb_rest/expr_climb_rest_next loop until
//    that fails.
// 3. Once no more bare atoms apply, look for an infix operator
//    (expr_climb_op/expr_climb_op_try). An operator with precedence 0
//    in op_table (core.mo) — not a recognized operator — or below the
//    current `min_prec` floor stops parsing here (expr_climb_op_prec)
//    without consuming it, so the caller (an outer, lower-precedence
//    level, or the caller of `expression` itself) can try to consume it
//    as something else.
// 4. Otherwise recurse for the right-hand side at a raised floor
//    (expr_climb_op_rhs_ws) — `prec + 1` for a left-associative operator
//    (so a further same-precedence operator immediately following is
//    left for the OUTER loop to pick up, producing left-associative
//    nesting) or `prec` unchanged for a right-associative one (so a
//    further same-precedence operator IS allowed into the RHS,
//    producing right-associative nesting) — op_table's right_assoc flag
//    (op_lookup_rassoc, core.mo) is finally consulted, previously never
//    was: this file used a naive "always recurse into a fresh top-level
//    `expression` call for the RHS" scheme that made EVERY operator
//    right-associative regardless of its declared associativity. This
//    directly miscompiled examples/hello.mo's `main` (three
//    left-associative `|>` in a row: `args |> List.last |> (...) |>
//    say_hello` parsed as `args |> (List.last |> (... |> say_hello))`,
//    an entirely different, nonsensical application structure) — not
//    just a `|>`-specific issue, this affects any chain of same-
//    precedence operators (e.g. `a - b - c`, `a && b && c`).
// 5. After combining lhs/op/rhs, loop back (expr_climb_rest) to check
//    for MORE operators at the SAME `min_prec` floor — needed for left-
//    associative chains to keep building leftward (step 4's raised
//    floor only limits what the RECURSIVE RHS call may consume, not
//    this level's own continuation).

#[partial]
def expression (input : Text) : ParseResult Text ParseTerm :=
    expr_climb input 0

#[partial]
def expr_climb (input : Text) (min_prec : I64) : ParseResult Text ParseTerm :=
    expr_climb_at (skip_spaces input) min_prec

/// `skip_spaces` hoisted out of the two call sites below, which each
/// used to redo it: this names the point the expression actually starts
/// at, which is what `term_at` needs to locate a `return` shorthand
/// (the one term form reaching `expr_climb` without passing through
/// `atom_term`).
#[partial]
def expr_climb_at (src : Text) (min_prec : I64) : ParseResult Text ParseTerm :=
    expr_climb_try_return (term_at src (return_shorthand_parser src)) src min_prec

// Tried before `atom_term` -- see `return_shorthand_parser`'s own doc
// comment above for why this must be `expr_climb`'s own entry point and
// not `atom_parsers`. On success, returned directly with no further
// climbing (the inner `expression` call inside `return_shorthand_parser`
// already consumed everything climbable for the return's value).
#[partial]
def expr_climb_try_return (r : ParseResult Text ParseTerm) (input : Text) (min_prec : I64)
    : ParseResult Text ParseTerm :=
    match r {
        success rem out => success rem out,
        fail _ => expr_climb_first (atom_term input) min_prec
    }

#[partial]
def expr_climb_first (r : ParseResult Text ParseTerm) (min_prec : I64) : ParseResult Text ParseTerm :=
    match r {
        success rem lhs => expr_climb_rest rem lhs min_prec,
        fail e => fail e
    }

#[partial]
def expr_climb_rest (input : Text) (lhs : ParseTerm) (min_prec : I64) : ParseResult Text ParseTerm :=
    expr_climb_rest_ws (take_while_byte is_space_byte input) lhs min_prec

/// Deliberately whitespace-only here (NOT comment-skipping too) --
/// `atom_term` tries "one more bare application argument" next, and a
/// bare identifier is inherently ambiguous between "another argument to
/// `lhs`" and "the start of the next unrelated construct" (a sibling
/// match-case's own constructor name, the next top-level decl's own
/// name, ...). Skipping a comment here would let that ambiguity reach
/// PAST the comment into whatever follows it -- confirmed as a real
/// regression from an earlier version of this exact fix, which skipped
/// comments unconditionally right here: `codegen/emit.mo`'s own
/// `compose_seq` (a match arm's struct-literal body, no trailing comma,
/// followed by a multi-line comment, then the next arm's `Option.none`)
/// got its body corrupted by swallowing `Option.none` as a bogus extra
/// argument, truncating the rest of the file -- the exact same failure
/// mode `c1ed034` already fixed for a missing comma with no comment
/// involved at all, just hit through a different door. `expr_climb_op`
/// below (reached once `atom_term` here has already failed) is the
/// right, safe place to skip comments -- an explicit infix OPERATOR
/// token is unambiguous: nothing else in this grammar starts a case
/// body/declaration with `|>`/`&&`/`++`/..., so seeing one is only ever
/// a genuine continuation of THIS expression.
#[partial]
def expr_climb_rest_ws (r : ParseResult Text String) (lhs : ParseTerm) (min_prec : I64) : ParseResult Text ParseTerm :=
    match r {
        success rem _ => expr_climb_rest_next (atom_term rem) rem lhs min_prec,
        fail e => fail e
    }

#[partial]
def expr_climb_rest_next (r : ParseResult Text ParseTerm) (input : Text) (lhs : ParseTerm) (min_prec : I64) : ParseResult Text ParseTerm :=
    match r {
        success rem rhs => expr_climb_rest rem (pt_from lhs rem (ParseTermKind.app lhs rhs)) min_prec,
        fail _ => expr_climb_op input lhs min_prec
    }

/// Skips comments (`skip_docstrings`, not just whitespace) before
/// trying to match an infix operator -- safe, unlike `atom_term`'s own
/// bare-application attempt above (see `expr_climb_rest_ws`'s own doc
/// comment for why): an operator TOKEN is unambiguous, so a `//`/`///`
/// comment line sitting between two lines of a multi-line operator
/// chain (`lhs\n  // comment\n  && rhs`, `lhs\n  // comment\n  |> rhs`)
/// no longer silently ends the climb right there. Confirmed live via
/// the full `cli/src/main.mo` self-compile: `std/list.mo`'s `|> List.any
/// (...)` and `lang/core_eval.mo`'s `&& is_num (...)`, each preceded by
/// exactly this shape, both truncated the rest of their own file before
/// this fix.
#[partial]
def expr_climb_op (input : Text) (lhs : ParseTerm) (min_prec : I64) : ParseResult Text ParseTerm :=
    expr_climb_op_try (operator_parse (skip_docstrings (skip_spaces input))) input lhs min_prec

#[partial]
def expr_climb_op_try (r : ParseResult Text String) (input : Text) (lhs : ParseTerm) (min_prec : I64) : ParseResult Text ParseTerm :=
    match r {
        success rem op => expr_climb_op_prec input lhs op rem min_prec,
        fail _ => success input lhs
    }

// `op_lookup_entry` walks `op_table` ONCE for `op`, yielding both
// precedence and associativity -- `expr_climb_op_rhs_ws` used to call
// `op_lookup_rassoc op op_table` separately for the SAME operator on the
// SAME call path, a second full table scan for no reason. Threading the
// looked-up `rassoc` through as a parameter instead removes it.
#[partial]
def expr_climb_op_prec (input : Text) (lhs : ParseTerm) (op : String) (rem : Text) (min_prec : I64) : ParseResult Text ParseTerm :=
    match op_lookup_entry op op_table {
        Option.none => success input lhs,
        Option.some entry =>
            let prec : I64 := op_entry_prec entry in
            if I64.lt prec min_prec
            then success input lhs
            else expr_climb_op_rhs_ws (take_while_byte is_space_byte rem) lhs op prec (op_entry_rassoc entry) min_prec
    }

/// `rem` is the operator's own trailing whitespace; a comment before the
/// RHS (`lhs &&\n    // why the RHS is what it is\n    rhs`) is skipped
/// too, for exactly the reason `expr_climb_op`'s doc comment gives for
/// skipping BEFORE the operator: an explicit operator token obligates
/// an RHS, so nothing after it can be a sibling construct's opening
/// token -- the ambiguity that keeps `expr_climb_rest_ws` whitespace-only
/// can't arise here. Confirmed live: `lang/tests/tuple_literal_tests.mo`'s
/// `String.trim rem == "" &&\n// sanity comment\n String.length ... > 0`
/// ended the climb at the comment, the match arm failed, and the whole
/// decl (and everything after it in the file) silently truncated --
/// while the Rust host parses the same file fine.
#[partial]
def expr_climb_op_rhs_ws (r : ParseResult Text String) (lhs : ParseTerm) (op : String) (prec : I64) (rassoc : Bool) (min_prec : I64) : ParseResult Text ParseTerm :=
    match r {
        success rem _ =>
            let next_min : I64 := if rassoc then prec else (prec + 1) in
            expr_climb_op_rhs_expr (expr_climb (skip_docstrings rem) next_min) lhs op min_prec,
        fail e => fail e
    }

/// `|>`/`<|` are pure syntactic sugar for application (`x |> f` = `f x`,
/// `f <| x` = `f x`) -- desugar them DIRECTLY to `Term.app`, not through
/// the generic operator desugaring below.
///
/// The generic path used to build `Term.var sentinel DebugName.unnamed`,
/// throwing `op` away entirely — `DebugName` has no operator-carrying
/// variant (unlike the Rust reference's own `NameRef::Op`, rust/core/src/
/// term.rs) to preserve it in, so nothing downstream could ever recover
/// which operator an application like this meant; every `infix (op) :=
/// target` declaration (init/lib.mo, init/prelude.mo) was consequently
/// unreachable from a parsed operator application, and even built-in
/// arithmetic (`n + 1`) silently compiled to a `Unit` placeholder.
///
/// Fixed by preserving the operator SYMBOL as the var's own name
/// (`DebugName.named (Identifier.id op)`) — a deliberate "fake
/// identifier" (operator symbols can never appear as a bare identifier
/// from ordinary parsing, so this can't collide with a real one) that's
/// never re-parsed as source text, only ever looked up by
/// `lang.scope`'s new `resolve_infix_decls` pass (`ScopeData.infixes`,
/// itself already populated from every loaded module's `infix`
/// declarations, was sitting unused until this fix) once a real Scope
/// is available -- parsing alone doesn't know what `+`/`==`/a custom
/// operator ultimately resolves to, only scope-building does.
#[partial]
def expr_climb_op_rhs_expr (r : ParseResult Text ParseTerm) (lhs : ParseTerm) (op : String) (min_prec : I64) : ParseResult Text ParseTerm :=
    match r {
        success rem rhs =>
            // Spanned from `lhs`'s own start to `rem` in every branch --
            // including `|>`, where the applied function is textually to
            // the RIGHT: the span records where the expression was
            // written, not the order the desugaring puts its parts in.
            let combined : ParseTerm :=
                if String.beq op "|>"
                then pt_from lhs rem (ParseTermKind.app rhs lhs)
                else if String.beq op "<|"
                then pt_from lhs rem (ParseTermKind.app lhs rhs)
                else
                    // Operator desugars to: op lhs rhs → app (app (var SENTINEL op) lhs) rhs
                    let op_var : ParseTerm := pt_var (NameRef.nid (Identifier.id op)) in
                    pt_from lhs rem (ParseTermKind.app (pt_from lhs rem (ParseTermKind.app op_var lhs)) rhs)
            in
            expr_climb_rest rem combined min_prec,
        fail e => fail e
    }

// ─── Term type expression (like expression but with -> for pi) ─────────

#[partial]
def type_expression (input : Text) : ParseResult Text ParseTerm :=
    type_expr_ws (take_while_byte is_space_byte input) input

#[partial]
def type_expr_ws (r : ParseResult Text String) (input : Text) : ParseResult Text ParseTerm :=
    match r {
        success rem _ => type_try_dep (tag "(" (skip_spaces rem)) input,
        fail e => fail e
    }

#[partial]
def type_try_dep (r : ParseResult Text String) (input : Text) : ParseResult Text ParseTerm :=
    match r {
        success rem _ => type_dep_id (identifier (skip_spaces rem)) input,
        fail _ => type_plain input
    }

#[partial]
def type_dep_id (r : ParseResult Text String) (input : Text) : ParseResult Text ParseTerm :=
    match r {
        success rem name => type_dep_colon (tag ":" (skip_spaces rem)) input name,
        fail _ => type_plain input
    }

#[partial]
def type_dep_colon (r : ParseResult Text String) (input : Text) (name : String) : ParseResult Text ParseTerm :=
    match r {
        success rem _ => type_dep_typ (type_expression (skip_docstrings (skip_spaces rem))) input name,
        fail _ => type_plain input
    }

#[partial]
def type_dep_typ (r : ParseResult Text ParseTerm) (input : Text) (name : String) : ParseResult Text ParseTerm :=
    match r {
        success rem typ => type_dep_close (tag ")" (skip_spaces rem)) input name typ,
        fail _ => type_plain input
    }

#[partial]
def type_dep_close (r : ParseResult Text String) (input : Text) (name : String) (typ : ParseTerm) : ParseResult Text ParseTerm :=
    match r {
        success rem _ => type_dep_arrow input rem name typ,
        fail _ => type_plain input
    }

// `input` is threaded on from here (it stopped at `type_dep_close`
// before) for one reason: it is the only string that names where
// `(name : typ) -> body` STARTED. Spanning from `typ` instead put the
// span's start after `(name : `, which reads as a real position because
// `parse_span_is_unknown` is false for it -- the confidently-wrong kind
// this change's own AGENTS.md item 30 warns about.

#[partial]
def type_dep_arrow (input : Text) (rem : Text) (name : String) (typ : ParseTerm) : ParseResult Text ParseTerm :=
    type_dep_arrow_ws (take_while_byte is_space_byte rem) input rem name typ

#[partial]
def type_dep_arrow_ws (r : ParseResult Text String) (input : Text) (rem : Text) (name : String) (typ : ParseTerm) : ParseResult Text ParseTerm :=
    match r {
        success rem2 _ => type_dep_arrow_tag (tag "->" rem2) input rem name typ,
        fail e => fail e
    }

#[partial]
def type_dep_arrow_tag (r : ParseResult Text String) (input : Text) (rem : Text) (name : String) (typ : ParseTerm) : ParseResult Text ParseTerm :=
    match r {
        success rem2 _ => type_dep_body (type_expression (skip_docstrings (skip_spaces rem2))) input name typ,
        // No arrow after `(name : typ)` -- just a parenthesised
        // annotation, so the type itself is the result. Restamped over
        // the parens it was actually written inside.
        fail _ => success rem (pt_at input rem typ.kind)
    }

/// `name` reaches here rather than being dropped after the `->`: this
/// is the one arrow in the grammar that BINDS, so `ParseTermKind.pi`'s
/// `arg_name` records it for `lower_parse_kind` to put `name` in scope
/// over `body`. Dropping it (which this branch did, until review caught it)
/// makes every use of `name` inside `body` resolve to `sentinel`.
#[partial]
def type_dep_body (r : ParseResult Text ParseTerm) (input : Text) (name : String) (typ : ParseTerm) : ParseResult Text ParseTerm :=
    match r {
        success rem body =>
            success rem (pt_at input rem (ParseTermKind.pi (Option.some (Identifier.id name)) typ body)),
        fail e => fail e
    }

// Plain type expression (no dependent binding on LHS).

// Parses expression, then checks for non-dependent -> arrow.

#[partial]
def type_plain (input : Text) : ParseResult Text ParseTerm :=
    type_plain_expr (expression input)

#[partial]
def type_plain_expr (r : ParseResult Text ParseTerm) : ParseResult Text ParseTerm :=
    match r {
        success rem lhs => type_check_arrow rem lhs,
        fail e => fail e
    }

#[partial]
def type_check_arrow (input : Text) (lhs : ParseTerm) : ParseResult Text ParseTerm :=
    type_arrow_ws (take_while_byte is_space_byte input) input lhs

#[partial]
def type_arrow_ws (r : ParseResult Text String) (input : Text) (lhs : ParseTerm) : ParseResult Text ParseTerm :=
    match r {
        success rem _ => type_arrow_tag (tag "->" rem) input lhs,
        fail e => fail e
    }

#[partial]
def type_arrow_tag (r : ParseResult Text String) (input : Text) (lhs : ParseTerm) : ParseResult Text ParseTerm :=
    match r {
        success rem _ => type_arrow_rhs lhs (type_expression (skip_docstrings (skip_spaces rem))),
        fail _ => success input lhs
    }

#[partial]
def type_arrow_rhs (lhs : ParseTerm) (r : ParseResult Text ParseTerm) : ParseResult Text ParseTerm :=
    match r {
        success rem rhs => success rem (pt_from lhs rem (ParseTermKind.pi Option.none lhs rhs)),
        fail e => fail e
    }

// ─── Phase 1.5: docstring and implicit params tests ───────────────────────────────

#[test]
def test_skip_docstrings_none : Bool :=
    let rem : Text := skip_docstrings (Text.of_string "use prelude") in
    String.beq (Text.rest rem) "use prelude"

#[test]
def test_skip_docstrings_one : Bool :=
    let rem : Text := skip_docstrings (Text.of_string "/// doc\nuse prelude") in
    String.beq (Text.rest rem) "use prelude"

#[test]
def test_skip_docstrings_multi : Bool :=
    let rem : Text := skip_docstrings (Text.of_string "/// line1\n/// line2\n\ndef x := 1") in
    String.beq (Text.rest rem) "def x := 1"

/// Regression test for the UTF-8 byte-vs-codepoint stepping bug
/// (`utf8_char_width`, lang/parser/combinators.mo): a multi-byte
/// character (an em dash, 3 bytes in UTF-8) inside a comment used to
/// make `take_while`-based scanning silently stop right there —
/// `String.slice`/`String.drop` both fall back to "" once the byte
/// offset lands mid-character, indistinguishable from genuine
/// end-of-input. Directly mirrors `lang/json.mo`/`lang/toml.mo`'s own
/// blocked first declaration (an em dash in a doc comment before it).
#[test]
def test_skip_docstrings_utf8_em_dash : Bool :=
    let rem : Text := skip_docstrings (Text.of_string "/// an em dash — right here\ndef x := 1") in
    String.beq (Text.rest rem) "def x := 1"

/// Same bug, but inside a string literal's plain (non-escaped) content
/// rather than a comment — exercises `string_body_loop`'s own
/// `utf8_char_width` stepping (lang/parser/string.mo).
#[test]
def test_string_parse_utf8_em_dash : Bool :=
    match string_parse (Text.of_string "\"an em dash — right here\"") {
        success rem out => String.beq (Text.rest rem) "" && term_lit_str_eq out "an em dash — right here",
        fail _ => false
    }

#[test]
def test_decls_with_docstring : Bool :=
    match decls_parser (Text.of_string "/// A test declaration\ndef x : I64 := 42") {
        success rem decl_list =>
            let rem_stripped : Text := skip_spaces rem in
            String.beq (Text.rest rem_stripped) "" && I64.beq (debug_decl_count decl_list) 1,
        fail _ => false
    }

#[test]
def test_type_implicit_params : Bool :=
    match type_parser (Text.of_string "type Any { any {A : Type} (value : A) }") {
        success rem decl => String.beq (Text.rest rem) "",
        fail _ => false
    }

// ─── `type` universe clauses (W1.4 grammar) ───────────────────────────
//
// `{u}` / `{u : Universe}` on a `type` head. These tests all go through
// `decls_parser` (lowered `Decl`s) because the shape that matters is the
// declaration that FOLLOWS the type: before this arm, `{u}` was read as
// the constructor body and everything after it was never parsed.

#[test]
def test_type_universe_params_and_max_kind : Bool :=
    match decls_parser (Text.of_string "type Sigma {u} {v} (A : Sort u) (B : A -> Sort v) : Sort (max u v) { dpair (fst : A) (snd : B fst) }\ndef after : Type := Bool") {
        success rem decl_list =>
            String.beq (Text.rest (skip_spaces rem)) "" &&
            match decl_list {
                List.cons first rest =>
                    I64.beq (decl_param_count first) 2 &&
                    decl_inductive_has_constructor first "dpair" &&
                    decl_kind_is_max_u_v first &&
                    match rest {
                        List.cons second rest2 =>
                            match second {
                                Decl.def_d _ => I64.beq (List.length rest2) 0,
                                _ => false,
                            },
                        List.empty => false,
                    },
                List.empty => false,
            },
        fail _ => false
    }

/// `{ unit }` is a single-nullary-constructor BODY, not a universe clause:
/// the clause arm only continues when a param, the kind, or the body can
/// follow its `}`.
#[test]
def test_type_brace_body_is_not_a_universe_clause : Bool :=
    match decls_parser (Text.of_string "type Unit { unit }\ndef after : Type := Bool") {
        success rem decl_list =>
            String.beq (Text.rest (skip_spaces rem)) "" &&
            match decl_list {
                List.cons first rest =>
                    I64.beq (decl_param_count first) 0 &&
                    decl_inductive_has_constructor first "unit" &&
                    I64.beq (List.length rest) 1,
                List.empty => false,
            },
        fail _ => false
    }

/// `{a, b}` is a two-constructor body; the comma cannot start a clause.
#[test]
def test_type_comma_body_is_not_a_universe_clause : Bool :=
    match decls_parser (Text.of_string "type Two { a, b }") {
        success rem decl_list =>
            String.beq (Text.rest (skip_spaces rem)) "" &&
            match decl_list {
                List.cons first rest =>
                    decl_inductive_has_constructor first "a" &&
                    decl_inductive_has_constructor first "b" &&
                    I64.beq (List.length rest) 0,
                List.empty => false,
            },
        fail _ => false
    }

/// The annotated `{u : Universe}` spelling, followed by a real term param.
#[test]
def test_type_universe_clause_annotation_form : Bool :=
    match decls_parser (Text.of_string "type Box {u : Universe} (A : Sort u) : Sort u { mk (a : A) }") {
        success rem decl_list =>
            String.beq (Text.rest (skip_spaces rem)) "" &&
            match decl_list {
                List.cons first rest =>
                    I64.beq (decl_param_count first) 1 &&
                    decl_inductive_has_constructor first "mk" &&
                    I64.beq (List.length rest) 0,
                List.empty => false,
            },
        fail _ => false
    }

/// A GADT-style body whose constructor is followed by `:` must NOT be
/// taken for a clause: the annotation is required to be `Universe`, and
/// anything else backtracks to the body. `init/src/prelude.mo`'s own `Eq`
/// is exactly this shape.
#[test]
def test_type_gadt_body_is_not_a_universe_clause : Bool :=
    match decls_parser (Text.of_string
        "type Eq2 (A : Sort 1) (a : A) (b : A) : Prop { refl : Eq2 A a a }\ndef after : Type := Bool") {
        success rem decl_list =>
            String.beq (Text.rest (skip_spaces rem)) "" &&
            match decl_list {
                List.cons first rest =>
                    decl_inductive_has_constructor first "refl" &&
                    I64.beq (List.length rest) 1,
                List.empty => false,
            },
        fail _ => false
    }

/// A clause directly followed by the `: Kind`, with no term param in
/// between: the continuation may also be the kind.
#[test]
def test_type_universe_clause_before_the_kind : Bool :=
    match decls_parser (Text.of_string "type Box {u} : Sort u { mk }") {
        success rem decl_list =>
            String.beq (Text.rest (skip_spaces rem)) "" &&
            match decl_list {
                List.cons first rest =>
                    decl_kind_level_is_var first "u" &&
                    decl_inductive_has_constructor first "mk" &&
                    I64.beq (List.length rest) 0,
                List.empty => false,
            },
        fail _ => false
    }

/// A comment between the clause and the next param must not defeat the
/// continuation check, and must be consumed before `type_params_loop`
/// (whose own `skip_spaces` leaves comments alone).
#[test]
def test_type_universe_clause_before_a_comment : Bool :=
    match decls_parser (Text.of_string "type Box {u}\n// between\n(A : Sort u) : Sort u { mk (a : A) }") {
        success rem decl_list =>
            String.beq (Text.rest (skip_spaces rem)) "" &&
            match decl_list {
                List.cons first rest =>
                    I64.beq (decl_param_count first) 1 &&
                    decl_inductive_has_constructor first "mk" &&
                    I64.beq (List.length rest) 0,
                List.empty => false,
            },
        fail _ => false
    }

/// `max` over numerals as well as variables.
#[test]
def test_sort_max_of_numerals_parses : Bool :=
    match expression (Text.of_string "Sort (max 1 2)") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind {
                ParseTermKind.sort level => match level {
                    SortLevel.max left right =>
                        match left {
                            SortLevel.concrete a => I64.beq a 1,
                            _ => false,
                        } &&
                        match right {
                            SortLevel.concrete b => I64.beq b 2,
                            _ => false,
                        },
                    _ => false,
                },
                _ => false,
            },
        fail _ => false
    }

/// `{u : Universe}` on a `def` is DOCUMENTATION, exactly like
/// `{A : Type}`: the clause is dropped and `u` survives only through the
/// `(A : Sort u)` parameter, whose sort `wrap_level_forall` generalizes.
#[test]
def test_def_universe_clause_is_dropped : Bool :=
    match decls_parser (Text.of_string "def id {u : Universe} (A : Sort u) (x : A) : A := x") {
        success rem decl_list =>
            String.beq (Text.rest (skip_spaces rem)) "" &&
            match decl_list {
                List.cons first rest =>
                    I64.beq (decl_param_count first) 2 &&
                    def_first_domain_is_level_var first "u" &&
                    I64.beq (List.length rest) 0,
                List.empty => false,
            },
        fail _ => false
    }

#[partial]
def decl_param_count (d : Decl) : I64 :=
    match d {
        Decl.inductive_d ind => match ind {
            Inductive.mk _name params _typ _cons _attrs _vis => List.length params,
        },
        Decl.def_d df => match df {
            Def.mk {
                name := _n, typ := _t, term := _tm, constraints := _c,
                attrs := _a, vis := _v, params := ps,
            } => List.length ps,
        },
        _ => 0,
    }

#[partial]
def decl_inductive_kind_level (d : Decl) : Option SortLevel :=
    match d {
        Decl.inductive_d ind => match ind {
            Inductive.mk _name _params typ _cons _attrs _vis =>
                match typ {
                    Term.sort level => Option.some level,
                    _ => Option.none,
                },
        },
        _ => Option.none,
    }

#[partial]
def decl_kind_is_max_u_v (d : Decl) : Bool :=
    match decl_inductive_kind_level d {
        Option.some level => level_is_max_u_v level,
        Option.none => false,
    }

#[partial]
def decl_kind_level_is_var (d : Decl) (want : String) : Bool :=
    match decl_inductive_kind_level d {
        Option.some level => match level {
            SortLevel.var n => Similar.similar n (Identifier.id want),
            _ => false,
        },
        Option.none => false,
    }

#[partial]
def decl_inductive_has_constructor (d : Decl) (want : String) : Bool :=
    match d {
        Decl.inductive_d ind => match ind {
            Inductive.mk _name _params _typ cons _attrs _vis => ctor_named cons want,
        },
        _ => false,
    }

#[partial]
def ctor_named (cons : List InductConstructor) (want : String) : Bool :=
    match cons {
        List.empty => false,
        List.cons c rest =>
            match c {
                InductConstructor.mk n _params _typ => String.beq (show_name_path n) want,
            } || ctor_named rest want,
    }

#[partial]
def def_first_domain_is_level_var (d : Decl) (want : String) : Bool :=
    match d {
        Decl.def_d df => match df {
            Def.mk {
                name := _n, typ, term := _tm, constraints := _c,
                attrs := _a, vis := _v, params := _p,
            } => match typ {
                Term.pi _b dom _cod => match dom {
                    Term.sort level => match level {
                        SortLevel.var name => Similar.similar name (Identifier.id want),
                        _ => false,
                    },
                    _ => false,
                },
                _ => false,
            },
        },
        _ => false,
    }

/// Regression test for `type_cons_group_more_names`: multiple
/// constructor-field names sharing one type in a single group
/// (`buckets (b0 b1 b2 : I64)`) — real usage: `std/map.mo`'s
/// `Buckets16` constructor (16 names, one type). Previously each field
/// group only accepted a single name, hard-failing the whole
/// declaration on the second name.
#[test]
def test_type_constructor_multi_name_group : Bool :=
    match type_parser (Text.of_string "type Buckets3 { buckets (b0 b1 b2 : I64) }") {
        success rem decl => String.beq (Text.rest rem) "",
        fail _ => false
    }

/// Regression test for `type_cons_one_group_content`'s missing
/// `skip_spaces`: a newline right after a constructor field group's
/// opening `(` (before the first field name) — real usage:
/// `std/map.mo`'s `Buckets16` constructor writes its opening paren and
/// first field name on separate lines. Pre-existing bug (not introduced
/// by the multi-name fix above), just never previously exercised by any
/// single-line test.
#[test]
def test_type_constructor_group_leading_newline : Bool :=
    match type_parser (Text.of_string "type Buckets3 { buckets (\n  b0 b1 b2 : I64) }") {
        success rem decl => String.beq (Text.rest rem) "",
        fail _ => false
    }

/// Regression test for `type_cons_group_colon`'s backtrack-to-bare-type
/// fallback: `map (Buckets16 K V)` — a bare/unnamed field whose type is
/// itself a multi-identifier application — looks exactly like "several
/// field names with no type" until the trailing `:` check fails; the
/// multi-name loop above must then re-parse the WHOLE thing as a bare
/// type expression from where the field started, not hard-fail. Real
/// usage: `std/map.mo`'s `HashMap` constructor.
#[test]
def test_type_constructor_bare_multi_word_type : Bool :=
    match type_parser (Text.of_string "type HashMap K V { map (Buckets16 K V) }") {
        success rem decl => String.beq (Text.rest rem) "",
        fail _ => false
    }

#[test]
def test_type_implicit_no_parens : Bool :=
    match type_parser (Text.of_string "type All { mk {A : Type} (val : A) }") {
        success rem decl => String.beq (Text.rest rem) "",
        fail _ => false
    }

// --- def-level implicit param clause tests ---
// `{A: Type}`'s content is intentionally discarded (see
// `def_implicit_close`'s doc comment) — these check that the def's
// EXPLICIT params still come through correctly afterward, not just that
// parsing doesn't crash.

#[test]
def test_def_implicit_single_name : Bool :=
    match def_parser (Text.of_string "def id {A : Type} (x : A) : A := x") {
        success rem out => match out.kind {
            def_d d => match d {
                ParseDef.mk {name := _name, typ := _typ, term, constraints := _constraints, attrs := _attrs, vis := _vis, ..} => match term.kind {
                    ParseTermKind.lam dbg _ptyp _body => Similar.similar dbg (Identifier.id "x"),
                    _ => false,
                }
            },
            _ => false,
        },
        fail _ => false
    }

#[test]
def test_def_implicit_multi_name : Bool :=
    match def_parser (Text.of_string "def create_node {K V : Type} (key : K) (val : V) : K := key") {
        success rem out => match out.kind {
            def_d d => match d {
                ParseDef.mk {name := _name, typ := _typ, term, constraints := _constraints, attrs := _attrs, vis := _vis, ..} =>
                    // Exactly the two EXPLICIT params should have made it
                    // through as lambdas — {K V : Type}'s two names must
                    // not have leaked in as extra bindings.
                    match term.kind {
                        ParseTermKind.lam dbg1 _ inner => outer_binding_ok dbg1 inner,
                        _ => false,
                    }
            },
            _ => false,
        },
        fail _ => false
    }

#[partial]
def outer_binding_ok (dbg1 : Identifier) (inner : ParseTerm) : Bool :=
    Similar.similar dbg1 (Identifier.id "key") && inner_binding_ok inner

#[partial]
def inner_binding_ok (t : ParseTerm) : Bool := match t.kind {
    ParseTermKind.lam dbg2 _ body =>
        Similar.similar dbg2 (Identifier.id "val") && is_body_non_lambda body,
    _ => false,
}

#[partial]
def is_body_non_lambda (t : ParseTerm) : Bool := match t.kind {
    ParseTermKind.lam _ _ _ => false,
    _ => true,
}

// --- Def-param brace-declaration convenience tests (Phase 7 of
// plans/implementations/named-field-construction.md) ---

#[test]
def test_def_params_brace_block_matches_paren_form : Bool :=
    match def_parser (Text.of_string "def scale {factor : I64, p : I64} : I64 := factor * p") {
        success rem out => match out.kind {
            def_d d => match d {
                ParseDef.mk {name := _name, typ := _typ, term, constraints := _constraints, attrs := _attrs, vis := _vis, ..} =>
                    match term.kind {
                        ParseTermKind.lam dbg1 _ inner =>
                            Similar.similar dbg1 (Identifier.id "factor")
                                && inner_binding_ok_named inner "p",
                        _ => false,
                    }
            },
            _ => false,
        },
        fail _ => false
    }

#[partial]
def inner_binding_ok_named (t : ParseTerm) (expected_name : String) : Bool := match t.kind {
    ParseTermKind.lam dbg2 _ body =>
        Similar.similar dbg2 (Identifier.id expected_name) && is_body_non_lambda body,
    _ => false,
}

#[test]
def test_def_params_brace_block_single_field_still_implicit : Bool :=
    // `{ x : T }` (one comma-less field) still means an implicit/forall
    // param, unaffected by this plan -- `def_params_try_brace_block` is
    // structurally unreachable here (`def_implicit_close` only falls
    // through to it on a genuine `}`-expected failure, which a comma-less
    // clause never produces).
    match def_parser (Text.of_string "def f {x : Type} (y : x) : x := y") {
        success rem out => match out.kind {
            def_d d => match d {
                ParseDef.mk {name := _name, typ := _typ, term, constraints := _constraints, attrs := _attrs, vis := _vis, ..} =>
                    match term.kind {
                        ParseTermKind.lam dbg _ body =>
                            Similar.similar dbg (Identifier.id "y") && is_body_non_lambda body,
                        _ => false,
                    }
            },
            _ => false,
        },
        fail _ => false
    }

#[test]
def test_def_params_implicit_multi_name_form_still_unaffected : Bool :=
    // `{K V : Type}` (existing test_def_implicit_multi_name coverage,
    // re-asserted here specifically as this phase's own regression pin)
    // must still parse as an implicit clause, not attempt (and fail on,
    // since it has no commas) the new brace-block form.
    match def_parser (Text.of_string "def create_node {K V : Type} (key : K) (val : V) : K := key") {
        success rem out => match out.kind {
            def_d d => match d {
                ParseDef.mk {name := _name, typ := _typ, term, constraints := _constraints, attrs := _attrs, vis := _vis, ..} =>
                    match term.kind {
                        ParseTermKind.lam dbg1 _ inner => outer_binding_ok dbg1 inner,
                        _ => false,
                    }
            },
            _ => false,
        },
        fail _ => false
    }

#[test]
def test_def_params_brace_block_default_now_accepted : Bool :=
    // `:=` defaults in the brace-block form are now accepted (gap §5):
    // parsed and stored on ParseParam.default, matching the Rust host.
    match def_parser (Text.of_string "def scale {factor : I64 := 1, p : I64} : I64 := factor * p") {
        success rem _ => String.beq (Text.rest rem) "",
        fail _ => false
    }

// -------------------------------------------------------------------
// Phase 5 of `plans/implementations/struct-field-destructuring.md`:
// brace-field declaration convenience on `type` constructors
// (`circle { radius : F64, border : Bool }`, alongside the existing
// `circle (radius : F64) (border : Bool)`).
// -------------------------------------------------------------------

#[partial]
def params_similar (a : List Param) (b : List Param) : Bool :=
    match a {
        List.empty => match b { List.empty => true, List.cons _ _ => false },
        List.cons pa ra =>
            match b {
                List.empty => false,
                List.cons pb rb => Similar.similar pa pb && params_similar ra rb,
            }
    }

#[partial]
def cons_list_params_similar (a : List InductConstructor) (b : List InductConstructor) : Bool :=
    match a {
        List.empty => match b { List.empty => true, List.cons _ _ => false },
        List.cons ca ra =>
            match b {
                List.empty => false,
                List.cons cb rb =>
                    match ca {
                        InductConstructor.mk _ pa _ =>
                            match cb { InductConstructor.mk _ pb _ => params_similar pa pb }
                    } && cons_list_params_similar ra rb,
            }
    }

#[partial]
def decl_lists_cons_params_similar (xs : List Decl) (ys : List Decl) : Bool :=
    match xs {
        List.cons a _ => match ys {
            List.cons b _ => decl_cons_params_similar a b,
            List.empty => false,
        },
        List.empty => false,
    }

def decl_cons_params_similar (a : Decl) (b : Decl) : Bool :=
    match a {
        Decl.inductive_d inda =>
            match inda {
                Inductive.mk _ _ _ consa _ _ =>
                    match b {
                        Decl.inductive_d indb =>
                            match indb { Inductive.mk _ _ _ consb _ _ => cons_list_params_similar consa consb },
                        _ => false,
                    }
            },
        _ => false,
    }

#[test]
def test_type_cons_brace_form_matches_paren_form : Bool :=
    // Both constructors need >= 2 fields: a single-field, comma-less
    // brace group is structurally identical to this constructor's own
    // per-constructor implicit type-param clause and is consumed there
    // FIRST -- see `test_type_cons_brace_form_single_field_still_implicit`
    // below (same boundary case `core/`'s own Phase 0 has).
    match type_parser (Text.of_string "type Shape { circle { radius : F64, border : Bool }, rectangle { width : F64, height : F64 }, }") {
        success _ brace_out =>
            match type_parser (Text.of_string "type Shape { circle (radius : F64) (border : Bool), rectangle (width : F64) (height : F64), }") {
                success _ paren_out => decl_lists_cons_params_similar (lower_parse_decl lower_ctx_bare brace_out) (lower_parse_decl lower_ctx_bare paren_out),
                fail _ => false,
            },
        fail _ => false,
    }

/// The `!`/`?`/`%` multiplicity prefixes were removed from the grammar:
/// a constructor field carrying one is now a parse error, brace form
/// included. Mirrors the Rust reference's own
/// `test_constructor_brace_form_multiplicity_prefix`.
#[test]
def test_type_cons_brace_form_multiplicity_prefix : Bool :=
    match type_parser (Text.of_string "type Wrapper { wrap { !val : String, tag : String }, }") {
        success _ _ => false,
        fail _ => true,
    }

#[test]
def test_type_cons_brace_form_rejects_default_value : Bool :=
    // Single field but WITH a default -- disambiguates away from the
    // implicit-clause grammar (no `:=` support there either), so this
    // must be rejected by `type_cons_brace_to_constructor`, not silently
    // swallowed as a discarded implicit clause.
    match type_parser (Text.of_string "type Shape { circle { radius : F64 := 1.0 }, }") {
        success _ _ => false,
        fail _ => true,
    }

#[test]
def test_type_cons_brace_form_single_field_still_implicit : Bool :=
    // A single, comma-less, default-less field is consumed as this
    // constructor's own per-constructor implicit type-param clause, same
    // boundary case `core/`'s own Phase 0 has for `constructor_parser`'s
    // `implicit_params` -- the constructor ends up with ZERO real params
    // from this clause (matching `type_cons_implicit`'s existing
    // behavior), not one, since this plan's brace-field form is never
    // reached for it.
    match type_parser (Text.of_string "type Wrapper { wrap { val : String }, }") {
        success _ out =>
            match out.kind {
                ParseDeclKind.inductive_d ind =>
                    match ind {
                        ParseInductive.mk _ _ _ cons _ _ =>
                            match cons {
                                List.cons c _ =>
                                    match c { ParseInductConstructor.mk _ params _ => I64.beq (List.length params) 0 },
                                List.empty => false,
                            }
                    },
                _ => false,
            },
        fail _ => false,
    }

#[test]
def test_type_cons_paren_form_still_parses_unchanged : Bool :=
    match type_parser (Text.of_string "type Pair A B { pair (first : A) (second : B), }") {
        success _ out =>
            match out.kind {
                ParseDeclKind.inductive_d ind =>
                    match ind {
                        ParseInductive.mk _ _ _ cons _ _ =>
                            match cons {
                                List.cons c _ =>
                                    match c { ParseInductConstructor.mk _ params _ => I64.beq (List.length params) 2 },
                                List.empty => false,
                            }
                    },
                _ => false,
            },
        fail _ => false,
    }

// --- TypeConstraint parsing tests ---

#[test]
def test_type_constraint_one_simple : Bool :=
    match type_constraint_one (Text.of_string "Functor F") {
        success rem _ => String.beq (Text.rest rem) "",
        fail _ => false
    }

#[test]
def test_type_constraint_one_two_vars : Bool :=
    match type_constraint_one (Text.of_string "HAdd A A A") {
        success rem _ => String.beq (Text.rest rem) "",
        fail _ => false
    }

#[test]
def test_type_constraint_one_no_vars : Bool :=
    match type_constraint_one (Text.of_string "Show") {
        success rem _ => String.beq (Text.rest rem) "",
        fail _ => false
    }

#[test]
def test_type_constraint_list_single : Bool :=
    match type_constraint_list (Text.of_string "Functor F") {
        success rem _ => String.beq (Text.rest rem) "",
        fail _ => false
    }

#[test]
def test_type_constraint_list_multi : Bool :=
    match type_constraint_list (Text.of_string "Functor F, Applicative M") {
        success rem _ => String.beq (Text.rest rem) "",
        fail _ => false
    }

#[test]
def test_type_constraint_list_empty : Bool :=
    match type_constraint_list (Text.of_string "") {
        success rem _ => String.beq (Text.rest rem) "",
        fail _ => false
    }

/// Strengthened beyond a bare `success` check: `class_close` used to
/// hardcode an empty constraint list regardless of what was actually
/// parsed (see `class_params`'s doc comment) — a test that only checked
/// `success`/`rem == ""` couldn't have caught that.
#[test]
def test_class_with_constraints : Bool :=
    match class_parser (Text.of_string "class [Functor F] Applicative F { def pure (a : A) : F A }") {
        success rem out =>
            String.beq (Text.rest rem) "" && (match out.kind {
                class_d c => class_has_one_functor_f_constraint c,
                _ => false
            }),
        fail _ => false
    }

#[partial]
def class_has_one_functor_f_constraint (c : ParseClass) : Bool :=
    match c {
        ParseClass.mk _name _params constraints _methods _vis _ _ =>
            match constraints {
                List.cons tc rest => constraint_is_functor_f tc && list_is_empty_tc rest,
                List.empty => false
            }
    }

#[partial]
def constraint_is_functor_f (tc : TypeConstraint) : Bool :=
    match tc {
        TypeConstraint.mk cls vars =>
            Similar.similar cls (NamePath.mk (List.cons (Identifier.id "Functor") List.empty))
                && (match vars {
                    List.cons v _ => Similar.similar v (Identifier.id "F"),
                    List.empty => false
                })
    }

#[partial]
def list_is_empty_tc (cs : List TypeConstraint) : Bool :=
    match cs {
        List.empty => true,
        List.cons _ _ => false
    }

#[test]
def test_instance_with_constraints : Bool :=
    match instance_parser (Text.of_string "instance [Show A] Show A { def m := a }") {
        success rem _ => String.beq (Text.rest rem) "",
        fail _ => false
    }

/// Regression test for `skip_one_attr`: an attributed instance method
/// (`#[terminating] def ... := ...`) — previously broke the ENTIRE
/// enclosing `instance` block, since `instance_methods` skipped
/// docstrings but not `#[...]` attributes before checking for `def`.
/// Real usage: `std/map.mo`'s `instance [BOrd K] Map BTreeMap { ...
/// #[terminating] def insert ... }`.
#[test]
def test_instance_method_with_attribute : Bool :=
    match instance_parser (Text.of_string "instance Show A { #[terminating] def m := a }") {
        success rem _ => String.beq (Text.rest rem) "",
        fail _ => false
    }

/// Regression test for the `instance {Param : Type} Class ...` implicit
/// binder (unlike `def`'s implicit params, these are captured for real —
/// see `instance_implicit_params_loop`'s doc comment).
#[test]
def test_instance_implicit_params : Bool :=
    match instance_parser (Text.of_string "instance {A : Type} Show A { def show x := x }") {
        success rem out =>
            String.beq (Text.rest rem) "" && (match out.kind {
                instance_d i => instance_has_one_param_named_A i,
                _ => false
            }),
        fail _ => false
    }

#[partial]
def instance_has_one_param_named_A (i : ParseInstance) : Bool :=
    match i {
        ParseInstance.mk _name _cls _constraints _args _vis implicit_params _defs =>
            match implicit_params {
                List.cons p rest => param_named_A p && list_is_empty rest,
                List.empty => false
            }
    }

#[partial]
def param_named_A (p : ParseParam) : Bool :=
    match p {
        ParseParam.mk pname _typ _mult _default _attrs => Similar.similar pname (Identifier.id "A")
    }

#[partial]
def list_is_empty (ps : List ParseParam) : Bool :=
    match ps {
        List.empty => true,
        List.cons _ _ => false
    }

/// Multi-name implicit clause `{K V : Type}` — both names should produce
/// their own `Param`, sharing the type (mirrors `test_def_implicit_multi_name`
/// but, unlike that test, both names must actually survive into the AST).
#[test]
def test_instance_implicit_params_multi_name : Bool :=
    match instance_parser (Text.of_string "instance {K V : Type} Show K { def show x := x }") {
        success rem out =>
            String.beq (Text.rest rem) "" && (match out.kind {
                instance_d i => instance_has_two_params_named_K_V i,
                _ => false
            }),
        fail _ => false
    }

#[partial]
def instance_has_two_params_named_K_V (i : ParseInstance) : Bool :=
    match i {
        ParseInstance.mk _name _cls _constraints _args _vis implicit_params _defs =>
            match implicit_params {
                List.cons p1 rest1 =>
                    match rest1 {
                        List.cons p2 rest2 =>
                            param_named_K p1 && param_named_V p2 && list_is_empty rest2,
                        List.empty => false
                    },
                List.empty => false
            }
    }

#[partial]
def param_named_K (p : ParseParam) : Bool :=
    match p {
        ParseParam.mk pname _typ _mult _default _attrs => Similar.similar pname (Identifier.id "K")
    }

#[partial]
def param_named_V (p : ParseParam) : Bool :=
    match p {
        ParseParam.mk pname _typ _mult _default _attrs => Similar.similar pname (Identifier.id "V")
    }

/// Strengthened beyond a bare `success` check — same rationale as
/// `test_class_with_constraints`: `class_close` used to hardcode an
/// empty *params* list too, regardless of what `(F : Type -> Type)`
/// actually parsed.
#[test]
def test_class_with_paren_params : Bool :=
    match class_parser (Text.of_string "class Functor (F : Type -> Type) { def map (f : A -> B) : F A -> F B }") {
        success rem out =>
            String.beq (Text.rest rem) "" && (match out.kind {
                class_d c => class_has_one_param_named_F c,
                _ => false
            }),
        fail _ => false
    }

#[partial]
def class_has_one_param_named_F (c : ParseClass) : Bool :=
    match c {
        ParseClass.mk _name params _constraints _methods _vis _ _ =>
            match params {
                List.cons p rest => param_named_F p && list_is_empty rest,
                List.empty => false
            }
    }

#[partial]
def param_named_F (p : ParseParam) : Bool :=
    match p {
        ParseParam.mk pname _typ _mult _default _attrs => Similar.similar pname (Identifier.id "F")
    }

/// Strengthened beyond a bare `success` check: verifies the `:= List`
/// default actually reaches the parsed `Param`, not just that the whole
/// clause parses without error.
#[test]
def test_class_with_default_param : Bool :=
    match class_parser (Text.of_string
        "class FromListLiteral (L : Type -> Type := List) { def cons (a : A) : L A -> L A }") {
        success rem out =>
            String.beq (Text.rest rem) "" && (match out.kind {
                class_d c => class_has_one_param_L_with_default c,
                _ => false
            }),
        fail _ => false
    }

#[partial]
def class_has_one_param_L_with_default (c : ParseClass) : Bool :=
    match c {
        ParseClass.mk _name params _constraints _methods _vis _ _ =>
            match params {
                List.cons p rest => param_named_L_with_default p && list_is_empty rest,
                List.empty => false
            }
    }

#[partial]
def param_named_L_with_default (p : ParseParam) : Bool :=
    match p {
        ParseParam.mk pname _typ _mult default _attrs =>
            Similar.similar pname (Identifier.id "L") && (match default {
                Option.some _ => true,
                Option.none => false
            })
    }

/// Regression test for the nested-parens bug: the previous param parser
/// used `take_while is_not_close_paren`, which stops at the *first* `)`
/// rather than the matching one — breaking outright on any nested paren
/// inside a class param's type. `std/map.mo`'s very first decl has this
/// exact shape.
#[test]
def test_class_with_nested_paren_param_type : Bool :=
    match class_parser (Text.of_string "class Map (M: (K : Type) -> (V : Type) -> Type) { def empty : M K V }") {
        success rem _ => String.beq (Text.rest rem) "",
        fail _ => false
    }

/// Does this parse-stage term reference exactly the written name
/// `expected`? `ParseTermKind.var` carries a `NameRef` -- the name AS
/// WRITTEN -- rather than the `(idx, DebugName)` pair the canonical
/// `Term.var` carries, so a structural test asks about the name, not an
/// index. Tests that genuinely care about the INDEX lower first instead.
#[partial]
def parse_var_named (t : ParseTerm) (expected : String) : Bool :=
    match t.kind {
        ParseTermKind.var nref => parse_nref_named nref expected,
        ParseTermKind.var_macro nref => parse_nref_named nref expected,
        _ => false,
    }

#[partial]
def parse_nref_named (nref : NameRef) (expected : String) : Bool :=
    match name_ref_to_string nref {
        Option.some s => String.beq s expected,
        Option.none => false,
    }

// ─── Term parser tests (Phase 1) ───────────────────────────────────────

#[test]
def test_t_var_bound : Bool :=
    let ctx : ParseLowerCtx := { binders := List.cons (Identifier.id "x") List.empty, opened := List.empty, locs := Option.none } in
    match expression (Text.of_string "x") {
        success rem out =>
            match (lower_parse_term ctx out) {
                Term.var idx dbg =>
                    I64.beq idx 0 && String.beq (Text.rest rem) "",
                Term.lam _ _ _ => false,
                Term.pi _ _ _ => false, Term.app _ _ => false,
                Term.lit _ => false, Term.ntv _ => false,
                Term.con _ => false, Term.sort _ => false, Term.hole => false,
                Term.cubical _ => false,
                Term.quote_ _ => false, Term.var_macro _ _ => false, Term.ctx _ _ => false,
                Term.elim _ => false, Term.proj _ _ _ => false
            },
        fail _ => false
    }

#[test]
def test_t_var_unbound : Bool :=
    match expression (Text.of_string "y") {
        success rem out =>
            match (lower_parse_term lower_ctx_bare out) {
                Term.var idx dbg =>
                    I64.beq idx sentinel && String.beq (Text.rest rem) "",
                Term.lam _ _ _ => false,
                Term.pi _ _ _ => false, Term.app _ _ => false,
                Term.lit _ => false, Term.ntv _ => false,
                Term.con _ => false, Term.sort _ => false, Term.hole => false,
                Term.cubical _ => false,
                Term.quote_ _ => false, Term.var_macro _ _ => false, Term.ctx _ _ => false,
                Term.elim _ => false, Term.proj _ _ _ => false
            },
        fail _ => false
    }

#[test]
def test_t_var_shadow : Bool :=
    // In [x, y, x] (outer x first), the inner x should be index 0
    let x : Identifier := Identifier.id "x" in
    let y : Identifier := Identifier.id "y" in
    let ctx : ParseLowerCtx := { binders := List.cons y (List.cons x (List.cons x List.empty)), opened := List.empty, locs := Option.none } in
    match expression (Text.of_string "x") {
        success rem out =>
            match (lower_parse_term ctx out) {
                Term.var idx dbg =>
                    I64.beq idx 1 && String.beq (Text.rest rem) "",
                Term.lam _ _ _ => false,
                Term.pi _ _ _ => false, Term.app _ _ => false,
                Term.lit _ => false, Term.ntv _ => false,
                Term.con _ => false, Term.sort _ => false, Term.hole => false,
                Term.cubical _ => false,
                Term.quote_ _ => false, Term.var_macro _ _ => false, Term.ctx _ _ => false,
                Term.elim _ => false, Term.proj _ _ _ => false
            },
        fail _ => false
    }

// ─── `Sort u`: the level-variable form (W1.3) ─────────────────────────

/// `Sort 2` must still take the NUMERAL path and lower to a
/// `SortLevel.concrete`. This is the regression guard for adding the
/// variable arm: if the numeral arm stopped being tried first, every
/// `Sort N` in the corpus would silently become a level variable named by
/// its digits -- which is why this asserts the `concrete` SHAPE and not
/// merely that some level survived.
#[test]
def test_sort_numeral_still_parses_concrete : Bool :=
    match expression (Text.of_string "Sort 2") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind {
                ParseTermKind.sort level =>
                    match level {
                        SortLevel.concrete u => I64.beq u 2,
                        _ => false,
                    },
                _ => false,
            },
        fail _ => false
    }

/// `Sort u` is the form that had NO representation before this change: the
/// parse-level sort carried a bare `I64`, so a level variable could not be
/// built at all.
#[test]
def test_sort_variable_parses_as_a_level_var : Bool :=
    match expression (Text.of_string "Sort u") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind {
                ParseTermKind.sort level => match level {
                    SortLevel.var name => Similar.similar name (Identifier.id "u"),
                    _ => false,
                },
                _ => false,
            },
        fail _ => false
    }

/// A BARE `Sort` (no numeral, no variable) must still fall through to
/// the ordinary variable path and reach the hole-typed `Sort` global --
/// the pre-W1.1b behaviour that everything before this work relied on.
#[test]
def test_bare_sort_is_still_an_ordinary_variable : Bool :=
    match expression (Text.of_string "Sort") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind {
                ParseTermKind.var _ => true,
                _ => false,
            },
        fail _ => false
    }

// ─── `Sort (max u v)`: the level-expression form (W1.4 grammar) ───────
//
// Before this arm, `(` failed both the numeral and the identifier arm, so
// `Sort (max u v)` silently parsed as an APPLICATION of the hole-typed
// `Sort` global -- the same wrong reading W1.1b removed for `Sort 1`.

#[partial]
def level_is_max_u_v (level : SortLevel) : Bool :=
    match level {
        SortLevel.max left right =>
            match left {
                SortLevel.var n => Similar.similar n (Identifier.id "u"),
                _ => false,
            } &&
            match right {
                SortLevel.var n => Similar.similar n (Identifier.id "v"),
                _ => false,
            },
        _ => false,
    }

#[test]
def test_sort_max_parses_as_a_level_max : Bool :=
    match expression (Text.of_string "Sort (max u v)") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind {
                ParseTermKind.sort level => level_is_max_u_v level,
                _ => false,
            },
        fail _ => false
    }

#[test]
def test_sort_nested_max_parses : Bool :=
    match expression (Text.of_string "Sort (max (max u v) w)") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind {
                ParseTermKind.sort level => match level {
                    SortLevel.max left right =>
                        level_is_max_u_v left &&
                        match right {
                            SortLevel.var n => Similar.similar n (Identifier.id "w"),
                            _ => false,
                        },
                    _ => false,
                },
                _ => false,
            },
        fail _ => false
    }

/// `maxish` is not `max`: the keyword needs a word boundary, so this keeps
/// the pre-existing application reading of `Sort (…)`.
#[test]
def test_sort_max_needs_a_word_boundary : Bool :=
    match expression (Text.of_string "Sort (maxish u v)") {
        success _ out =>
            match out.kind {
                ParseTermKind.sort _ => false,
                ParseTermKind.app _ _ => true,
                _ => false,
            },
        fail _ => false
    }

#[test]
def test_t_lambda_identity : Bool :=
    // fn x => x  →  lam (named "x") (hole) (var 0 (named "x"))
    match expression (Text.of_string "fn x => x") {
        success rem out =>
            match out.kind {
                ParseTermKind.lam dbg typ body =>
                    match typ.kind {
                        ParseTermKind.hole => String.beq (Text.rest rem) "",
                        ParseTermKind.var _ => false, ParseTermKind.lam _ _ _ => false,
                        ParseTermKind.forall _ _ _ => false, ParseTermKind.pi _ _ _ => false,
                        ParseTermKind.app _ _ => false, ParseTermKind.lit _ => false,
                        ParseTermKind.sort _ => false,
                        ParseTermKind.var_macro _ => false, ParseTermKind.quote_ _ => false,
                        ParseTermKind.do_ _ => false, ParseTermKind.dict_hint _ => false
                    },
                ParseTermKind.var _ => false, ParseTermKind.forall _ _ _ => false,
                ParseTermKind.pi _ _ _ => false, ParseTermKind.app _ _ => false,
                ParseTermKind.lit _ => false,
                ParseTermKind.sort _ => false, ParseTermKind.hole => false,
                ParseTermKind.var_macro _ => false, ParseTermKind.quote_ _ => false,
                ParseTermKind.do_ _ => false, ParseTermKind.dict_hint _ => false
            },
        fail _ => false
    }

#[test]
def test_t_lambda_nested : Bool :=
    // fn x => fn y => y  →  lam/named/x (lam/named/y (var 0))
    match expression (Text.of_string "fn x => fn y => y") {
        success rem out => String.beq (Text.rest rem) "",
        fail _ => false
    }

/// Regression test for `lambda_names`: `fn a b c => body` multi-param
/// sugar for `fn a => fn b => fn c => body` — previously only a single
/// name was ever accepted, blocking `std/map.mo`'s own `fn r ka va =>
/// ...` (extremely common throughout the corpus). Checks the SHAPE
/// nests correctly (3 lambdas deep), not just that it parses.
#[test]
def test_t_lambda_multi_param : Bool :=
    match expression (Text.of_string "fn a b c => a") {
        success rem out => String.beq (Text.rest rem) "" && term_is_three_deep_lam out,
        fail _ => false
    }

#[partial]
def term_is_three_deep_lam (t : ParseTerm) : Bool :=
    match t.kind {
        ParseTermKind.lam _dbg1 _typ1 body1 =>
            match body1.kind {
                ParseTermKind.lam _dbg2 _typ2 body2 =>
                    match body2.kind {
                        ParseTermKind.lam _dbg3 _typ3 _body3 => true,
                        _ => false
                    },
                _ => false
            },
        _ => false
    }

#[test]
def test_t_app_simple : Bool :=
    // f x  →  app (var SENTINEL f) (var SENTINEL x)
    match expression (Text.of_string "f x") {
        success rem out => String.beq (Text.rest rem) "",
        fail _ => false
    }

#[test]
def test_t_app_chain : Bool :=
    // f x y  →  app (app (var SENTINEL f) (var SENTINEL x)) (var SENTINEL y)
    match expression (Text.of_string "f x y") {
        success rem out => String.beq (Text.rest rem) "",
        fail _ => false
    }

#[test]
def test_t_operator : Bool :=
    // a ++ b  →  app (app (var SENTINEL _) (var SENTINEL a)) (var SENTINEL b)
    match expression (Text.of_string "a ++ b") {
        success rem out => String.beq (Text.rest rem) "",
        fail _ => false
    }

/// Regression test for the operator-resolution fix: the parsed term's
/// own head must now NAME the operator symbol itself
/// (`DebugName.named (Identifier.id "++")`), not `DebugName.unnamed` --
/// see `expr_climb_op_rhs_expr`'s own doc comment for why this is what
/// makes `lang.scope`'s `resolve_infix_decls` able to resolve it later.
#[test]
def test_t_operator_preserves_op_name : Bool :=
    match expression (Text.of_string "a ++ b") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind {
                ParseTermKind.app fun_outer _arg_outer =>
                    match fun_outer.kind {
                        ParseTermKind.app op_var _lhs =>
                            parse_var_named op_var "++",
                        _ => false,
                    },
                _ => false,
            },
        fail _ => false
    }

/// Regression test for expr_climb's precedence-climbing rewrite:
/// `a |> f |> g` must parse LEFT-associatively (matching `|>`'s
/// op_table entry, `OpEntry.mk "|>" 5 false`) as `g(f(a))` —
/// `App(g, App(f, a))` — not right-associatively as `f(g)(a)` (the
/// previous behavior: every operator recursed into a fresh top-level
/// `expression` call for its RHS, greedily consuming any FURTHER
/// same-precedence operator into that RHS regardless of op_table's
/// declared associativity). This exact shape — 3+ chained `|>` at the
/// same precedence — is examples/hello.mo's entire `main` function.
#[test]
def test_t_operator_chain_left_associative : Bool :=
    match expression (Text.of_string "a |> f |> g") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind {
                ParseTermKind.app fun_outer arg_outer =>
                    parse_var_named fun_outer "g" &&
                    match arg_outer.kind {
                        ParseTermKind.app fun_inner arg_inner =>
                            parse_var_named fun_inner "f" && parse_var_named arg_inner "a",
                        _ => false,
                    },
                _ => false,
            },
        fail _ => false
    }

#[test]
def test_t_parens : Bool :=
    // (x)  →  var (SENTINEL, x)
    match expression (Text.of_string "(x)") {
        success rem out => String.beq (Text.rest rem) "",
        fail _ => false
    }

/// Regression test for `paren_try_ann`: a type ascription inside parens
/// (`(x : List I64)`) parses on its own — previously unparseable,
/// blocking real corpus usage like `lang/json.mo`'s `(List.empty : List
/// String)`.
#[test]
def test_t_paren_type_ascription : Bool :=
    match expression (Text.of_string "(x : List I64)") {
        success rem out => String.beq (Text.rest rem) "",
        fail _ => false
    }

/// Pins the ASSCRIPTION'S DESUGARING (`paren_ann_value`), which the
/// `String.beq (Text.rest rem) ""` test above cannot see: `(x : List I64)` must
/// parse to `app (lam __ann_asc (List I64) (var __ann_asc)) x`, not to a
/// bare `x`. A regression here is silent at parse time and only shows up
/// much later as a wrong instance (`Map.empty` falling to the class
/// default — see `paren_try_ann`'s doc comment for the measured IR), so
/// asserting the shape is the only cheap place to catch it.
#[test]
def test_t_paren_type_ascription_desugars : Bool :=
    match expression (Text.of_string "(x : List I64)") {
        success _ out =>
            match out.kind {
                app f a =>
                    match f.kind {
                        // The parameter type is `List I64`, an app, not a
                        // hole or a bare var: the ascription's TYPE is
                        // what the desugaring has to carry.
                        lam _name typ body =>
                            match typ.kind {
                                app _ _ =>
                                    match body.kind {
                                        var _nref => true,
                                        _ => false
                                    },
                                _ => false
                            },
                        _ => false
                    },
                _ => false
            },
        fail _ => false
    }

#[test]
def test_t_literal_num : Bool :=
    // 42  →  lit (num 42 i64)
    match expression (Text.of_string "42") {
        success rem out => String.beq (Text.rest rem) "",
        fail _ => false
    }

#[test]
def test_match_simple : Bool :=
    match match_parser (Text.of_string "match x { some a => a, none => 0 }") {
        success rem out =>
            match out.kind {
                lit val =>
                    match val {
                        match_ scrutinee cases => String.beq (Text.rest rem) "",
                        _ => false
                    },
                _ => false
            },
        fail _ => false
    }

#[test]
def test_match_multi : Bool :=
    match match_parser (Text.of_string "match x { zero => 0, one => 1 }") {
        success rem out =>
            match out.kind {
                lit val =>
                    match val {
                        match_ scrutinee cases => String.beq (Text.rest rem) "",
                        _ => false
                    },
                _ => false
            },
        fail _ => false
    }

/// Regression test for `match_case_parser`/`match_case_tail`/
/// `match_cases_parse`: a `//` comment between two match arms (or right
/// after `{`, before the closing `}`) broke parsing — the case-parser
/// entry point and the post-comma tail both only skipped whitespace
/// (`skip_spaces`), never comments (`skip_docstrings`), so the `//`
/// itself was left as the "next thing" a case pattern or `}` needed to
/// match against. Unrelated to UTF-8/em-dashes specifically — any `//`
/// comment reproduces it. Found via `check_file`/`decls_parser_strict`
/// failing to strict-parse `lang/parser/combinators.mo`'s own
/// `utf8_char_width`, which has exactly this shape.
#[test]
def test_match_case_comment_between_arms : Bool :=
    let src : String := "match x {\n\tzero => 0,\n\t// a comment right here\n\tone => 1\n}" in
    match match_parser (Text.of_string src) {
        success rem out =>
            match out.kind {
                lit val =>
                    match val {
                        match_ scrutinee cases => String.beq (Text.rest rem) "",
                        _ => false
                    },
                _ => false
            },
        fail _ => false
    }

/// Regression test for `match_case_arg_names`: a constructor pattern
/// binding 2+ names (`List.cons x rest => ...`, the single most common
/// match-arm shape in this entire codebase) used to only ever parse the
/// FIRST bound name — `many0 identifier (skip_spaces rem)` skipped
/// whitespace once before the first attempt, not between each one
/// `many0` itself tries, so anything past the first name (`rest`) was
/// left dangling and broke the subsequent `=>` match. Confirmed this
/// blocked `lang/types.mo`'s own canonical `list_rev_loop` from
/// re-parsing via the self-hosted parser.
#[test]
def test_match_case_multi_arg_pattern : Bool :=
    match match_parser (Text.of_string "match xs { List.cons x rest => 1, List.empty => 0 }") {
        success rem out => String.beq (Text.rest rem) "",
        fail _ => false
    }

/// The parsed bound names must actually reach the resulting `MatchCase`
/// (a previous version hardcoded an empty `args` list regardless of
/// what `match_case_arg_names` parsed — used downstream by
/// `lang/typecheck/infer.mo`'s `type_check_match_case` to bind them as
/// locals).
#[test]
def test_match_case_arg_names_captured : Bool :=
    match match_case_parser (Text.of_string "List.cons x rest => 1") {
        success rem out => String.beq (Text.rest rem) "" && match_case_has_two_args out,
        fail _ => false
    }

#[partial]
def match_case_has_two_args (mc : ParseMatchCase) : Bool :=
    match mc {
        ParseMatchCase.mk { args, .. } =>
            match args {
                List.cons a1 rest1 =>
                    match rest1 {
                        List.cons a2 rest2 =>
                            Similar.similar a1 (Identifier.id "x")
                                && Similar.similar a2 (Identifier.id "rest")
                                && (match rest2 { List.empty => true, _ => false }),
                        List.empty => false
                    },
                List.empty => false
            }
    }

/// Regression test for `match_case_arrow`'s `ctx` extension: a match
/// arm's body referencing one of its own bound names (`mk name _ _ =>
/// name`, `examples/optics.mo`'s own `get_name`) must resolve as a
/// properly-indexed BOUND variable (`Term.var <real index> ...`), not a
/// free one (`Term.var sentinel ...`) — the parse would "succeed"
/// either way (a free-variable reference is never a parse error), so
/// this checks the actual resolved index, not just success.
#[test]
def test_match_case_body_resolves_bound_name : Bool :=
    match match_case_parser (Text.of_string "mk name other => name") {
        success rem out => String.beq (Text.rest rem) "" && match_case_body_var_is_bound out,
        fail _ => false
    }

#[partial]
def match_case_body_var_is_bound (mc : ParseMatchCase) : Bool :=
    match mc {
        ParseMatchCase.mk { args, body, .. } =>
            // A name-resolution assertion: lower under the arm's own
            // pattern binders, exactly as `lower_parse_match_case` does.
            match (lower_parse_term (lower_ctx_bind_all args lower_ctx_bare) body) {
                Term.var idx _dbg => Bool.not (I64.beq idx sentinel),
                _ => false
            }
    }

// -------------------------------------------------------------------
// Phase 6 of `plans/implementations/struct-field-destructuring.md`:
// `FieldPattern` + match-case parsing (no elaboration yet -- a parsed
// field-pattern case's `field_pattern` stays `Option.some`, unresolved,
// and `args`/`body` are indexed in WRITTEN field order, not the target
// constructor's declared order yet).
// -------------------------------------------------------------------

#[test]
def test_match_case_bare_field_pattern : Bool :=
    match match_case_parser (Text.of_string "{ a, b } => a") {
        success rem out => String.beq (Text.rest rem) "" && match_case_is_bare_with_two_fields out,
        fail _ => false
    }

#[partial]
def match_case_is_bare_with_two_fields (mc : ParseMatchCase) : Bool :=
    match mc {
        ParseMatchCase.mk { name, args, field_pattern, .. } =>
            Similar.similar name (Identifier.id "")
                && (match field_pattern { Option.none => true, Option.some _ => false })
                && match args {
                    List.cons a1 rest1 =>
                        match rest1 {
                            List.cons a2 rest2 =>
                                Similar.similar a1 (Identifier.id "a")
                                    && Similar.similar a2 (Identifier.id "b")
                                    && (match rest2 { List.empty => true, _ => false }),
                            List.empty => false,
                        },
                    List.empty => false,
                }
                && match field_pattern {
                    Option.some fp =>
                        match fp {
                            FieldPattern.mk fields rest =>
                                Bool.not rest
                                    && match fields {
                                        List.cons e1 rest1 =>
                                            match rest1 {
                                                List.cons e2 rest2 =>
                                                    field_pattern_entry_eq e1 (Identifier.id "a") (Identifier.id "a")
                                                        && field_pattern_entry_eq e2 (Identifier.id "b") (Identifier.id "b")
                                                        && (match rest2 { List.empty => true, _ => false }),
                                                List.empty => false,
                                            },
                                        List.empty => false,
                                    },
                        },
                    Option.none => false,
                }
    }

#[partial]
def field_pattern_entry_eq (e : FieldPatternEntry) (field : Identifier) (binder : Identifier) : Bool :=
    match e {
        FieldPatternEntry.mk f b => Similar.similar f field && Similar.similar b binder,
    }

#[test]
def test_match_case_bare_field_pattern_rename_and_rest : Bool :=
    match match_case_parser (Text.of_string "{ a := b, .. } => a") {
        success rem out => String.beq (Text.rest rem) "" && match_case_field_pattern_rename_and_rest out,
        fail _ => false
    }

#[partial]
def match_case_field_pattern_rename_and_rest (mc : ParseMatchCase) : Bool :=
    match mc {
        ParseMatchCase.mk { field_pattern, .. } =>
            match field_pattern {
                Option.some field_pattern =>
                    match field_pattern {
                        FieldPattern.mk fields rest =>
                            rest
                                && match fields {
                                    List.cons e1 rest1 =>
                                        field_pattern_entry_eq e1 (Identifier.id "a") (Identifier.id "b")
                                            && (match rest1 { List.empty => true, _ => false }),
                                    List.empty => false,
                                },
                    },
                Option.none => false,
            }
    }

#[test]
def test_match_case_bare_field_pattern_empty : Bool :=
    match match_case_parser (Text.of_string "{ } => 0") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out {
                ParseMatchCase.mk { args, field_pattern, .. } =>
                    (match args { List.empty => true, _ => false })
                        && match field_pattern {
                            Option.some fp =>
                                match fp {
                                    FieldPattern.mk fields rest =>
                                        Bool.not rest && (match fields { List.empty => true, _ => false }),
                                },
                            Option.none => false,
                        },
            },
        fail _ => false
    }

#[test]
def test_match_case_named_field_pattern : Bool :=
    match match_parser (Text.of_string "match s { circle { radius } => radius, rectangle { width, height } => width }")
        {
        success rem out => String.beq (Text.rest rem) "",
        fail _ => false
    }

/// Existing positional cases must still parse via the unchanged third
/// alternative -- `field_pattern` stays `Option.none`.
#[test]
def test_match_case_positional_still_unaffected_by_field_pattern_grammar : Bool :=
    match match_case_parser (Text.of_string "some a => a") {
        success rem out => String.beq (Text.rest rem) "" && match_case_positional_has_no_field_pattern out,
        fail _ => false
    }

#[partial]
def match_case_positional_has_no_field_pattern (mc : ParseMatchCase) : Bool :=
    match mc {
        ParseMatchCase.mk { name, args, field_pattern, .. } =>
            Similar.similar name (Identifier.id "some")
                && (match args { List.cons a1 rest => Similar.similar a1 (Identifier.id "a") && (match rest { List.empty => true, _ => false }), List.empty => false })
                && (match field_pattern { Option.none => true, Option.some _ => false })
    }

// -------------------------------------------------------------------
// Phase 8 of `plans/implementations/struct-field-destructuring.md`:
// `def` parameter destructuring (`def f ({x, y} : T) : R := ...`) --
// desugars to a fixed-name (`__struct_param`) plain param wrapping the
// body in one extra field-pattern `match`, reusing Phase 6/7's own
// machinery verbatim (see `lam_parsed_params`'s own doc comment above).
// -------------------------------------------------------------------

#[test]
def test_def_param_destructured_basic_parses : Bool :=
    match def_parser (Text.of_string "def get_x ({x, y} : Point) : I64 := x") {
        success rem _out => String.beq (Text.rest rem) "",
        fail _ => false
    }

#[test]
def test_def_param_destructured_rename_and_rest_parses : Bool :=
    match def_parser (Text.of_string "def get_x ({x := px, ..} : Point) : I64 := px") {
        success rem _out => String.beq (Text.rest rem) "",
        fail _ => false
    }

/// A plain (non-destructured) `def` param must still parse exactly as
/// before -- confirms `def_explicit_try_destructured`'s new alternative
/// (tried FIRST in `def_explicit_attrs`) doesn't shadow or otherwise
/// affect the ordinary `(x : T)` path.
#[test]
def test_def_param_plain_still_parses_unchanged : Bool :=
    match def_parser (Text.of_string "def add (a b : I64) : I64 := a") {
        success rem _out => String.beq (Text.rest rem) "",
        fail _ => false
    }

/// Written `{y, x}` (`x` written SECOND) must end up innermost (`Term.var
/// 0`) in the wrapped body -- the same "last-written-field-innermost"
/// convention `ctx_of_parsed_params`/`lam_parsed_params` share with
/// every other field-pattern case body in this file (`match_case_field_
/// pattern_arrow`'s own `lambda_extend_ctx`). A missing/buggy `ctx_of_
/// parsed_params` (e.g. one that extended with `__struct_param`'s
/// own fixed name instead of the field pattern's binders) would still
/// parse successfully here but get this index wrong -- this is the
/// property that actually catches that class of bug, not just "parses
/// without error".
#[test]
def test_def_param_destructured_written_order_binds_correctly : Bool :=
    match def_parser (Text.of_string "def get_x ({y, x} : Point) : I64 := x") {
        success rem out =>
            String.beq (Text.rest rem) "" && def_param_destructured_body_var_is (Identifier.id "x") 0 out,
        fail _ => false
    }

/// Sibling to the above with the reverse spelling (`{x, y}`, `x` written
/// FIRST) -- `x` must now be at index 1 (`y`, written last, is
/// innermost/index 0), proving the ctx-building genuinely tracks
/// written order rather than happening to match by coincidence on one
/// fixed spelling.
#[test]
def test_def_param_destructured_written_order_binds_correctly_reversed : Bool :=
    match def_parser (Text.of_string "def get_x ({x, y} : Point) : I64 := x") {
        success rem out =>
            String.beq (Text.rest rem) "" && def_param_destructured_body_var_is (Identifier.id "x") 1 out,
        fail _ => false
    }

/// Digs through a single-destructured-param `def`'s desugared shape
/// (`Term.lam __struct_param T (Term.match (Term.var 0 ..) [case])`,
/// exactly `lam_parsed_params_loop`'s `destructured` branch) down to the
/// case body's own `Term.var`, and confirms both its de Bruijn index and
/// that the case really does carry a `field_pattern` (proving this went
/// through the destructured path, not the plain one).
#[partial]
def def_param_destructured_body_var_is (_expected_name : Identifier) (expected_idx : I64) (d : ParseDecl) : Bool :=
    // Asserts a de Bruijn index, so it lowers first and walks the
    // canonical tree -- the parse AST has no indices to check.
    List.any (fn (ld : Decl) => lowered_param_body_var_is expected_idx ld) (lower_parse_decl lower_ctx_bare d)

#[partial]
def lowered_param_body_var_is (expected_idx : I64) (ld : Decl) : Bool :=
    match ld {
        Decl.def_d def_ =>
            match def_ {
                Def.mk {name := _name, typ := _typ, term, constraints := _constraints, attrs := _attrs, vis := _vis, ..} =>
                    match term {
                        Term.lam _outer_dbg _outer_typ inner =>
                            match inner {
                                Term.lit lit_val =>
                                    match lit_val {
                                        Literal.match_ _scrutinee cases =>
                                            match cases {
                                                List.cons case_ rest =>
                                                    (match rest { List.empty => true, _ => false }) &&
                                                    match case_ {
                                                        MatchCase.mk _n _args body fp _typ_name =>
                                                            (match fp { Option.some _ => true, Option.none => false }) &&
                                                            (match body { Term.var idx _ => I64.beq idx expected_idx, _ => false })
                                                    },
                                                List.empty => false,
                                            },
                                        _ => false,
                                    },
                                _ => false,
                            },
                        _ => false,
                    },
            },
        _ => false,
    }

#[test]
def test_if_simple : Bool :=
    match if_parser (Text.of_string "if true then 1 else 2") {
        success rem out =>
            match out.kind {
                lit val =>
                    match val {
                        if_ cond then_b else_b => String.beq (Text.rest rem) "",
                        _ => false
                    },
                _ => false
            },
        fail _ => false
    }

#[test]
def test_if_nested : Bool :=
    match if_parser (Text.of_string "if a then if b then 1 else 2 else 3") {
        success rem out =>
            match out.kind {
                lit val =>
                    match val {
                        if_ cond then_b else_b => String.beq (Text.rest rem) "",
                        _ => false
                    },
                _ => false
            },
        fail _ => false
    }

#[test]
def test_if_bound_var : Bool :=
    let x : Identifier := Identifier.id "x" in
    let ctx : ParseLowerCtx := { binders := List.cons x List.empty, opened := List.empty, locs := Option.none } in
    match if_parser (Text.of_string "if x then 1 else x") {
        success rem out =>
            match out.kind {
                lit val =>
                    match val {
                        if_ cond then_b else_b =>
                            String.beq (Text.rest rem) "",
                        _ => false
                    },
                _ => false
            },
        fail _ => false
    }

/// Regression test for `let_term_parser`: a general `let name : Type :=
/// value in body` expression, usable anywhere a term is expected — not
/// just inside `do { }` blocks. Verifies it desugars to an
/// immediately-applied lambda (`(fn name : Type => body) value`, no new
/// `Term` variant), mirroring the Rust reference's `lets()`
/// (rust/core/src/term.rs).
#[test]
def test_let_term_desugars_to_applied_lambda : Bool :=
    match expression (Text.of_string "let x : I64 := 1 in x") {
        success rem out => String.beq (Text.rest rem) "" && term_is_app_of_lam out,
        fail _ => false
    }

#[partial]
def term_is_app_of_lam (t : ParseTerm) : Bool :=
    match t.kind {
        ParseTermKind.app fn_ _arg =>
            match fn_.kind {
                ParseTermKind.lam _dbg _typ _body => true,
                _ => false
            },
        _ => false
    }

/// `let` with no type annotation, and usable as a def's entire body
/// (not wrapped in a `do` block) — both previously unparseable.
#[test]
def test_let_term_no_annotation_as_def_body : Bool :=
    match def_parser (Text.of_string "def f (x : I64) : I64 :=\n  let y := x in\n  y") {
        success rem out => String.beq (Text.rest rem) "" && (match out.kind {
            def_d _ => true,
            _ => false
        }),
        fail _ => false
    }

/// Chained lets (`let a := ... in let b := ... in body`) fall out from
/// ordinary recursion — `let_term_body` parses a general `expression`,
/// which can itself be another `let`.
#[test]
def test_let_term_chained : Bool :=
    match expression (Text.of_string "let a := 1 in let b := 2 in a") {
        success rem out => String.beq (Text.rest rem) "" && term_is_app_of_lam out,
        fail _ => false
    }

/// `let` inside an `if`/`then`/`else` branch — the exact shape that
/// blocked `lang/json.mo`'s own `Json.parse_string_char` from parsing.
#[test]
def test_let_term_inside_if_branch : Bool :=
    match def_parser (Text.of_string "def f (x : I64) : I64 :=\n  if true\n  then x\n  else\n    let y := x in\n    y")
        {
        success rem out => String.beq (Text.rest rem) "",
        fail _ => false
    }

/// Multi-binding `let x := a; y := b in body` — desugars to nested
/// `App(Lam(x, App(Lam(y, body), b)), a)`, matching the Rust host's `lets()`.
#[test]
def test_multi_binding_let : Bool :=
    match expression (Text.of_string "let x := 10; y := 20 in x + y") {
        success rem out => String.beq (Text.rest rem) "",
        fail _ => false
    }

/// Multi-binding `let` with a type annotation on the second binding.
#[test]
def test_multi_binding_let_typed : Bool :=
    match expression (Text.of_string "let x : I64 := 10; y : I64 := 20 in x + y") {
        success rem out => String.beq (Text.rest rem) "",
        fail _ => false
    }

/// Regression test for `list_literal_parser`: `[e1, e2, e3]` as a
/// general term — previously `[` was only ever recognized for class/
/// instance `[Constraint]` clauses, so list literals (used constantly
/// throughout the corpus, including this parser's own source) failed
/// to parse as an expression outright.
#[test]
def test_list_literal_desugars_to_cons_chain : Bool :=
    match expression (Text.of_string "[1, 2, 3]") {
        success rem out => String.beq (Text.rest rem) "" && term_is_app_of_lam_or_var out,
        fail _ => false
    }

#[partial]
def term_is_app_of_lam_or_var (t : ParseTerm) : Bool :=
    match t.kind {
        ParseTermKind.app _fn_ _arg => true,
        _ => false
    }

#[test]
def test_list_literal_empty : Bool :=
    match expression (Text.of_string "[]") {
        success rem out => String.beq (Text.rest rem) "",
        fail _ => false
    }

#[test]
def test_list_literal_trailing_comma : Bool :=
    match expression (Text.of_string "[1, 2, 3,]") {
        success rem out => String.beq (Text.rest rem) "",
        fail _ => false
    }

/// The exact shape that blocked `lang/json.mo`'s own `op_table`-style
/// declarations from parsing: a function applied to a list-literal
/// argument (`h [1, 2, 3]`) — juxtaposed application must recognize `[`
/// as a valid atom start, not just a standalone expression.
#[test]
def test_list_literal_as_application_argument : Bool :=
    match def_parser (Text.of_string "def f (input : String) : I64 :=\n  h [1, 2, 3]") {
        success rem out => String.beq (Text.rest rem) "",
        fail _ => false
    }

/// Regression test for `struct_lit_parser`: `{ field := value, ... }`
/// as a general term — previously any bare `{` (outside `struct`'s own
/// DECLARATION syntax) was entirely unparseable as a value expression.
#[test]
def test_struct_lit_empty : Bool :=
    match expression (Text.of_string "{}") {
        success rem out => String.beq (Text.rest rem) "" && term_is_struct_lit out,
        fail _ => false
    }

#[partial]
def term_is_struct_lit (t : ParseTerm) : Bool :=
    match t.kind {
        ParseTermKind.lit l => match l { ParseLiteral.struct_lit _ _ => true, _ => false },
        _ => false
    }

#[test]
def test_struct_lit_fields_no_annotation : Bool :=
    match expression (Text.of_string "{ x := 1, y := 2 }") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind {
                ParseTermKind.lit l => match l {
                    ParseLiteral.struct_lit fields type_name =>
                        I64.beq (List.length fields) 2 &&
                        match type_name { Option.none => true, Option.some _ => false },
                    _ => false
                },
                _ => false
            },
        fail _ => false
    }

#[test]
def test_struct_lit_trailing_comma_and_annotation : Bool :=
    match expression (Text.of_string "{ x := 1, y := 2, : Point }") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind {
                ParseTermKind.lit l => match l {
                    ParseLiteral.struct_lit fields type_name =>
                        I64.beq (List.length fields) 2 &&
                        match type_name { Option.some _ => true, Option.none => false },
                    _ => false
                },
                _ => false
            },
        fail _ => false
    }

/// A struct literal used as a function argument (juxtaposed
/// application) -- same shape check `list_literal_parser` needed
/// (`test_list_literal_as_application_argument`).
#[test]
def test_struct_lit_as_application_argument : Bool :=
    match def_parser (Text.of_string "def f (input : String) : I64 :=\n  h { x := 1 }") {
        success rem out => String.beq (Text.rest rem) "",
        fail _ => false
    }

/// Regression test for the struct-update alternative (`{ base with
/// field := value, ... }`, `struct_update_try`/`struct_update_with`):
/// previously only ordinary struct literals were parseable, so any
/// real `{ x with ... }` usage (e.g. examples/structs.mo's own
/// `test_struct_update`) failed to parse under this self-hosted
/// parser's own STRICT mode.
#[test]
def test_struct_update_basic : Bool :=
    let x : Identifier := Identifier.id "p1" in
    let ctx : ParseLowerCtx := { binders := List.cons x List.empty, opened := List.empty, locs := Option.none } in
    match expression (Text.of_string "{ p1 with x := 10 }") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind {
                ParseTermKind.lit l => match l {
                    ParseLiteral.struct_update _base fields => I64.beq (List.length fields) 1,
                    _ => false
                },
                _ => false
            },
        fail _ => false
    }

/// A bare struct literal whose first field's NAME happens to also be a
/// valid variable reference (`x`) must NOT be misparsed as a
/// struct-update with no `with` -- confirms the backtrack-to-`orig`
/// fallback in `struct_update_try`/`struct_update_with` actually fires.
#[test]
def test_struct_update_backtrack_to_plain_literal : Bool :=
    match expression (Text.of_string "{ x := 1, y := 2 }") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind {
                ParseTermKind.lit l => match l {
                    ParseLiteral.struct_lit fields _ => I64.beq (List.length fields) 2,
                    _ => false
                },
                _ => false
            },
        fail _ => false
    }

/// The base spellings the grammar has to accept, and the reason they are
/// not obvious: `variable` alone WAS the whole rule, so the base could only
/// ever be a name. Parens are the only way a call result can be one --
/// an unparenthesized application would swallow the `with` -- which makes
/// `{ (Response.ok_text msg) with status := 400u16 }` the shape the fix
/// exists for. Mirrors `rust/core/src/parser.rs`'s `parse_struct_update_base`;
/// the two must not drift on which spellings exist.
#[test]
def test_struct_update_paren_base : Bool :=
    let ctx : ParseLowerCtx := { binders := List.empty, opened := List.empty, locs := Option.none } in
    match expression (Text.of_string "{ (p1) with x := 10 }") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind {
                ParseTermKind.lit l => match l {
                    ParseLiteral.struct_update _base fields => I64.beq (List.length fields) 1,
                    _ => false
                },
                _ => false
            },
        fail _ => false
    }

/// A field-access base (`{ st.selection with ... }`) parses: `variable`
/// accepts a `.`-separated path, which is what `lang/src/features.mo` uses
/// to update one field of a struct held in a field of another. The Rust
/// host's `parse_struct_update_base` accepts the same spelling.
#[test]
def test_struct_update_path_base : Bool :=
    let st : Identifier := Identifier.id "st" in
    let ctx : ParseLowerCtx := { binders := List.cons st List.empty, opened := List.empty, locs := Option.none } in
    match expression (Text.of_string "{ st.selection with x := 10 }") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind {
                ParseTermKind.lit l => match l {
                    ParseLiteral.struct_update _base fields => I64.beq (List.length fields) 1,
                    _ => false
                },
                _ => false
            },
        fail _ => false
    }

/// The shape the whole widening is for -- and the one that also has to reach
/// lowering with the call intact, not as the call's head.
#[test]
def test_struct_update_call_base : Bool :=
    let msg : Identifier := Identifier.id "msg" in
    let ctx : ParseLowerCtx := { binders := List.cons msg List.empty, opened := List.empty, locs := Option.none } in
    match expression (Text.of_string "{ (Response.ok_text msg) with status := 2 }") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind {
                ParseTermKind.lit l => match l {
                    ParseLiteral.struct_update base fields =>
                        I64.beq (List.length fields) 1 &&
                        match base.kind {
                            ParseTermKind.app _ _ => true,
                            _ => false
                        },
                    _ => false
                },
                _ => false
            },
        fail _ => false
    }

// --- Tests for attribute_parser/attr_arg_parser/opt_attributes ---
// (IS wired into def_parser/type_parser -- see this file's own doc
// comment above `attribute_parser` -- these tests exercise the parser
// functions directly for finer-grained coverage than going through a
// full `def_parser`/`type_parser` call each time would give.)

#[test]
def test_attribute_parser_bare_name : Bool :=
    match attribute_parser (Text.of_string "#[test]") {
        success rem attr =>
            String.beq (Text.rest rem) "" &&
            match attr { Attribute.mk name args => id_eq name (Identifier.id "test") && I64.beq (List.length args) 0 },
        fail _ => false
    }

/// The real corpus shape (`#[derive BEq BOrd Debug Lens]`) is ONE
/// attribute with four bare-ident args, not four stacked attributes —
/// confirmed against the reference grammar this round.
#[test]
def test_attribute_parser_multi_ident_args : Bool :=
    match attribute_parser (Text.of_string "#[derive BEq BOrd Debug Lens]") {
        success rem attr =>
            String.beq (Text.rest rem) "" &&
            match attr {
                Attribute.mk name args =>
                    id_eq name (Identifier.id "derive") && I64.beq (List.length args) 4,
            },
        fail _ => false
    }

def attr_arg_is_named (a : AttrArg) (key : String) : Bool :=
    match a { AttrArg.named n _ => id_eq n (Identifier.id key), _ => false }

def attr_arg_named_payload (a : AttrArg) : Option AttrArg :=
    match a { AttrArg.named _ v => Option.some v, _ => Option.none }

def attr_arg_is_num (a : AttrArg) (n : I64) : Bool :=
    match a { AttrArg.num x => I64.beq x n, _ => false }

def attr_arg_is_ident (a : AttrArg) (s : String) : Bool :=
    match a { AttrArg.ident i => id_eq i (Identifier.id s), _ => false }

/// A named block mixes into the enclosing attribute's args, as the Rust
/// reference's `attr_arg_parser` does: `custom("a", key:=42, b)`.
#[test]
def test_attribute_parser_mixed_named_block : Bool :=
    match attribute_parser (Text.of_string "#[custom \"a\" {key := 42} b]") {
        success rem attr =>
            String.beq (Text.rest rem) "" &&
            match attr {
                Attribute.mk _ args =>
                    match args {
                        List.cons a1 rest1 =>
                            (match a1 { AttrArg.str s => String.beq s "a", _ => false }) &&
                            match rest1 {
                                List.cons a2 rest2 =>
                                    attr_arg_is_named a2 "key" &&
                                    (match attr_arg_named_payload a2 {
                                        Option.some v => attr_arg_is_num v 42,
                                        Option.none => false,
                                    }) &&
                                    match rest2 {
                                        List.cons a3 rest3 => attr_arg_is_ident a3 "b" && List.is_empty rest3,
                                        List.empty => false,
                                    },
                                List.empty => false,
                            },
                        List.empty => false,
                    },
            },
        fail _ => false
    }

/// A lone named block still flattens onto the attribute's args: it is not
/// wrapped in an `AttrArg.group` (the shape `attribute_string` used to
/// compensate for).
#[test]
def test_attribute_parser_lone_named_block_flattens : Bool :=
    match attribute_parser (Text.of_string "#[arg {short := \"v\"}]") {
        success rem attr =>
            String.beq (Text.rest rem) "" &&
            match attr {
                Attribute.mk _ args =>
                    match args {
                        List.cons a rest =>
                            attr_arg_is_named a "short" &&
                            (match attr_arg_named_payload a {
                                Option.some v => match v { AttrArg.str s => String.beq s "v", _ => false },
                                Option.none => false,
                            }) &&
                            List.is_empty rest,
                        List.empty => false,
                    },
            },
        fail _ => false
    }

/// A nested named block collapses like Rust's `wrap_args`: `outer:=inner:=value`.
#[test]
def test_attribute_parser_nested_named_block : Bool :=
    match attribute_parser (Text.of_string "#[custom {outer := {inner := value}}]") {
        success rem attr =>
            String.beq (Text.rest rem) "" &&
            match attr {
                Attribute.mk _ args =>
                    match args {
                        List.cons a rest =>
                            attr_arg_is_named a "outer" &&
                            (match attr_arg_named_payload a {
                                Option.some v =>
                                    attr_arg_is_named v "inner" &&
                                    (match attr_arg_named_payload v {
                                        Option.some inner => attr_arg_is_ident inner "value",
                                        Option.none => false,
                                    }),
                                Option.none => false,
                            }) &&
                            List.is_empty rest,
                        List.empty => false,
                    },
            },
        fail _ => false
    }

#[test]
def test_attribute_parser_string_and_num_args : Bool :=
    match attribute_parser (Text.of_string "#[native \"foo\" 42]") {
        success rem attr =>
            String.beq (Text.rest rem) "" &&
            match attr {
                Attribute.mk _ args => match args {
                    List.cons a1 rest =>
                        match a1 { AttrArg.str s => String.beq s "foo", _ => false } &&
                        match rest {
                            List.cons a2 _ => match a2 { AttrArg.num n => I64.beq n 42, _ => false },
                            List.empty => false,
                        },
                    List.empty => false,
                },
            },
        fail _ => false
    }

#[test]
def test_attribute_parser_unknown_input_fails : Bool :=
    match attribute_parser (Text.of_string "not an attribute") {
        success _ _ => false,
        fail _ => true
    }

#[test]
def test_opt_attributes_stacked : Bool :=
    match opt_attributes (Text.of_string "#[test]\n#[partial]\ndef foo") {
        success rem attrs =>
            String.beq (Text.rest rem) "def foo" && I64.beq (List.length attrs) 2,
        fail _ => false
    }

#[test]
def test_opt_attributes_none_present : Bool :=
    match opt_attributes (Text.of_string "def foo") {
        success rem attrs => String.beq (Text.rest rem) "def foo" && I64.beq (List.length attrs) 0,
        fail _ => false
    }

// --- Tests for real attribute capture wired into def_parser/type_parser ---

#[test]
def test_def_parser_captures_test_attribute : Bool :=
    match def_parser (Text.of_string "#[test]\ndef foo (x : I64) : I64 := x") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind {
                ParseDeclKind.def_d d => match d {
                    ParseDef.mk {attrs, ..} =>
                        I64.beq (List.length attrs) 1 && has_attr (Identifier.id "test") attrs,
                },
                _ => false
            },
        fail _ => false
    }

/// A plain (unattributed) def must still parse with an empty attrs
/// list, exactly as before this round's change.
#[test]
def test_def_parser_no_attribute_present : Bool :=
    match def_parser (Text.of_string "def foo (x : I64) : I64 := x") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind {
                ParseDeclKind.def_d d => match d {
                    ParseDef.mk {attrs, ..} => I64.beq (List.length attrs) 0,
                },
                _ => false
            },
        fail _ => false
    }

/// A `#[terminating]`-attributed def -- the same real corpus shape as
/// `std/map.mo`'s own `#[terminating] def insert ...` -- must still
/// parse correctly and carry the real attribute now, not just tolerate
/// and discard it.
#[test]
def test_def_parser_captures_terminating_attribute : Bool :=
    match def_parser (Text.of_string "#[terminating]\ndef loop (x : I64) : I64 := loop x") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind {
                ParseDeclKind.def_d d => match d {
                    ParseDef.mk {attrs, ..} => has_attr (Identifier.id "terminating") attrs,
                },
                _ => false
            },
        fail _ => false
    }

/// Regression test for the `#[attr] // trailing comment` parse-
/// truncation bug (fixed 2026-08-25): `def_try_attrs` used to only
/// `skip_spaces` (not `skip_docstrings`) between an attribute's closing
/// `]` and the following declaration, so a `//`-comment on the SAME
/// line as `#[terminating]` (the real corpus shape, `std/sha256.mo`'s
/// `Sha256.zero_bytes`) left the comment text in front of `vis_parser`,
/// which doesn't recognize it and fails the whole `def`. Silent AND
/// far-reaching in the real pipeline: `lang.module`'s LENIENT
/// dependency-walk parse (`decls_try`) treats any mid-file parse
/// failure as "done, return what's been accumulated so far" with no
/// diagnostic at all -- every declaration from `zero_bytes` onward
/// (19 of `Sha256`'s 26 defs) silently vanished from scope whenever
/// `std/sha256.mo` was loaded as a DEPENDENCY (not the target file, and
/// not visible via `bootstrap check std/sha256.mo` directly, since that
/// goes through the STRICT parser instead) -- confirmed as the root
/// cause of `slow_tests/typecheck_std_tests.mo`'s
/// `test_typecheck_std_sha256_tests` failure.
#[test]
def test_def_parser_terminating_attribute_with_trailing_comment : Bool :=
    match def_parser (Text.of_string "#[terminating] // decreasing counter\ndef loop (x : I64) : I64 := loop x") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind {
                ParseDeclKind.def_d d => match d {
                    ParseDef.mk {attrs, ..} => has_attr (Identifier.id "terminating") attrs,
                },
                _ => false
            },
        fail _ => false
    }

/// Same fix, `decls_parser` (not just the single-decl `def_parser`) --
/// proves a SECOND declaration after the attributed one is no longer
/// silently dropped (the actual shape that broke `lang.module`'s
/// dependency-walk parse: not just "this one decl fails to parse" but
/// "everything after it vanishes too").
#[test]
def test_decls_parser_does_not_truncate_after_attribute_with_trailing_comment : Bool :=
    match decls_parser (Text.of_string "def bar : I64 := 1\n\n#[terminating] // decreasing counter\ndef loop (x : I64) : I64 := loop x\n") {
        success rem decls => String.beq (Text.rest rem) "" && I64.beq (List.length decls) 2,
        fail _ => false
    }

#[test]
def test_type_parser_captures_derive_attribute : Bool :=
    match type_parser (Text.of_string "#[derive Cli]\ntype Command { help, }") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind {
                ParseDeclKind.inductive_d ind => match ind {
                    ParseInductive.mk _ _ _ _ attrs _ =>
                        I64.beq (List.length attrs) 1 && has_attr (Identifier.id "derive") attrs,
                },
                _ => false
            },
        fail _ => false
    }

/// `#[derive BEq BOrd Debug Lens]` -- confirmed against the reference
/// grammar to be ONE attribute with four bare-ident args, not four
/// stacked attributes (see the Step 1 tests for `attribute_parser`
/// directly) -- must come through the same way once wired into
/// `type_parser`.
#[test]
def test_type_parser_captures_multi_arg_derive_attribute : Bool :=
    match type_parser (Text.of_string "#[derive BEq BOrd]\ntype Point { mk (x : I64) (y : I64), }") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind {
                ParseDeclKind.inductive_d ind => match ind {
                    ParseInductive.mk _ _ _ _ attrs _ =>
                        I64.beq (List.length attrs) 1 &&
                        match attrs {
                            List.cons attr _ =>
                                match attr { Attribute.mk name args => id_eq name (Identifier.id "derive") && I64.beq (List.length args) 2 },
                            List.empty => false,
                        },
                },
                _ => false
            },
        fail _ => false
    }

/// `#[derive BEq BOrd Debug Lens]` above a `struct` -- the exact line
/// `examples/derive.mo` writes, and the case that used to fail outright:
/// a bare `struct_parser` never looked at a leading `#` at all, so the
/// whole file died at parse with `#[derive] is not supported by the
/// self-hosted parser`. Mirrors `type_parser`'s
/// `type_try_attrs`/`type_apply_attrs` pair exactly.
#[test]
def test_struct_parser_captures_multi_arg_derive_attribute : Bool :=
    match struct_parser (Text.of_string "#[derive BEq BOrd Debug Lens]\nstruct Point { x : I64, y : I64 }") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind {
                ParseDeclKind.struct_d s => match s {
                    ParseStruct.mk _ _ attrs _ =>
                        I64.beq (List.length attrs) 1 &&
                        match attrs {
                            List.cons attr _ =>
                                match attr { Attribute.mk name args => id_eq name (Identifier.id "derive") && I64.beq (List.length args) 4 },
                            List.empty => false,
                        },
                },
                _ => false
            },
        fail _ => false
    }

/// `#[derive Cli]` above a `type` and above a `struct` both reach their
/// own decl shape's `attrs` slot -- the two halves the bridge in
/// `lang/typecheck/macro_queue.mo` reads back out, and the reason
/// `Struct` needed a slot of its own where the Rust reference
/// represents both as one `Inductive`.
#[test]
def test_attribute_reaches_both_decl_shapes : Bool :=
    match type_parser (Text.of_string "#[derive Cli]\ntype Cmd { help, }") {
        success _ out =>
            match out.kind {
                ParseDeclKind.inductive_d ind => match ind {
                    ParseInductive.mk _ _ _ _ attrs _ => I64.beq (List.length attrs) 1,
                },
                _ => false
            },
        fail _ => false
    } && (match struct_parser (Text.of_string "#[derive Cli]\nstruct Cmd { help : Bool }") {
        success _ out =>
            match out.kind {
                ParseDeclKind.struct_d s => match s {
                    ParseStruct.mk _ _ attrs _ => I64.beq (List.length attrs) 1,
                },
                _ => false
            },
        fail _ => false
    })

/// An `#[attr] // comment` line immediately above `struct` -- the same
/// `skip_docstrings (skip_spaces rem)` gap `type_try_attrs` documents on
/// itself, now that `struct_try_attrs` shares the shape.
#[test]
def test_struct_parser_attribute_with_trailing_comment : Bool :=
    match struct_parser (Text.of_string "#[derive BEq] // derived equality\nstruct P { x : I64 }") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind {
                ParseDeclKind.struct_d s => match s {
                    ParseStruct.mk _ _ attrs _ => I64.beq (List.length attrs) 1,
                },
                _ => false
            },
        fail _ => false
    }

/// A plain (unattributed) struct must still parse with an empty attrs
/// list -- the same "ordinary declarations unaffected" confirmation
/// `test_type_parser_no_attribute_present` gives for `type`.
#[test]
def test_struct_parser_no_attribute_present : Bool :=
    match struct_parser (Text.of_string "struct Point { x : I64 }") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind {
                ParseDeclKind.struct_d s => match s {
                    ParseStruct.mk _ _ attrs _ => I64.beq (List.length attrs) 0,
                },
                _ => false
            },
        fail _ => false
    }

/// A plain (unattributed) type must still parse with an empty attrs
/// list -- previously `type_parser` had no attribute tolerance AT ALL
/// (unlike `def_parser`, which at least skipped `#[...]`), so this
/// also confirms ordinary types are unaffected by adding it.
#[test]
def test_type_parser_no_attribute_present : Bool :=
    match type_parser (Text.of_string "type Command { help, }") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind {
                ParseDeclKind.inductive_d ind => match ind {
                    ParseInductive.mk _ _ _ _ attrs _ => I64.beq (List.length attrs) 0,
                },
                _ => false
            },
        fail _ => false
    }

// --- Tests for quote_term_parser (Term.quote_) ---

#[test]
def test_quote_term_basic : Bool :=
    match expression (Text.of_string "quote { 1 }") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind { ParseTermKind.quote_ _inner => true, _ => false },
        fail _ => false
    }

/// The quoted body is a FULL, unrestricted term -- not a restricted
/// atom subset -- confirmed here with an application inside.
#[test]
def test_quote_term_application_body : Bool :=
    let f_id : Identifier := Identifier.id "f" in
    let ctx : ParseLowerCtx := { binders := List.cons f_id List.empty, opened := List.empty, locs := Option.none } in
    match expression (Text.of_string "quote { f 1 }") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind { ParseTermKind.quote_ inner => match inner.kind { ParseTermKind.app _ _ => true, _ => false }, _ => false },
        fail _ => false
    }

/// Missing closing `}` must fail cleanly, not silently truncate.
#[test]
def test_quote_term_missing_close_fails : Bool :=
    match expression (Text.of_string "quote { 1") {
        success _ _ => false,
        fail _ => true
    }

/// `quote` used with no following `{` at all (e.g. mistyped/incomplete)
/// must fail cleanly rather than partially matching.
#[test]
def test_quote_term_no_brace_fails : Bool :=
    match expression (Text.of_string "quote 1") {
        success _ _ => false,
        fail _ => true
    }

// --- Tests for macro_call_term (Term.var_macro) ---

/// Demonstrates the raw ordering hazard `macro_call_term` being tried
/// BEFORE `variable` in `atom_parsers` fixes: `variable` on its own
/// happily matches just the identifier prefix of `foo!`, leaving `!`
/// unconsumed -- not a hypothetical failure mode, just something
/// `atom_parsers`' ordering now prevents from ever being reached.
#[test]
def test_variable_alone_would_misparse_macro_call_prefix : Bool :=
    match variable (Text.of_string "foo! 1") {
        success rem _ => not (String.beq (Text.rest rem) ""),
        fail _ => false
    }

#[test]
def test_macro_call_term_basic : Bool :=
    match expression (Text.of_string "foo!") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind {
                ParseTermKind.var_macro _nref => parse_var_named out "foo",
                _ => false
            },
        fail _ => false
    }

/// `foo! 1 2` falls out of the ordinary atom-application machinery for
/// free once `foo!` parses as one atom -- no separate application-level
/// change was needed.
#[test]
def test_macro_call_term_with_args : Bool :=
    match expression (Text.of_string "foo! 1 2") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind { ParseTermKind.app _ _ => true, _ => false },
        fail _ => false
    }

/// A plain identifier with no `!` must still resolve to an ordinary
/// `Term.var`, not `Term.var_macro` -- confirms `macro_call_term`
/// being tried first doesn't change behavior for the common case.
#[test]
def test_macro_call_term_absent_falls_through_to_variable : Bool :=
    let x_id : Identifier := Identifier.id "x" in
    let ctx : ParseLowerCtx := { binders := List.cons x_id List.empty, opened := List.empty, locs := Option.none } in
    match expression (Text.of_string "x") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind { ParseTermKind.var _ => true, _ => false },
        fail _ => false
    }

// --- Tests for defmacro (both forms) ---

/// Form B: `defmacro name params := <term>` -> `Decl.def_macro_d`, a
/// reused `Def` with `typ = Term.hole` and `term` wrapped in one lambda
/// per param.
#[test]
def test_defmacro_term_body_basic : Bool :=
    match decl_parser (Text.of_string "defmacro double x := x") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind {
                ParseDeclKind.def_macro_d d => match d {
                    ParseDef.mk {typ, term, ..} =>
                        (match typ.kind { ParseTermKind.hole => true, _ => false }) &&
                        (match term.kind { ParseTermKind.lam _ _ _ => true, _ => false }),
                },
                _ => false
            },
        fail _ => false
    }

/// A macro with no params at all -- `lam_params []` is identity, so the
/// body term is stored bare, no lambda wrapping.
#[test]
def test_defmacro_term_body_no_params : Bool :=
    match decl_parser (Text.of_string "defmacro answer := 42") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind {
                ParseDeclKind.def_macro_d d => match d {
                    ParseDef.mk {term, ..} => match term.kind { ParseTermKind.lit _ => true, _ => false },
                },
                _ => false
            },
        fail _ => false
    }

/// Real bug found this round (macro-expansion phase, prerequisite fix
/// B): `defmacro`/`decl_list` were missing from `kw_list`
/// (lang/parser/core.mo), so `identifier` happily accepted either as
/// an ordinary variable name -- meaning a PRECEDING decl's own
/// expression parsing could silently swallow a following `defmacro`
/// declaration's whole keyword+name+params as juxtaposed-application
/// arguments (`def foo : I64 := 1` followed by `defmacro derive_lens T
/// := decls {...}` parsed `1 defmacro derive_lens T` as one
/// application chain, leaving the parser stranded right at `:=` with
/// no valid decl to match — "unknown declaration"). This is exactly
/// the real corpus shape `std/derive.mo`'s own `defmacro derive_lens T
/// := decls { reflect_type_info! T derive_lens_meta }` hit (confirmed
/// via `decls_parser_strict` directly failing on this two-decl shape
/// before the fix, succeeding after). A single standalone `defmacro`
/// decl (this file's other defmacro tests, all of which parse it as
/// the FIRST/only decl) never exercised this, which is why it went
/// undetected until a real multi-decl file surfaced it.
#[test]
def test_defmacro_not_swallowed_by_preceding_decl : Bool :=
    match decls_parser_strict (Text.of_string "def foo : I64 := 1\n\ndefmacro derive_lens T := decls {\n    reflect_type_info! T derive_lens_meta\n}\n") {
        success rem decl_list =>
            String.beq (Text.rest rem) "" &&
            I64.beq (List.length decl_list) 2 &&
            match decl_list {
                List.cons _ rest =>
                    match rest {
                        List.cons d2 _ => match d2 { Decl.decl_gen_d _ _ _ _ => true, _ => false },
                        List.empty => false,
                    },
                List.empty => false,
            },
        fail _ => false
    }

/// Form A: `defmacro name params := decls { ... }` -> `Decl.decl_gen_d`,
/// storing the literal (unexpanded) list of decl_list parsed out of the
/// body -- the real corpus shape (`std/derive.mo`'s own `defmacro
/// derive_lens T := decls { ... }`).
#[test]
def test_defmacro_decls_block_basic : Bool :=
    match decl_parser (Text.of_string "defmacro make_getter T := decls { def get_it (x : T) : T := x }") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind {
                ParseDeclKind.decl_gen_d name params decl_list _attrs =>
                    id_eq (Identifier.id "make_getter") (name_path_last name) &&
                    I64.beq (List.length params) 1 &&
                    I64.beq (List.length decl_list) 1,
                _ => false
            },
        fail _ => false
    }

/// The real corpus shape one level deeper: a `decls { ... }` body that
/// itself contains a NESTED decl-position macro call (`std/derive.mo`'s
/// own `defmacro derive_lens T := decls { reflect_type_info! T
/// derive_lens_meta }`) -- confirms `decls_skip`'s reuse handles this
/// (needs the full `decl_parsers` alternation, including
/// `macro_call_decl_parser` itself, inside the nested block).
#[test]
def test_defmacro_decls_block_with_nested_macro_call : Bool :=
    match decl_parser (Text.of_string "defmacro derive_lens T := decls { reflect_type_info! T derive_lens_meta }") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind {
                ParseDeclKind.decl_gen_d _ _ decl_list _attrs =>
                    match decl_list {
                        List.cons d _ => match d.kind { ParseDeclKind.macro_call_d name _ => id_eq name (Identifier.id "reflect_type_info"), _ => false },
                        List.empty => false,
                    },
                _ => false
            },
        fail _ => false
    }

/// `#[derive_handler ...]`-style registration rides Form A — the
/// attribute must survive into `decl_gen_d`'s attrs slot instead of
/// being dropped (the chain's old hardcoded `no_attrs`).
#[test]
def test_defmacro_attribute_on_decls_block : Bool :=
    match decl_parser (Text.of_string "#[derive_handler Lens]\ndefmacro derive_lens T := decls { reflect_type_info! T derive_lens_meta }") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind {
                ParseDeclKind.decl_gen_d name _ _ attrs =>
                    id_eq (Identifier.id "derive_lens") (name_path_last name) &&
                    I64.beq (List.length attrs) 1 &&
                    has_attr (Identifier.id "derive_handler") attrs,
                _ => false
            },
        fail _ => false
    }

/// Form B (`defmacro name params := <term>`) carries the attribute on
/// the reused `Def` payload's own attrs slot.
#[test]
def test_defmacro_attribute_on_term_body : Bool :=
    match decl_parser (Text.of_string "#[test]\ndefmacro id x := quote { x }") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind {
                ParseDeclKind.def_macro_d d => match d {
                    ParseDef.mk {attrs, ..} =>
                        I64.beq (List.length attrs) 1 && has_attr (Identifier.id "test") attrs,
                },
                _ => false
            },
        fail _ => false
    }

/// Both forms without an attribute keep an empty attrs list, exactly
/// as before the chain learned to parse attributes.
#[test]
def test_defmacro_no_attribute_attrs_empty : Bool :=
    match decl_parser (Text.of_string "defmacro derive_lens T := decls { reflect_type_info! T derive_lens_meta }") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind {
                ParseDeclKind.decl_gen_d _ _ _ attrs => I64.beq (List.length attrs) 0,
                _ => false
            },
        fail _ => false
    } && match decl_parser (Text.of_string "defmacro id x := quote { x }") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind {
                ParseDeclKind.def_macro_d d => match d { ParseDef.mk {attrs, ..} => I64.beq (List.length attrs) 0 },
                _ => false
            },
        fail _ => false
    }

#[partial]
def module_path_last (mp : ModulePath) : Identifier :=
    match mp { ModulePath.mk ids => list_last_or_default ids (Identifier.id "") }

def name_path_last (np : NamePath) : Identifier :=
    match np { NamePath.mk ids => list_last_or_default ids (Identifier.id "") }

#[partial]
def list_last_or_default (ids : List Identifier) (default_ : Identifier) : Identifier :=
    match ids {
        List.empty => default_,
        List.cons hd rest => match rest { List.empty => hd, List.cons _ _ => list_last_or_default rest default_ },
    }

// --- Tests for decl-position `name! args...` (Decl.macro_call_d), standalone ---

#[test]
def test_macro_call_decl_standalone_no_args : Bool :=
    match decl_parser (Text.of_string "foo!") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind { ParseDeclKind.macro_call_d name args => id_eq name (Identifier.id "foo") && I64.beq (List.length args) 0, _ => false },
        fail _ => false
    }

#[test]
def test_macro_call_decl_standalone_with_args : Bool :=
    match decl_parser (Text.of_string "reflect_type_info! T derive_lens_meta") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind { ParseDeclKind.macro_call_d name args => id_eq name (Identifier.id "reflect_type_info") && I64.beq (List.length args) 2, _ => false },
        fail _ => false
    }

/// Two consecutive top-level macro calls: the SECOND call's own name
/// must not be swallowed as an extra whitespace-separated argument of
/// the first -- confirms `peek_not_macro_call`'s lookahead guard
/// actually works, not just that a single call parses. Uses
/// `decls_parser` (the module-level multi-decl loop) since a single
/// `decl_parser` call only ever returns one `Decl`.
#[test]
def test_macro_call_decl_two_consecutive_not_swallowed : Bool :=
    match decls_parser (Text.of_string "derive_beq! Point\nderive_bord! Point") {
        success rem decl_list =>
            String.beq (Text.rest rem) "" &&
            I64.beq (List.length decl_list) 2 &&
            match decl_list {
                List.cons d1 rest =>
                    (match d1 { Decl.macro_call_d n1 a1 => id_eq n1 (Identifier.id "derive_beq") && I64.beq (List.length a1) 1, _ => false }) &&
                    (match rest {
                        List.cons d2 _ => match d2 { Decl.macro_call_d n2 a2 => id_eq n2 (Identifier.id "derive_bord") && I64.beq (List.length a2) 1, _ => false },
                        List.empty => false,
                    }),
                List.empty => false,
            },
        fail _ => false
    }

// --- Tests for per-def-param #[arg] attribute capture ---
//
// Lower-confidence/lower-priority per the plan -- the real corpus
// #[arg] usage (motes/clap/src/tests/cli_derive_tests.mo) is on a constructor
// field, not a `def` param, and is deliberately Rust-host-only. These
// are hand-written repros only.

#[test]
def test_def_param_captures_arg_attribute : Bool :=
    let empty_params : List ParsedParam := List.empty in
    match def_params_loop (Text.of_string "(#[arg] verbose : Bool)") empty_params {
        success rem params =>
            String.beq (Text.rest rem) "" &&
            match params {
                List.cons pp _ => match parsed_param_as_param pp {
                    ParseParam.mk _ _ _ _ attrs => I64.beq (List.length attrs) 1 && has_attr (Identifier.id "arg") attrs,
                },
                List.empty => false,
            },
        fail _ => false
    }

/// A plain (unattributed) `def` param must still parse with an empty
/// attrs list -- confirms adding the capture doesn't change ordinary
/// def-param parsing.
#[test]
def test_def_param_no_attribute_present : Bool :=
    match def_parser (Text.of_string "def foo (x : I64) : I64 := x") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind { ParseDeclKind.def_d _ => true, _ => false },
        fail _ => false
    }

/// The CONSTRUCTOR-field half of the `#[arg]` capture -- the real corpus
/// shape (`motes/clap/src/tests/cli_derive_tests.mo`'s `compile (path : String)
/// (#[arg] verbose : Bool)`, whose field attribute is what
/// `motes/clap/src/args.mo`'s `derive_cli_meta` classifies a `--flag` by). Used
/// to be parsed and DISCARDED here; see `ctor_params_for_names_attrs`'s
/// doc comment for the silent wrong-code consequence.
#[test]
def test_type_ctor_field_captures_arg_attribute : Bool :=
    match type_parser (Text.of_string "type Cmd { compile (path : String) (#[arg] verbose : Bool), }") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind {
                ParseDeclKind.inductive_d ind => match ind {
                    ParseInductive.mk _ _ _ ctors _ _ =>
                        match ctors {
                            List.cons c _ =>
                                match c {
                                    ParseInductConstructor.mk _ params _ =>
                                        match params {
                                            List.cons first rest =>
                                                match rest {
                                                    List.cons second _ =>
                                                        (match first { ParseParam.mk _ _ _ _ a => I64.beq (List.length a) 0 }) &&
                                                        match second { ParseParam.mk _ _ _ _ a => I64.beq (List.length a) 1 && has_attr (Identifier.id "arg") a },
                                                    List.empty => false,
                                                },
                                            List.empty => false,
                                        },
                                },
                            List.empty => false,
                        },
                },
                _ => false
            },
        fail _ => false
    }

/// The same field without an attribute: an empty attrs list, and the
/// group's own multi-name sharing behavior is untouched -- confirms the
/// capture doesn't change ordinary constructor-field parsing (the
/// `params_for_names` path it replaced).
#[test]
def test_type_ctor_field_no_attribute_present : Bool :=
    match type_parser (Text.of_string "type Pair { mk (a b : I64), }") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind {
                ParseDeclKind.inductive_d ind => match ind {
                    ParseInductive.mk _ _ _ ctors _ _ =>
                        match ctors {
                            List.cons c _ =>
                                match c {
                                    ParseInductConstructor.mk _ params _ =>
                                        match params {
                                            List.cons first rest =>
                                                (match first { ParseParam.mk _ _ _ _ a => I64.beq (List.length a) 0 }) &&
                                                match rest {
                                                    List.cons second _ => match second { ParseParam.mk _ _ _ _ a => I64.beq (List.length a) 0 },
                                                    List.empty => false,
                                                },
                                            List.empty => false,
                                        },
                                },
                            List.empty => false,
                        },
                },
                _ => false
            },
        fail _ => false
    }

/// Multi-name group with `#[arg]` -- both names get the same captured
/// attrs (the documented, untested-by-real-corpus design choice).
#[test]
def test_def_param_multi_name_group_with_attribute : Bool :=
    match def_parser (Text.of_string "def foo (#[arg] a b : Bool) : I64 := 1") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind { ParseDeclKind.def_d _ => true, _ => false },
        fail _ => false
    }

#[test]
def test_match_bound_var : Bool :=
    let x : Identifier := Identifier.id "x" in
    let ctx : ParseLowerCtx := { binders := List.cons x List.empty, opened := List.empty, locs := Option.none } in
    match match_parser (Text.of_string "match x { none => 0 }") {
        success rem out =>
            match out.kind {
                lit val =>
                    match val {
                        match_ scrutinee cases =>
                            String.beq (Text.rest rem) "",
                        _ => false
                    },
                _ => false
            },
        fail _ => false
    }

// ─── Canonical decl parser smoke tests (Phase 8) ─────────────────────

#[partial]
def use_filter_is_bare (filter : UseFilter) : Bool :=
    match filter {
        UseFilter.use_bare => true,
        _ => false
    }

#[partial]
def open_filter_is_all (filter : OpenFilter) : Bool :=
    match filter {
        OpenFilter.open_all => true,
        _ => false
    }

#[test]
def test_use_parser : Bool :=
    match use_parser (Text.of_string "use init") {
        success rem out =>
            match out.kind {
                use_d path filter _pub => (String.beq (Text.rest rem) "") && use_filter_is_bare filter,
                _ => false
            },
        fail _ => false
    }

/// `use` takes `::` and only `::` -- the corpus is fully migrated, so a
/// dotted path is now a parse error rather than an accepted synonym
/// (`use_path_sep`, and `test_use_parser_rejects_dotted` below).
#[test]
def test_use_parser_accepts_colon_colon : Bool :=
    match use_parser (Text.of_string "use codegen::emit {compile_db_module}") {
        success rem out =>
            match out.kind {
                use_d path _filter _pub =>
                    (String.beq (Text.rest rem) "") &&
                    String.beq (module_path_to_string_colon path) "codegen::emit",
                _ => false
            },
        fail _ => false
    }

/// The dotted spelling is REJECTED, and the `::` spelling beside it is
/// not -- both halves matter: a regression that accepted dots silently
/// would otherwise be indistinguishable from one that rejected `::`.
///
/// Rejection is a TRUNCATED parse, not a hard failure: `use_path_sep` is
/// `::`, so `separated_by` stops after the first segment and the parser
/// returns the one-segment path `std` with `.list {intercalate}` left
/// unconsumed. That is what makes a dotted `use` a file-level error --
/// the loader requires a parse to consume its whole input -- and it is
/// the same shape the Rust host asserts (`test_use_rejects_dotted_path`,
/// `rust/core/src/parser/test/declarations.rs`). A hard failure would also
/// count as rejection, so both are accepted here.
#[test]
def test_use_parser_rejects_dotted : Bool :=
    match use_parser (Text.of_string "use std::list {intercalate}") {
        success _ colon_out =>
            match colon_out.kind {
                use_d colon_path _fc _pc =>
                    String.beq (module_path_to_string_colon colon_path) "std::list",
                _ => false
            }
            && (match use_parser (Text.of_string "use std.list {intercalate}") {
                success rem dot_out =>
                    match dot_out.kind {
                        use_d dot_path _fd _pd =>
                            // Never two segments, and the tail is
                            // left behind rather than swallowed.
                            String.beq (module_path_to_string_colon dot_path) "std"
                            && String.contains (Text.rest rem) "list",
                        _ => false
                    },
                fail _ => true
            }),
        fail _ => false
    }

/// `open` operates on NAMES, not files, so it keeps `.` -- `::` there is
/// not a path separator and must not parse as one.
#[test]
def test_open_parser_does_not_take_colon_colon : Bool :=
    match open_parser (Text.of_string "open Bool::and") {
        success rem out =>
            match out.kind {
                // The path stops at `Bool`; the `::and` is left unconsumed
                // rather than absorbed as another segment.
                open_d path _filter => not (String.beq (Text.rest rem) ""),
                _ => false
            },
        fail _ => true
    }

#[test]
def test_open_parser : Bool :=
    match open_parser (Text.of_string "open IO") {
        success rem out =>
            match out.kind {
                open_d path filter => (String.beq (Text.rest rem) "") && open_filter_is_all filter,
                _ => false
            },
        fail _ => false
    }

#[partial]
def use_item_is_glob (item : UseItem) : Bool :=
    match item {
        UseItem.use_glob => true,
        _ => false
    }

#[test]
def test_use_glob : Bool :=
    match use_parser (Text.of_string "use init::io {*}") {
        success rem out =>
            match out.kind {
                use_d path filter _pub =>
                    match filter {
                        UseFilter.use_items items =>
                            match items {
                                List.cons item rest => (List.is_empty rest) && (use_item_is_glob item),
                                _ => false
                            },
                        _ => false
                    },
                _ => false
            },
        fail _ => false
    }

#[test]
def test_use_empty_braces : Bool :=
    match use_parser (Text.of_string "use init::io {}") {
        success rem out =>
            match out.kind {
                use_d path filter _pub =>
                    match filter {
                        UseFilter.use_items items => List.is_empty items,
                        _ => false
                    },
                _ => false
            },
        fail _ => false
    }

#[test]
def test_use_nested_simple : Bool :=
    match use_parser (Text.of_string "use init::io {file {read}}") {
        success rem out =>
            match out.kind {
                use_d path filter _pub =>
                    match filter {
                        UseFilter.use_items items =>
                            match items {
                                List.cons item rest =>
                                    match item {
                                        UseItem.use_sub name sub_items =>
                                            match sub_items {
                                                List.cons inner sub_rest =>
                                                    match inner {
                                                        UseItem.use_name inner_name =>
                                                            (List.is_empty rest) && (List.is_empty sub_rest)
                                                                && (String.beq (show_identifier name) "file") && (String.beq (show_identifier inner_name) "read"),
                                                        _ => false
                                                    },
                                                _ => false
                                            },
                                        _ => false
                                    },
                                _ => false
                            },
                        _ => false
                    },
                _ => false
            },
        fail _ => false
    }

#[test]
def test_use_nested_rename : Bool :=
    match use_parser (Text.of_string "use init::io {file as f {read}}") {
        success rem out =>
            match out.kind {
                use_d path filter _pub =>
                    match filter {
                        UseFilter.use_items items =>
                            match items {
                                List.cons item rest =>
                                    match item {
                                        UseItem.use_sub_rename name alias sub_items =>
                                            (List.is_empty rest) && (String.beq (show_identifier name) "file") && (String.beq (show_identifier alias) "f"),
                                        _ => false
                                    },
                                _ => false
                            },
                        _ => false
                    },
                _ => false
            },
        fail _ => false
    }

#[test]
def test_use_nested_deep : Bool :=
    match use_parser (Text.of_string "use init::io {a {b {c}}}") {
        success rem out => String.beq (Text.rest rem) "",
        fail _ => false
    }

#[test]
def test_use_multiple_rename : Bool :=
    match use_parser (Text.of_string "use init::io {read as r, write as w}") {
        success rem out =>
            match out.kind {
                use_d path filter _pub =>
                    match filter {
                        UseFilter.use_items items =>
                            match items {
                                List.cons a rest =>
                                    match rest {
                                        List.cons b rest2 => List.is_empty rest2,
                                        _ => false
                                    },
                                _ => false
                            },
                        _ => false
                    },
                _ => false
            },
        fail _ => false
    }

#[test]
def test_open_brace_filter : Bool :=
    match open_parser (Text.of_string "open io {println}") {
        success rem out =>
            match out.kind {
                open_d path filter =>
                    match filter {
                        OpenFilter.open_only names =>
                            match names {
                                List.cons name rest => (List.is_empty rest) && (String.beq (show_identifier name) "println"),
                                _ => false
                            },
                        _ => false
                    },
                _ => false
            },
        fail _ => false
    }

#[test]
def test_scoped_open_def : Bool :=
    match open_parser (Text.of_string "open io in def main : IO Unit := println \"hi\"") {
        success rem out =>
            match out.kind {
                scoped_open_d path filter decl =>
                    match decl.kind {
                        def_d _ => open_filter_is_all filter,
                        _ => false
                    },
                _ => false
            },
        fail _ => false
    }

#[test]
def test_scoped_open_filtered : Bool :=
    match open_parser (Text.of_string "open io {println} in def main : IO Unit := println \"hi\"") {
        success rem out =>
            match out.kind {
                scoped_open_d path filter decl =>
                    match decl.kind {
                        def_d _ =>
                            match filter {
                                OpenFilter.open_only _ => true,
                                _ => false
                            },
                        _ => false
                    },
                _ => false
            },
        fail _ => false
    }

#[test]
def test_infix_parser : Bool :=
    match infix_parser (Text.of_string "infix (++) := List.append") {
        success rem out =>
            match out.kind {
                infix_d op path _vis => String.beq (Text.rest rem) "",
                _ => false
            },
        fail _ => false
    }

/// `=` is a real operator, at the Rust reference's own precedence and
/// associativity (`operator_precedence`, `rust/core/src/parser.rs`). The
/// two tables must agree: a mismatch is a source file that parses in one
/// compiler and not the other.
#[test]
def test_eq_operator : Bool :=
    I64.beq (op_precedence "=") 40 && Bool.not (op_lookup_rassoc "=" op_table)

/// `a = b` parses as an operator application, in a term and in a TYPE
/// annotation (`(a = a)`; the Rust host's type grammar takes no infix
/// operator at all, so this pin is the self-hosted surface).
#[test]
def test_eq_operator_parses : Bool :=
    match decl_parser (Text.of_string "def p (a : I64) (b : I64) : Prop := a = b") {
        success rem _ =>
            String.beq (Text.rest rem) "" && match decl_parser (Text.of_string "def q (a : I64) : (a = a) := Eq.refl a") {
                success rem2 _ => String.beq (Text.rest rem2) "",
                fail _ => false
            },
        fail _ => false
    }

/// The spelling the prelude will use once a nightly carries `=`.
#[test]
def test_infix_eq_parser : Bool :=
    match infix_parser (Text.of_string "infix (=) := Eq.eq") {
        success rem _ => String.beq (Text.rest rem) "",
        fail _ => false
    }

/// `infix:N (op) := path` is not part of the language: both compilers take
/// precedence from the hardcoded `op_table`, and the self-hosted grammar used
/// to accept and discard `N`. Rejection is what keeps the surfaces equal.
#[test]
def test_infix_parser_rejects_precedence : Bool :=
    match infix_parser (Text.of_string "infix:5 (++) := List.append") {
        success _ _ => false,
        fail _ => true
    }

#[test]
def test_struct_parser : Bool :=
    match struct_parser (Text.of_string "struct Point { x : I64, y : I64 }") {
        success rem out =>
            match out.kind {
                struct_d s => String.beq (Text.rest rem) "",
                _ => false
            },
        fail _ => false
    }

/// The `!`/`?`/`%` multiplicity prefixes were removed from the grammar:
/// a struct field carrying one is now a parse error. Mirrors the Rust
/// reference's own `test_constructor_brace_form_multiplicity_prefix`.
#[test]
def test_struct_linear_field : Bool :=
    match struct_parser (Text.of_string "struct Buffer { !data : String, size : I64 }") {
        success _ _ => false,
        fail _ => true,
    }

#[test]
def test_def_parser : Bool :=
    match def_parser (Text.of_string "#[test] def f (x : I64) : I64 := x") {
        success rem out =>
            match out.kind {
                def_d d => String.beq (Text.rest rem) "",
                _ => false
            },
        fail _ => false
    }

/// Regression test for `def_try_constraints`: a `[Constraint, ...]`
/// clause between a def's name and its params — real usage:
/// `std/map.mo`'s `def BTreeMap.beq [BEq K, BEq V] (a b : BTreeMap K V)
/// : Bool := ...`, previously unparseable (`class`/`instance`/`type`
/// all already supported their own `[...]` clause, `def` never did).
/// Checks the constraints actually reach the parsed `Def`, not just
/// that the clause parses without error (`class`'s own equivalent bug
/// — see `class_apply_constraints`'s doc comment — hid behind
/// success-only tests for a long time).
#[test]
def test_def_parser_with_constraints : Bool :=
    match def_parser (Text.of_string "def eq [BEq A] (a b : A) : Bool := true") {
        success rem out =>
            String.beq (Text.rest rem) "" && (match out.kind {
                def_d d => def_has_one_beq_a_constraint d,
                _ => false
            }),
        fail _ => false
    }

#[partial]
def def_has_one_beq_a_constraint (d : ParseDef) : Bool :=
    match d {
        ParseDef.mk {name := _name, typ := _typ, term := _term, constraints, attrs := _attrs, vis := _vis, ..} =>
            match constraints {
                List.cons tc rest => constraint_is_beq_a tc && list_is_empty_tc rest,
                List.empty => false
            }
    }

#[partial]
def constraint_is_beq_a (tc : TypeConstraint) : Bool :=
    match tc {
        TypeConstraint.mk cls vars =>
            Similar.similar cls (NamePath.mk (List.cons (Identifier.id "BEq") List.empty))
                && (match vars {
                    List.cons v _ => Similar.similar v (Identifier.id "A"),
                    List.empty => false
                })
    }

/// The self-hosted parser couldn't previously re-parse its own source:
/// `lang/elaborate.mo`'s `def sentinel : I64 := -1` (unparenthesized
/// negative literal body) is real, live corpus content, not a
/// hypothetical.
#[test]
def test_def_parser_negative_body : Bool :=
    match def_parser (Text.of_string "def sentinel : I64 := -1") {
        success rem out =>
            String.beq (Text.rest rem) "" && (match out.kind {
                def_d _ => true,
                _ => false
            }),
        fail _ => false
    }

// --- string_parse escape sequence tests ---
//
// Regression tests for `lang/parser/string.mo`'s escape handling: the
// previous version (`take_while is_not_quote`) stopped at the *first*
// raw `"` regardless of whether it was escaped, so any escaped quote
// truncated the string early instead of failing outright — invisible
// to a success/fail-only test, hence checking the decoded *content*
// below, not just parse success.

#[test]
def test_string_parse_plain : Bool :=
    match string_parse (Text.of_string "\"hello\"") {
        success rem out => String.beq (Text.rest rem) "" && term_lit_str_eq out "hello",
        fail _ => false
    }

#[test]
def test_string_parse_escaped_quote : Bool :=
    match string_parse (Text.of_string "\"a\\\"b\"") {
        success rem out => String.beq (Text.rest rem) "" && term_lit_str_eq out "a\"b",
        fail _ => false
    }

/// The specific ambiguity `string_body_escape`'s doc comment calls out:
/// an escaped backslash immediately followed by the REAL closing quote
/// must not be misread as "the quote is escaped too".
#[test]
def test_string_parse_escaped_backslash_before_close : Bool :=
    match string_parse (Text.of_string "\"a\\\\\"") {
        success rem out => String.beq (Text.rest rem) "" && term_lit_str_eq out "a\\",
        fail _ => false
    }

/// The exact corpus case that motivated this fix: `lang/json.mo`'s own
/// test fixture string, containing escaped quotes, backslash-n, and
/// backslash-t all in one literal.
#[test]
def test_string_parse_json_fixture : Bool :=
    match string_parse (Text.of_string "\"\\\"a\\\\nb\\\\tc\\\\\\\"d\\\"\"") {
        success rem out => String.beq (Text.rest rem) "" && term_lit_str_eq out "\"a\\nb\\tc\\\"d\"",
        fail _ => false
    }

#[test]
def test_string_parse_unknown_escape_fails : Bool :=
    match string_parse (Text.of_string "\"a\\qb\"") {
        success _ _ => false,
        fail _ => true
    }

// --- raw_string_parse tests ---
//
// Mirror the Rust reference's `parse_raw_string_literal` semantics (see
// `rust/core/src/parser/string.rs`): the closer is the first `"` followed by at
// least `n` `#`, consuming exactly `n` (extra `#` left in the remainder),
// matching `rustc`'s lexer which caps the closing hash count at the opening
// count. The body is verbatim -- no `\`-escape processing.

#[test]
def test_raw_string_parse_plain : Bool :=
    match raw_string_parse (Text.of_string "r\"hello\"") {
        success rem out => String.beq (Text.rest rem) "" && term_lit_str_eq out "hello",
        fail _ => false
    }

/// Backslashes are verbatim -- no escape processing.
#[test]
def test_raw_string_parse_backslash_literal : Bool :=
    match raw_string_parse (Text.of_string "r\"\\n\\t\"") {
        success rem out => String.beq (Text.rest rem) "" && term_lit_str_eq out "\\n\\t",
        fail _ => false
    }

/// n = 1: the user's example `r#" blab\"\"\" "#`.
#[test]
def test_raw_string_parse_n1 : Bool :=
    match raw_string_parse (Text.of_string "r#\" blab\"\"\" \"#") {
        success rem out => String.beq (Text.rest rem) "" && term_lit_str_eq out " blab\"\"\" ",
        fail _ => false
    }

/// n = 1: a `"` followed by fewer than 1 `#` is not a closer. `r#"a\"b\"#`
/// -> body `a\"b`, closer is the final `\"#`.
#[test]
def test_raw_string_parse_n1_embed_quote : Bool :=
    match raw_string_parse (Text.of_string "r#\"a\"b\"#") {
        success rem out => String.beq (Text.rest rem) "" && term_lit_str_eq out "a\"b",
        fail _ => false
    }

/// n = 2: embeds `"#` (one hash, fewer than n) in the body.
#[test]
def test_raw_string_parse_n2_embed_hash : Bool :=
    match raw_string_parse (Text.of_string "r##\"a\"#b\"##") {
        success rem out => String.beq (Text.rest rem) "" && term_lit_str_eq out "a\"#b",
        fail _ => false
    }

/// n = 3: embeds `"##` and `"#` in the body.
#[test]
def test_raw_string_parse_n3 : Bool :=
    match raw_string_parse (Text.of_string "r###\"x\"##\"y\"#z\"###") {
        success rem out => String.beq (Text.rest rem) "" && term_lit_str_eq out "x\"##\"y\"#z",
        fail _ => false
    }

/// Extra `#` beyond n are left in the remainder (rustc caps closing hashes
/// at n). `r##\"a\"###b\"##` -> body `a`, rest `#b\"##`.
#[test]
def test_raw_string_parse_extra_hashes : Bool :=
    match raw_string_parse (Text.of_string "r##\"a\"###b\"##") {
        success rem out => term_lit_str_eq out "a" && String.beq (Text.rest rem) "#b\"##",
        fail _ => false
    }

/// Multi-line body: newlines are literal content.
#[test]
def test_raw_string_parse_multiline : Bool :=
    match raw_string_parse (Text.of_string "r\"line1\nline2\"") {
        success rem out => String.beq (Text.rest rem) "" && term_lit_str_eq out "line1\nline2",
        fail _ => false
    }

/// Failures -- must backtrack cleanly so `variable ctx` handles a bare `r` /
/// `regex` / `r#`-not-followed-by-`\"` as an identifier.
#[test]
def test_raw_string_parse_failures : Bool :=
    let f1 : Bool := match raw_string_parse (Text.of_string "hello") { success _ _ => false, fail _ => true } in
    let f2 : Bool := match raw_string_parse (Text.of_string "r") { success _ _ => false, fail _ => true } in
    let f3 : Bool := match raw_string_parse (Text.of_string "r#") { success _ _ => false, fail _ => true } in
    let f4 : Bool := match raw_string_parse (Text.of_string "rx") { success _ _ => false, fail _ => true } in
    let f5 : Bool :=
        match raw_string_parse (Text.of_string "r\"unterminated") { success _ _ => false, fail _ => true } in
    let f6 : Bool :=
        match raw_string_parse (Text.of_string "r#\"unterminated") { success _ _ => false, fail _ => true } in
    f1 && f2 && f3 && f4 && f5 && f6

/// Disambiguation at the atom level: `r"..."` parses via `raw_string_parse`
/// (ahead of `variable ctx` in `atom_parsers`), so `atom_term` yields a Lit,
/// not `App(r, "...")`.
#[test]
def test_raw_string_atom_disambiguation : Bool :=
    match atom_term (Text.of_string "r\"hello\"") {
        success rem out => String.beq (Text.rest rem) "" && term_lit_str_eq out "hello",
        fail _ => false
    }

#[partial]
def term_lit_str_eq (t : ParseTerm) (expected : String) : Bool :=
    match t.kind {
        ParseTermKind.lit lit_val => match lit_val {
            ParseLiteral.str s => String.beq s expected,
            _ => false
        },
        _ => false
    }

#[test]
def test_def_do_block : Bool :=
    match def_parser (Text.of_string "def main : Unit { return 0 }") {
        success rem out =>
            match out.kind {
                def_d d => String.beq (Text.rest rem) "",
                _ => false
            },
        fail _ => false
    }

// ─── `return term` shorthand for `do { return term }` ──────────────────

/// `Term.app monad_pure_term (Term.lit (Literal.num n _))` -- the exact
/// shape both `do { return n }` and its `return n` shorthand desugar to
/// (see `desugar_do_inner`'s `ret_s` case, lang/types.mo).
#[partial]
def return_shorthand_is_pure_of_num (t : ParseTerm) (n : I64) : Bool :=
    match (lower_parse_term lower_ctx_bare t) {
        Term.app head arg =>
            match head {
                Term.var idx _ => I64.beq idx (-1) &&
                    match arg { Term.lit lit_val => match lit_val {
                        Literal.num m _suffix => I64.beq m n,
                        _ => false
                    },
                        _ => false
                    },
                _ => false
            },
        _ => false
    }

/// AST equality between the two spellings is what proves this is real
/// sugar (same desugar function, same output), not a parallel/divergent
/// implementation.
#[test]
def test_return_shorthand_matches_do_block_form : Bool :=
    match expression (Text.of_string "return 1") {
        success rem1 t1 =>
            match expression (Text.of_string "do { return 1 }") {
                success rem2 t2 =>
                    String.beq (Text.rest rem1) "" && String.beq (Text.rest rem2) "" &&
                        return_shorthand_is_pure_of_num t1 1 &&
                        return_shorthand_is_pure_of_num t2 1,
                fail _ => false
            },
        fail _ => false
    }

#[test]
def test_return_shorthand_as_def_body : Bool :=
    match def_parser (Text.of_string "def f : I64 := return 1") {
        success rem out =>
            match out.kind {
                def_d d => String.beq (Text.rest rem) "",
                _ => false
            },
        fail _ => false
    }

#[test]
def test_return_shorthand_as_if_branch : Bool :=
    match expression (Text.of_string "if true then return 1 else return 2") {
        success rem _ => String.beq (Text.rest rem) "",
        fail _ => false
    }

#[test]
def test_return_shorthand_as_match_case_body : Bool :=
    match expression (Text.of_string "match x { some v => return v, none => return 0 }") {
        success rem _ => String.beq (Text.rest rem) "",
        fail _ => false
    }

#[test]
def test_class_parser : Bool :=
    match class_parser (Text.of_string "class Show A { def show (a : A) : String }") {
        success rem out =>
            match out.kind {
                class_d c => String.beq (Text.rest rem) "",
                _ => false
            },
        fail _ => false
    }

#[test]
def test_instance_parser : Bool :=
    match instance_parser (Text.of_string
        "instance Functor Maybe { def map f m := match m { some a => a, none => none } }") {
        success rem out =>
            match out.kind {
                instance_d i => String.beq (Text.rest rem) "",
                _ => false
            },
        fail _ => false
    }

/// Regression test for `Instance.defs` (lang/types.mo): `instance_close`
/// used to fully parse an instance's own method defs (via
/// `instance_methods`'s accumulator) and then discard them outright —
/// `.defs` should now hold exactly the one parsed method, named `map`.
#[test]
def test_instance_parser_captures_method_defs : Bool :=
    match instance_parser (Text.of_string
        "instance Functor Maybe { def map f m := match m { some a => a, none => none } }") {
        success _ out =>
            match out.kind {
                instance_d i =>
                    match i {
                        ParseInstance.mk _ _ _ _ _ _ defs =>
                            match defs {
                                List.cons d rest =>
                                    match rest {
                                        List.empty =>
                                            match d {
                                                ParseDef.mk {name, ..} =>
                                                    String.beq (show_name_path name) "map",
                                            },
                                        List.cons _ _ => false,
                                    },
                                List.empty => false,
                            },
                    },
                _ => false
            },
        fail _ => false
    }

/// Companion test: a fully-typed instance method signature (`def beq (a
/// b : Bool) : Bool := ...`) is captured with a real Pi-typed signature,
/// not just a name — mirrors `class_method_ret_type_val`'s own doc
/// comment concern about this exact bug class for `Class.methods`.
#[test]
def test_instance_parser_typed_method_signature : Bool :=
    match instance_parser (Text.of_string "instance BEq Bool { def beq (a b : Bool) : Bool := true }") {
        success _ out =>
            match out.kind {
                instance_d i =>
                    match i {
                        ParseInstance.mk _ _ _ _ _ _ defs =>
                            match defs {
                                List.cons d rest =>
                                    match rest {
                                        List.empty =>
                                            match d {
                                                ParseDef.mk {name, typ, ..} =>
                                                    String.beq (show_name_path name) "beq" &&
                                                    match typ.kind {
                                                        ParseTermKind.pi _ _ _ => true,
                                                        _ => false,
                                                    },
                                            },
                                        List.cons _ _ => false,
                                    },
                                List.empty => false,
                            },
                    },
                _ => false
            },
        fail _ => false
    }

#[test]
def test_decl_parser_def : Bool :=
    match decl_parser (Text.of_string "def add (a: I64) (b: I64) : I64 := a + b") {
        success rem out =>
            match out.kind {
                def_d d => String.beq (Text.rest rem) "",
                _ => false
            },
        fail _ => false
    }

#[test]
def test_decl_parser_fail : Bool :=
    match decl_parser (Text.of_string "foobar") {
        success rem out => false,
        fail _ => true
    }

/// End-to-end confirmation of the furthest-failure-wins fix
/// (`lang/parser/combinators.mo`'s `alt_fold`/`furthest_error`) plus
/// `decl_fail_to_unknown`'s relaxed relabeling: `def f (x` recognizes
/// the `def` keyword and gets partway into its parameter list before
/// failing on the missing `)` — that failure position is strictly
/// deeper into the input than `decl_parser`'s own starting point, so
/// it must survive as-is rather than being flattened to the generic
/// "unknown declaration" fallback (which is reserved for input that
/// doesn't match the start of any known declaration form at all, see
/// `test_decl_parser_fail` above).
#[test]
def test_decl_parser_preserves_deep_failure_position : Bool :=
    let source : String := "def f (x" in
    match decl_parser (Text.of_string source) {
        success _ _ => false,
        fail e => Bool.not (I64.beq (Input.input_len (parse_error_remaining e)) (String.length source))
    }

// ─── AST debug helpers ───────────────────────────────────────────────────

#[partial]
def debug_decl_count (decl_list : List Decl) : I64 :=
    match decl_list {
        List.empty => 0,
        List.cons d rest => 1 + debug_decl_count rest
    }

// ─── Multi-declaration parser tests ──────────────────────────────────────────────────────

#[test]
def test_decls_empty : Bool :=
    match decls_parser (Text.of_string "") {
        success rem decl_list =>
            String.beq (Text.rest rem) "" && match decl_list {
                List.empty => true,
                List.cons _ _ => false
            },
        fail _ => false
    }

#[test]
def test_decls_whitespace_only : Bool :=
    match decls_parser (Text.of_string "  ") {
        success rem decl_list =>
            String.beq (Text.rest rem) "" && match decl_list {
                List.empty => true,
                List.cons _ _ => false
            },
        fail _ => false
    }

#[test]
def test_decls_one_use : Bool :=
    match decls_parser (Text.of_string "use prelude") {
        success rem decl_list => String.beq (Text.rest rem) "",
        fail _ => false
    }

#[test]
def test_decls_two_parsed : Bool :=
    match decls_parser (Text.of_string "use prelude open IO") {
        success rem decl_list => String.beq (Text.rest rem) "",
        fail _ => false
    }

#[test]
def test_decls_def : Bool :=
    match decls_parser (Text.of_string "def x : I64 := 42") {
        success rem decl_list => String.beq (Text.rest rem) "",
        fail _ => false
    }

#[test]
def test_decls_decl_plus_noise : Bool :=
    match decls_parser (Text.of_string "use prelude  garbage") {
        success rem decl_list => true,
        fail _ => false
    }

/// `decls_parser_strict`'s whole reason for existing: unlike the lenient
/// `decls_parser` (whose `test_decls_decl_plus_noise` above passes by
/// SILENTLY DISCARDING "garbage"), the strict twin correctly reports a
/// real failure — this is genuinely-broken content, not end-of-file.
#[test]
def test_decls_parser_strict_reports_failure_on_garbage : Bool :=
    match decls_parser_strict (Text.of_string "use prelude  garbage") {
        success _ _ => false,
        fail _ => true
    }

/// On genuinely-complete, fully-parseable input, the strict and lenient
/// parsers agree.
#[test]
def test_decls_parser_strict_succeeds_on_clean_input : Bool :=
    match decls_parser_strict (Text.of_string "use prelude open IO") {
        success rem decl_list => String.beq (Text.rest rem) "" && I64.beq (debug_decl_count decl_list) 2,
        fail _ => false
    }

/// The rendered diagnostic for a real strict-mode failure round-trips
/// through `location_of_remaining`/`render_parse_error` end to end,
/// with the correct message and position — this is the exact shape
/// `lang.module`'s `try_parse_decls_strict` (and, through it,
/// `cli/src/main.mo`'s CLI error path) reports on a genuine parse failure.
#[test]
def test_decls_parser_strict_error_renders_with_position : Bool :=
    let source : String := "use prelude\n\ngarbage here" in
    match decls_parser_strict (Text.of_string source) {
        success _ _ => false,
        fail e =>
            let rendered : String := render_parse_error source Option.none e in
            String.contains rendered "at 3:1" && String.contains rendered "garbage here"
    }

#[test]
def test_decls_count_two : Bool :=
    match decls_parser (Text.of_string "use prelude open IO") {
        success rem decl_list =>
            String.beq (Text.rest rem) "" && I64.beq (debug_decl_count decl_list) 2,
        fail _ => false
    }

#[test]
def test_decls_count_one : Bool :=
    match decls_parser (Text.of_string "def x : I64 := 1") {
        success rem decl_list =>
            String.beq (Text.rest rem) "" && I64.beq (debug_decl_count decl_list) 1,
        fail _ => false
    }

#[test]
def test_decls_kind_use : Bool :=
    match decls_parser (Text.of_string "use prelude") {
        success rem decl_list =>
            match decl_list {
                List.cons d rest =>
                    match rest { List.empty => String.beq (Text.rest rem) "", List.cons _ _ => false },
                List.empty => false
            },
        fail _ => false
    }

#[test]
def test_decls_type_decl : Bool :=
    match decls_parser (Text.of_string "type Maybe A { some (a : A), none }") {
        success rem decl_list => String.beq (Text.rest rem) "",
        fail _ => false
    }

// test_decls_class/test_decls_struct removed: identical input strings to
// test_class_parser/test_struct_parser above, just routed through
// decls_parser's dispatch instead of the direct parser, with a strictly
// weaker assertion (no Decl-variant match). decls_parser's dispatch
// mechanism (alt_fold over decl_parsers) is generic, not per-construct, and
// is already exercised for other decl kinds by test_decls_mixed below.

#[test]
def test_decls_mixed : Bool :=
    match decls_parser (Text.of_string "use prelude  open IO  def main : I64 := 42") {
        success rem decl_list =>
            String.beq (Text.rest rem) "" && I64.beq (debug_decl_count decl_list) 3,
        fail _ => false
    }

// ─── Phase 1.5 integration tests ───────────────────────────────────────────

// test_decls_fromlist_one_line removed: byte-for-byte identical input to
// test_class_with_default_param above, same class_parser call, strictly
// weaker assertion (just `true` on success, not even `rem == ""`).

#[test]
def test_decls_prelude_features : Bool :=
    match decls_parser (Text.of_string "\ntype Any {\n  any {A : Type} (value: A)\n}\n\nclass Functor (F: Type -> Type) {\n  def map (f: A -> B) : (F A) -> F B\n}\n\nclass FromListLiteral (L : Type -> Type := List) {\n  def cons (a : A) : L A -> L A\n  def empty : L A\n}\n\n/// HAdd\nclass [HAdd A A] Add A {\n  def add (a: A) (b: A) : A\n}\n\ninstance [Show A] Show (List A) {\n  def show xs := \"list\"\n}\n") {
        success rem decl_list =>
            I64.beq (debug_decl_count decl_list) 5,
        fail _ => false
    }

#[test]
def test_decls_fromlist_one_line_nl : Bool :=
    match class_parser (Text.of_string
        "class FromListLiteral (L : Type -> Type := List) {\n  def cons (a : A) : L A -> L A\n}\n") {
        success rem _ => true,
        fail _ => false
    }

#[test]
def test_decls_fromlist_empty_sig_nl : Bool :=
    match class_parser (Text.of_string "class FromListLiteral (L : Type -> Type := List) {\n  def empty : L A\n}\n") {
        success rem _ => true,
        fail _ => false
    }

#[test]
def test_is_space_newline : Bool :=
    is_space "\n"

// --- Multiplicity prefix on def/lambda params (gap §1) ---

/// The multiplicity a single explicit param group actually carries, via
/// `def_params_loop` -- the level the prefix is PARSED at. `def_parser`
/// cannot be used to observe this: `build_param_pi_chain` and
/// `lam_parsed_params_loop` both drop `ParseParam.mult` on the floor
/// (`Term.pi`/`Term.lam` have no multiplicity field at all), so every
/// def-param multiplicity is erased by lowering regardless of form. The
/// `def_parser` tests below can therefore only assert that the prefix
/// PARSES -- which is exactly why a dropped `mult` went unnoticed in the
/// destructured branch.
#[partial]
def parsed_param_mult (pp : ParsedParam) : Multiplicity := match pp {
    ParsedParam.plain p => p.mult,
    ParsedParam.destructured p _fp => p.mult,
}

#[partial]
def first_param_mult (input : Text) : Option Multiplicity :=
    match def_params_loop input List.empty {
        success _ params =>
            match list_reverse params {
                List.cons pp _ => Option.some (parsed_param_mult pp),
                List.empty => Option.none,
            },
        fail _ => Option.none,
    }

def mult_is_many (m : Option Multiplicity) : Bool := match m {
    Option.some mm => match mm { Multiplicity.many => true, _ => false },
    Option.none => false,
}

/// The `!`/`?`/`%` multiplicity prefixes were removed from the grammar:
/// every one of these spellings is now a parse error, on the plain and
/// the destructured param form alike. Mirrors the Rust reference's own
/// `test_parse_mixed_multiplicity_params`.
#[test]
def test_def_param_linear_prefix : Bool :=
    match def_parser (Text.of_string "def f (!x : I64) : I64 := x") {
        success _ _ => false,
        fail _ => true
    }

#[test]
def test_def_param_affine_prefix : Bool :=
    match def_parser (Text.of_string "def f (?x : I64) : I64 := x") {
        success _ _ => false,
        fail _ => true
    }

#[test]
def test_def_param_zero_prefix : Bool :=
    match def_parser (Text.of_string "def f (%x : I64) : I64 := x") {
        success _ _ => false,
        fail _ => true
    }

#[test]
def test_def_param_linear_multi_name : Bool :=
    match def_parser (Text.of_string "def f (!x y : I64) : I64 := x") {
        success _ _ => false,
        fail _ => true
    }

#[test]
def test_destructured_param_linear_prefix : Bool :=
    match def_parser (Text.of_string "def f (!{x, y} : P) : I64 := x") {
        success _ _ => false,
        fail _ => true
    }

#[test]
def test_lambda_typed_linear_prefix : Bool :=
    match expression (Text.of_string "fn (!x : I64) => x") {
        success _ _ => false,
        fail _ => true
    }

/// No prefix still means `many`, both param forms.
#[test]
def test_explicit_param_defaults_to_many_mult : Bool :=
    mult_is_many (first_param_mult (Text.of_string "(x : I64)"))

#[test]
def test_destructured_param_defaults_to_many_mult : Bool :=
    mult_is_many (first_param_mult (Text.of_string "({x, y} : P)"))

// --- Char literals (gap §2) ---

/// Asserts the PAYLOAD, not just that it parses: `'M'` must lower to a
/// `ParseLiteral.char` holding a real `Char` whose bytes are `M`. The
/// "does it parse" form of this test is what let `Literal.char` ship
/// unhandled by a dozen exhaustive matches.
#[test]
def test_char_literal_simple : Bool :=
    match expression (Text.of_string "'M'") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind {
                ParseTermKind.lit l =>
                    match l {
                        ParseLiteral.char c => String.beq (char_to_string c) "M",
                        _ => false
                    },
                _ => false
            },
        fail _ => false
    }

/// A multi-byte codepoint keeps all of its UTF-8 bytes.
#[test]
def test_char_literal_multibyte : Bool :=
    match expression (Text.of_string "'λ'") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind {
                ParseTermKind.lit l =>
                    match l {
                        ParseLiteral.char c => String.beq (char_to_string c) "λ",
                        _ => false
                    },
                _ => false
            },
        fail _ => false
    }

#[test]
def test_char_literal_escape_newline : Bool :=
    match expression (Text.of_string "'\\n'") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind {
                ParseTermKind.lit l =>
                    match l {
                        ParseLiteral.char c => String.beq (char_to_string c) "\n",
                        _ => false
                    },
                _ => false
            },
        fail _ => false
    }

#[test]
def test_char_literal_escape_quote : Bool :=
    match expression (Text.of_string "'\\''") {
        success rem out => String.beq (Text.rest rem) "",
        fail _ => false
    }

#[test]
def test_char_literal_in_def : Bool :=
    match def_parser (Text.of_string "def c : Char := 'M'") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind { ParseDeclKind.def_d _ => true, _ => false },
        fail _ => false
    }

// --- Named instances (gap §3) ---

#[test]
def test_named_instance : Bool :=
    match instance_parser (Text.of_string "instance MyEq : BEq I64 { def beq (a b : I64) : Bool := true }") {
        success rem out => String.beq (Text.rest rem) "",
        fail _ => false
    }

#[test]
def test_named_instance_with_constraints : Bool :=
    match instance_parser (Text.of_string "instance [Show A] MyShow : Show A { def show (a : A) : String := \"x\" }") {
        success rem out => String.beq (Text.rest rem) "",
        fail _ => false
    }

#[test]
def test_unnamed_instance_still_works : Bool :=
    match instance_parser (Text.of_string "instance BEq I64 { def beq (a b : I64) : Bool := true }") {
        success rem out => String.beq (Text.rest rem) "",
        fail _ => false
    }

// --- _ hole in term position (gap §4) ---

#[test]
def test_hole_in_type_annotation : Bool :=
    match expression (Text.of_string "(42 : _)") {
        success rem out => String.beq (Text.rest rem) "",
        fail _ => false
    }

#[test]
def test_hole_not_var : Bool :=
    match expression (Text.of_string "_") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind { ParseTermKind.hole => true, _ => false },
        fail _ => false
    }

#[test]
def test_hole_in_def_type : Bool :=
    match def_parser (Text.of_string "def f (x : I64) : I64 := (x : _)") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind { ParseDeclKind.def_d _ => true, _ => false },
        fail _ => false
    }

// --- Brace-form def params with defaults (gap §5) ---

#[test]
def test_brace_param_with_default : Bool :=
    match def_parser (Text.of_string "def scale {factor : I64 := 2, p : I64} : I64 := factor * p") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind { ParseDeclKind.def_d _ => true, _ => false },
        fail _ => false
    }

#[test]
def test_brace_param_with_default_last : Bool :=
    match def_parser (Text.of_string "def f {p : I64, factor : I64 := 2} : I64 := factor * p") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind { ParseDeclKind.def_d _ => true, _ => false },
        fail _ => false
    }

#[test]
def test_brace_param_no_default_still_works : Bool :=
    match def_parser (Text.of_string "def scale {factor : I64, p : I64} : I64 := factor * p") {
        success rem out =>
            String.beq (Text.rest rem) "" &&
            match out.kind { ParseDeclKind.def_d _ => true, _ => false },
        fail _ => false
    }
