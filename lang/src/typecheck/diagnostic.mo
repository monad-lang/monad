/// Human-readable rendering for `TypeError` (`lang/types.mo`) — the
/// type-checking counterpart to `lang/parser/diagnostic.mo`'s
/// `render_parse_error`, mirroring how the Rust reference splits parse
/// vs. type diagnostics across `rust/core/src/parser/error.rs` and
/// `rust/core/src/eval/type.rs::type_error_as_diagnostics`.
///
/// Unlike `ParseError`, `TypeError` carries no source location — but that
/// is a fact about the ERROR, not about the AST. Terms DO carry locations
/// (`Term.ctx` wrappers, built by the located parse that every path runs:
/// see `Term.ctx`'s own doc in `lang/src/types.mo`); none of them reaches a
/// payload. `type_check_located` discards the location when the check
/// FAILS (`lang/src/typecheck/infer.mo`'s `err e => err e`), `unify` peels
/// wrappers at entry (`lang/src/typecheck/unify.mo`), and the
/// name-resolution variants — `unknown_var`, the most common diagnostic
/// there is — have no term field to carry one at all. So a rendered
/// `TypeError` can say *which declaration* failed and *why*, but not
/// *line:column* the way a parse error can — `render_type_error` takes a
/// `context_name` (typically a declaration's name) to stand in for that
/// missing location. This is measured, not assumed: the five probes in
/// `lang/src/tests/unify_tests.mo` pin it, including the nested-operand
/// case, where a payload can have a bare root and a LOCATED child.
/// Attaching the location at the innermost enclosing located node is the
/// follow-up that would make ranges expression-granular; it is not
/// attempted here.

use lang::types {
    Identifier, NamePath, NameRef, TypeError, concrete, id, show_identifier, show_name_path,
    show_operator, show_qualified_name, sort,
}
use lib::pretty {show_term}

/// `NameRef` (`lang/types.mo`) has no `Show`/to-string helper of its
/// own yet — the variants wrap `Identifier`/`NamePath`/`QualifiedName`/
/// `Operator`, each of which already has one.
#[partial]
pub def name_ref_to_string (n : NameRef) : String :=
    match n {
        // A `nid` may hold a FLATTENED qualified reference: the parse
        // lowering renders a `nqn` in the def-side symbol convention
        // (`std.process::process_id`) so references and definitions agree
        // for codegen, and the checker rebuilds it as a bare `nid`.
        // Printing that verbatim shows an internal spelling the user
        // never wrote -- restore the SOURCE form for display.
        NameRef.nid id => show_source_spelling id,
        NameRef.nnp np => show_name_path np,
        NameRef.nqn qn => show_qualified_name qn,
        NameRef.nop op => show_operator op,
    }

/// A human-readable description of what went wrong — one line per
/// `TypeError` variant (`lang/types.mo:252`).
#[partial]
pub def type_error_message (e : TypeError) : String :=
    match e {
        TypeError.mismatch expected actual =>
            String.concat "type mismatch: expected " (String.concat (show_term expected) (String.concat ", found " (show_term actual))),
        TypeError.unknown_var name =>
            String.concat "unknown variable '" (String.concat (name_ref_to_string name) "'"),
        TypeError.unknown_type name =>
            String.concat "unknown type '" (String.concat (name_ref_to_string name) "'"),
        TypeError.unknown_constructor name =>
            String.concat "unknown constructor '" (String.concat (name_ref_to_string name) "'"),
        TypeError.not_a_function term =>
            String.concat "not a function: " (show_term term),
        TypeError.not_a_type term =>
            String.concat "not a type: " (show_term term),
        TypeError.infinite_type term =>
            String.concat "infinite type: " (show_term term),
        TypeError.custom msg => msg,
        // The affine-by-default experiment's three
        // (Milestone 2).
        // Each names the remedy that actually applies rather than just
        // reporting a count, because under Design B the three cases
        // have genuinely different fixes.
        TypeError.copy_required name typ uses =>
            String.concat "`" (String.concat (show_identifier name)
                (String.concat "` : " (String.concat (show_term typ)
                    (String.concat " is used " (String.concat (I64.to_string uses)
                        (String.concat " times but is affine; `Clone.clone (Shared.of x)` gives a fresh owner,"
                            " a view (`Shared`) reads it without owning, or give its type a Copy instance if a duplicate is really wanted -- Copy is a commitment, not a convenience")))))),
        TypeError.value_used_after_move name typ owning =>
            String.concat "`" (String.concat (show_identifier name)
                (String.concat "` : " (String.concat (show_term typ)
                    (String.concat " is moved " (String.concat (I64.to_string owning)
                        " times; a view cannot fix this -- it needs `Clone.clone` for an explicit fresh owner, or a rewrite"))))),
        TypeError.linear_unused name typ =>
            String.concat "linear `" (String.concat (show_identifier name)
                (String.concat "` : " (String.concat (show_term typ)
                    " is never used; linear means exactly once"))),
        // The `#[proof]`-on-a-DEF retirement. Worded to say what changed and
        // what to do, because the flag silently doing nothing is the failure
        // mode this diagnostic exists to prevent -- the author needs to know
        // the body is now checked, not merely that the attribute is stale.
        TypeError.proof_attr_on_def_retired name typ =>
            String.concat "`#[proof]` on def `" (String.concat (show_identifier name)
                (String.concat_all [
                    "` no longer exempts its body from the affine rule;",
                    " `#[proof]` is a TYPE property (an erased value has no run-time",
                    " representation) and is unchanged on type declarations. This body",
                    " is now checked like any other -- make it `Copy`-clean, add an",
                    " `allow_non_affine` attribute with a reason, or, if a whole MOTE",
                    " wants declaration-only verification, set `[host] verify = \"declarations\"`",
                    " in its `mote.toml` (what `proofs/` does)",
                ])),
        // The view rule. Named for the fix: the payload has an owner
        // already, so either read the view or copy it deliberately.
        TypeError.borrowed_value_escapes name typ =>
            String.concat "`" (String.concat (show_identifier name)
                (String.concat "` : " (String.concat (show_term typ)
                    " is a borrowed view from `Shared.get`; it cannot be stored, returned, or passed to an owning parameter -- read it, or copy it with `Clone.clone`"))),
        // A class with no instance for this carrier: name the class and the
        // carrier, because the fix is an `instance C T`. Two callers reach
        // this — a def whose DECLARED constraint is unsatisfied, and a
        // class-METHOD call with no instance — so the wording names the need,
        // not the declaration shape.
        TypeError.missing_instance cls typ =>
            String.concat "no instance of `" (String.concat (show_name_path cls)
                (String.concat "` for `" (String.concat (show_term typ)
                    "` -- a dictionary is needed here, and none can be defaulted"))),
        // View types / `#[linear]`. Each names the rule it enforces, because
        // the fixes differ: remove the instance, remove the annotation, or
        // stop hiding the handle.
        TypeError.proof_copied typ =>
            String.concat "`Copy`/`Clone` is not allowed for the linear or proof type "
                (String.concat (show_term typ) "; such a value must never be duplicated"),
        TypeError.proof_erased_binder name typ =>
            String.concat "proof `" (String.concat (show_identifier name)
                (String.concat "` : " (String.concat (show_term typ)
                    " is forced linear; `?` and `%` are not allowed on a proof binder"))),
        TypeError.proof_at_runtime_position name typ =>
            String.concat "proof `" (String.concat (show_identifier name)
                (String.concat "` : " (String.concat (show_term typ)
                    " has no run-time representation; user proof binders and returns are not supported yet"))),
        TypeError.view_captured name typ =>
            String.concat "linear `" (String.concat (show_identifier name)
                (String.concat "` : " (String.concat (show_term typ)
                    " is captured by a closure; a linear or proof value may not be captured"))),
        TypeError.view_stored_in_container name typ =>
            String.concat "linear `" (String.concat (show_identifier name)
                (String.concat "` : " (String.concat (show_term typ)
                    " is stored in a re-readable container (`Shared`/`Ref`/`Array`); that could hand out two handles"))),
        TypeError.view_in_container typ =>
            String.concat "`" (String.concat (show_term typ)
                "` wraps a linear or proof type in `Shared`/`Ref`/`Array`, which is re-readable; that could hand out two handles"),
        TypeError.linear_erased_binder name typ =>
            String.concat "linear `" (String.concat (show_identifier name)
                (String.concat "` : " (String.concat (show_term typ)
                    " cannot be erased with `%`; a linear value has a run-time representation"))),
        TypeError.linear_global_value typ =>
            String.concat "`" (String.concat (show_term typ)
                "` cannot be a global value: a linear value is moved, not named, so every reference would hand out the same handle; give the def at least one parameter"),
        TypeError.instance_method_signature cls method expected found =>
            String.concat "instance method `" (String.concat (show_identifier method)
                (String.concat "` of class `" (String.concat (show_name_path cls)
                    (String.concat "` has type " (String.concat (show_term found)
                        (String.concat ", but the class declares " (show_term expected))))))),
        TypeError.instance_method_not_in_class cls method =>
            String.concat "`" (String.concat (show_identifier method)
                (String.concat "` is not a method of class `" (String.concat (show_name_path cls)
                    "`; an instance may only define its class's methods"))),
        TypeError.instance_determined_unsolved cls name =>
            String.concat "this instance of `" (String.concat (show_name_path cls)
                (String.concat "` does not determine `" (String.concat (show_identifier name)
                    "`: annotate a method whose class signature mentions it"))),
        TypeError.elim_impossible_minor ind ctor =>
            String.concat "constructor `" (String.concat (show_name_path ctor)
                (String.concat "` of `" (String.concat (show_name_path ind)
                    "` can occur here, so its minor cannot be `impossible`"))),
        TypeError.non_exhaustive_match ind missing => non_exhaustive_match_message ind missing,
        TypeError.match_unresolved_inductive typ =>
            String.concat "cannot match on a value of type " (String.concat (show_term typ)
                ": it is not an inductive type in scope, so the match's coverage cannot be checked"),
        TypeError.struct_update_unresolved_base typ =>
            String.concat "cannot update a value of type " (String.concat (show_term typ)
                ": it is not a struct type in scope, so the update cannot rebuild a constructor"),
        // An implicit proof obligation (`{pf : Fits i n}`). The first names
        // the proposition and the remedy; the other two name the argument
        // that is not a value, because a computed index or an abstract
        // length is legal code -- it just belongs to the runtime-checked
        // operation.
        TypeError.proof_not_holding goal =>
            String.concat "cannot prove " (String.concat (show_term goal)
                ": the proposition does not hold for these indices; use the runtime-checked operation"),
        TypeError.proof_index_not_static goal index =>
            String.concat "the index " (String.concat (show_term index)
                (String.concat " is not a literal, so " (String.concat (show_term goal)
                    " cannot be discharged; use the runtime-checked operation for a computed index"))),
        TypeError.proof_bound_not_static goal bound =>
            String.concat "the bound " (String.concat (show_term bound)
                (String.concat " is not a literal, so " (String.concat (show_term goal)
                    " cannot be discharged; use the runtime-checked operation"))),
        TypeError.proof_undecided goal =>
            String.concat "cannot decide " (String.concat (show_term goal)
                " from its constructors; use the runtime-checked operation"),
    }

/// `` `T.d` `` -- the constructor qualified by its OWN inductive's name.
/// The qualifier is not decoration: a constructor's `NamePath` is never
/// type-prefixed, so rendering it bare would print `` `d` `` for every type
/// that has a `d` -- and the prelude declares both `List` and `Vec` with a
/// `cons`.
def quoted_ctor_path (ty : String) (np : NamePath) : String :=
    let bare : String := match np {
        NamePath.mk ids => match List.last ids {
            Option.some last_id => show_identifier last_id,
            Option.none => "",
        },
    } in
    "`" ++ ty ++ "." ++ bare ++ "`"

/// `` `T.d`, `T.e` `` -- the missing constructors backticked and comma
/// separated, in the caller's order (which is the inductive's DECLARATION
/// order). Determinism matters here: the check-plan cache keys on the
/// diagnostic text, so the same file must render byte-identically.
def missing_ctor_names_joined (ty : String) (missing : List NamePath) : String :=
    match missing {
        List.empty => "",
        List.cons hd rest =>
            match rest {
                List.empty => quoted_ctor_path ty hd,
                List.cons _ _ =>
                    String.concat (quoted_ctor_path ty hd)
                        (String.concat ", " (missing_ctor_names_joined ty rest)),
            },
    }

/// The text of an incomplete match, shared by the error and the warning.
pub def non_exhaustive_match_message (ind : NamePath) (missing : List NamePath) : String :=
    let listed : String := missing_ctor_names_joined (show_name_path ind) missing in
    if I64.beq (List.length missing) 1
    then "non-exhaustive match: " ++ listed ++ " is not covered (add an arm for it, or a `_` arm)"
    else "non-exhaustive match: " ++ listed ++ " are not covered (add arms for them, or a `_` arm)"

/// Render a full diagnostic for a type error — same visual family as
/// `render_parse_error`'s header/arrow-line
/// (`lang/parser/diagnostic.mo`), just without a line:col (see this
/// file's header comment).
#[partial]
pub def render_type_error (context_name : String) (path : Option String) (e : TypeError) : String :=
    render_type_diagnostic "error: " context_name path e

/// The warning sibling -- same header/arrow shape, severity word
/// `warning`. `e` is usually a `TypeError.custom`: a warning is rendered
/// message text the check path reports without rejecting (today, a
/// non-exhaustive match's gap), not a demoted error.
#[partial]
pub def render_type_warning (context_name : String) (path : Option String) (e : TypeError) : String :=
    render_type_diagnostic "warning: " context_name path e

/// The shared body. `severity` is the whole prefix, trailing space included.
///
/// Split out, with the severity word coming from the CALLER, because
/// `type_error_message` is prefix-free -- so a demoted diagnostic can
/// never read `warning: error: ...`.
#[partial]
def render_type_diagnostic (severity : String) (context_name : String) (path : Option String) (e : TypeError) : String :=
    let msg : String := type_error_message e in
    let header : String := String.concat severity (String.concat msg (String.concat " in " (String.concat context_name "\n"))) in
    let path_str : String := match path {
        Option.some p => p,
        Option.none => "",
    } in
    String.concat header (String.concat "  --> " (String.concat path_str "\n"))

// --- Tests ---

#[test]
def test_type_error_message_mismatch : Bool :=
    String.beq (type_error_message (TypeError.mismatch (Term.sort (SortLevel.concrete 1)) (Term.sort (SortLevel.concrete 2)))) "type mismatch: expected Type, found Type 1"

#[test]
def test_type_error_message_unknown_var : Bool :=
    String.beq (type_error_message (TypeError.unknown_var (NameRef.nid (Identifier.id "foo")))) "unknown variable 'foo'"

#[test]
def test_type_error_message_unknown_type : Bool :=
    String.beq (type_error_message (TypeError.unknown_type (NameRef.nid (Identifier.id "Bar")))) "unknown type 'Bar'"

#[test]
def test_type_error_message_unknown_constructor : Bool :=
    String.beq (type_error_message (TypeError.unknown_constructor (NameRef.nid (Identifier.id "Baz")))) "unknown constructor 'Baz'"

#[test]
def test_type_error_message_custom : Bool :=
    String.beq (type_error_message (TypeError.custom "something went wrong")) "something went wrong"

#[test]
def test_render_type_error_includes_context_and_path : Bool :=
    let rendered : String := render_type_error "my_def" (Option.some "examples/foo.mo") (TypeError.custom "bad thing") in
    String.contains rendered "error: bad thing in my_def"
        && String.contains rendered "--> examples/foo.mo"

#[test]
def test_render_type_error_no_path : Bool :=
    let rendered : String := render_type_error "my_def" Option.none (TypeError.custom "bad thing") in
    String.contains rendered "error: bad thing in my_def"
        && String.contains rendered "-->"

/// The warning sibling: same body, severity word swapped. `warning:` and
/// never `warning: error:` -- the prefix-free message is what makes that
/// impossible, which is the reason the severity word comes from the
/// caller at all.
#[test]
def test_render_type_warning_includes_context_and_path : Bool :=
    let rendered : String := render_type_warning "my_def" (Option.some "examples/foo.mo") (TypeError.custom "gap here") in
    String.contains rendered "warning: gap here in my_def"
        && String.contains rendered "--> examples/foo.mo"

/// An identifier as the user would have written it. Only a flattened
/// qualified reference differs: its module half is dot-joined internally
/// and `::`-joined in source. Everything else passes through untouched.
#[partial]
def show_source_spelling (id : Identifier) : String :=
    let text : String := show_identifier id in
    let cut : I64 := source_spelling_sep text 0 in
    if cut < 0 then text
    else String.concat (dots_to_colons (String.slice text 0 cut)) (String.drop cut text)

/// Index of the `::` separating the module half from the name half, or
/// -1 when there is none. Only the FIRST `::` matters: a minted name has
/// exactly one, and the name half's own `.`s must be left alone.
#[partial]
def source_spelling_sep (s : String) (i : I64) : I64 :=
    if i + 1 < String.length s then
        if String.beq (String.slice s i 2) "::" then i
        else source_spelling_sep s (i + 1)
    else (0 - 1)

/// Rewrite `.` to `::` in a module half. Byte-wise rebuild rather than
/// split+intercalate: the list-accumulator form tripped the self-hosted
/// checker (`expected (List String), found (List A)`), and this needs no
/// list at all.
#[partial]
def dots_to_colons (s : String) : String := dots_to_colons_go s 0 ""

#[partial]
def dots_to_colons_go (s : String) (i : I64) (acc : String) : String :=
    if i < String.length s then
        match String.get s i {
            Option.some b =>
                if U8.beq b 46u8
                then dots_to_colons_go s (i + 1) (String.concat acc "::")
                else dots_to_colons_go s (i + 1) (String.concat acc (String.slice s i 1)),
            Option.none => acc,
        }
    else acc

/// A flattened qualified reference prints as the user WROTE it: module
/// half `::`-joined, not the dot-joined internal symbol spelling.
#[test]
def test_flattened_qualified_prints_source_spelling : Bool :=
    String.beq
        (name_ref_to_string (NameRef.nid (Identifier.id "std.process::process_id")))
        "std::process::process_id"

/// The NAME half keeps its dots -- `IO.println` is a dotted def name,
/// not a module path, and must not become `IO::println`.
#[test]
def test_flattened_qualified_keeps_dotted_name_half : Bool :=
    String.beq
        (name_ref_to_string (NameRef.nid (Identifier.id "std.io::IO.println")))
        "std::io::IO.println"

/// An ordinary dotted name has no `::` and passes through untouched.
#[test]
def test_plain_dotted_name_is_unchanged : Bool :=
    String.beq
        (name_ref_to_string (NameRef.nid (Identifier.id "List.cons")))
        "List.cons"

#[test]
def test_type_error_message_copy_required : Bool :=
    // The message must name the remedy, not just the count -- the
    // whole point of splitting this from `value_used_after_move`. The
    // EXPLICIT routes come first and `Copy` last: `Copy` is a standing
    // commitment every future two-use site on the type inherits, while
    // `Clone.clone` is a visible call at the site that needs it. Listing
    // the instance first would recommend the expensive, invisible one.
    let e : TypeError := TypeError.copy_required (Identifier.id "s") (Term.sort (SortLevel.concrete 1)) 3 in
    String.contains (type_error_message e) "`Clone.clone (Shared.of x)` gives a fresh owner"

#[test]
def test_type_error_message_value_used_after_move : Bool :=
    let e : TypeError := TypeError.value_used_after_move (Identifier.id "t") (Term.sort (SortLevel.concrete 1)) 2 in
    String.contains (type_error_message e) "it needs `Clone.clone` for an explicit fresh owner"

#[test]
def test_type_error_message_linear_unused : Bool :=
    let e : TypeError := TypeError.linear_unused (Identifier.id "h") (Term.sort (SortLevel.concrete 1)) in
    String.contains (type_error_message e) "never used"

#[test]
def test_type_error_message_borrowed_value_escapes : Bool :=
    let e : TypeError := TypeError.borrowed_value_escapes (Identifier.id "v") (Term.sort (SortLevel.concrete 1)) in
    String.contains (type_error_message e) "is a borrowed view from `Shared.get`"
        && String.contains (type_error_message e) "Clone.clone"
