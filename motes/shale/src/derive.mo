/// `JsonSchema!` -- type reflection into a `Shale.Schema`, behind the `derive`
/// feature (`motes/shale/mote.toml`).
///
/// THE CALL SPELLING IS `JsonSchema! (T)` -- PARENTHESIZED, and the macro NAME
/// must be IMPORTED (`use shale::derive {JsonSchema}`). Three measured facts
/// behind that, none of them guessable from the `derive_copy! Point` corpus:
///
///   * a `defmacro` name is not visible through `use shale::derive {}`; the
///     brace list has to name it, or the call fails `is not imported`;
///   * `macro_call_decl_arg_alt` (`lang/src/parser.mo`) tries `variable`
///     before `paren_expr`, so a BARE argument never parses -- `Name! T`
///     silently consumes nothing and the surrounding decl parse errors;
///   * the same ordering makes `Name! {T}` fail too (it is not `paren_expr`).
///
/// The argument is also passed ON to `reflect_type_info!`, which requires a
/// plain name, so the spelling stays a bare identifier inside parens.
///
/// THE GENERATED BODY ALSO CANNOT NAME A QUALIFIED GLOBAL, and works around it
/// the way `motes/serde` does: for a generated def, a call to a TYPE's method
/// is rejected (`unknown variable 'shale::schema::Shale.mk_field'`). So the
/// def DOES NOT NAME ITS TYPE and calls a CLASS rather than a module function --
/// `Openapi.Schema`-style qualified paths are fine as a declared RETURN TYPE,
/// and a class call with `Shale.Field`/`Shale.Schema` parameters solves
/// `Shale.Build` from its arguments. `schema_class`/`schema_typ` below carry
/// the two spellings that were measured to work.
///
/// WHAT IT GENERATES, for `struct PageRequest { ... }`:
///
///     instance JsonSchema PageRequest { def json_schema := ... }
///     pub def PageRequest.json_schema : Shale.Schema := ...
///
/// BOTH, because each name serves a reader the other cannot. The INSTANCE is
/// the only spelling a GENERIC caller can reach (`Shale.schema_of`), and the
/// DOTTED DEF is the one a consumer writes (`PageRequest.json_schema`) -- the
/// method alone needs a type application the language cannot write, and the def
/// alone has no dictionary entry, so it could never be passed on. The dotted
/// def's head `PageRequest` is a top-level definition because the reflection has
/// registered the struct's constructor; both bodies are the same `Expr`.
///
/// SCHEMA SHAPE. A struct becomes an object schema: every field is a property,
/// and `required` names the fields that are neither `Option X` nor
/// `:=`-defaulted -- the two spellings a decoder accepts a missing key for. A
/// type with several constructors becomes `oneOf` over its constructors, each
/// an object discriminated by a `type` property constrained to the
/// constructor's name.
///
/// THE GENERATED CODE NAMES THE TYPE PATH, never a bare imported global:
/// `Shale.Schema.s_object`, not `s_object`. That keeps the expansion
/// independent of what the deriving file imported -- the half of
/// `cli/mote.toml`'s gated-`use` caveat a macro MUST honour, since a consumer
/// that names neither `shale` nor `shale::schema` still expands.
///
/// TWO SEGMENTS, NOT THREE. `shale::schema::Shale.s_object` (the mote-qualified
/// path, which resolves fine as a RETURN TYPE above) is UNBOUND inside a
/// generated def: the bootstrap host resolves a constructor reference through
/// the meta-eval capture, and a mote-qualified spelling is not in it. Measured
/// on `1a615b74`: three `unbound variable shale::schema::Shale.s_object` in
/// each generated `json_schema`, and `Shale.Schema.s_object` clean. The
/// self-hosted compiler accepts both, so only the host's run of
/// `scripts/check-corpus.sh` sees the difference.
use init::meta {TypeInfo, CtorInfo, FieldInfo, Expr, MetaDecl, MetaParam}
use json::json {Json}

open TypeInfo {type_info, type_info_params}
open CtorInfo {ctor_info}
open FieldInfo {field_info}
open Expr {e_str, e_app, e_var, e_ctor, e_bool}
open MetaDecl {d_def, d_instance, d_error}
open MetaParam {meta_param}

/// The class every derived instance implements. QUALIFIED in the `d_instance`
/// (a class name is resolved as a path there) and used for the generated def's
/// RETURN TYPE, which is the one place a qualified path was measured to work.
def schema_class : String := "shale::schema::Shale.JsonSchema"

def schema_typ : Expr := e_var "Shale.Schema"

// ─── Expr construction ──────────────────────────────────────────────────

/// A BARE global reference. Qualified spellings do not resolve inside a
/// generated def (`unknown variable 'a::b::c'`, measured), so every function
/// the body calls is a class method (BARE, as `motes/serde`'s `derive.mo`
/// requires) and every CONSTRUCTOR is resolved by the elaborator, not here.
def sq (q : String) : Expr := e_ctor q List.empty

/// `shale::schema::Shale.mk_field "<name>" <schema> <required>`.
def field_expr (name : String) (schema : Expr) (required : Bool) : Expr :=
    e_app (e_app (e_app (sq "Shale.mk_field") (e_str name)) schema) (e_bool required)

/// A `List Expr` as an `Expr`: `List.empty`, or nested `List.cons`. `Expr` has
/// no list-literal node, and an `e_ctor` name is RESOLVED (`std/src/derive.mo`'s
/// note), so the constructors are qualified.
#[partial]
def list_expr (items : List Expr) : Expr :=
    match items {
        List.empty => e_ctor "List.empty" List.empty,
        List.cons hd tl =>
            e_ctor "List.cons" (List.cons hd (List.cons (list_expr tl) List.empty)),
    }

/// The head name of a type `Expr`, read through the application spine:
/// `List String` -> `Some "List"`, `Foo` -> `Some "Foo"`.
#[terminating]
def type_head (e : Expr) : Option String :=
    match e {
        Expr.e_var name => Option.some name,
        Expr.e_app f _ => type_head f,
        _ => Option.none,
    }

/// The argument of a one-application type `Expr` (`List X` -> `X`).
def type_arg (e : Expr) : Option Expr :=
    match e {
        Expr.e_app _ a => Option.some a,
        _ => Option.none,
    }

def is_head (e : Expr) (name : String) : Bool :=
    match type_head e {
        Option.some n => String.beq n name,
        Option.none => Bool.false,
    }

/// The `Expr` for one field's declared type.
///
/// A name this walk cannot settle yields the EMPTY schema (`s_any`), which
/// admits every value. That is the safe direction: a derived schema is what a
/// client and a docs page read, and one STRICTER than the decoder would reject
/// requests the program accepts.
#[terminating]
def schema_of_type (e : Expr) : Expr :=
    match type_arg e {
        Option.some inner =>
            if is_head e "List" then e_app (sq "Shale.Schema.s_array") (schema_of_type inner)
            else if is_head e "Option" then e_app (sq "Shale.Schema.s_nullable") (schema_of_type inner)
            else primitive_expr e,
        Option.none => primitive_expr e,
    }

def primitive_expr (e : Expr) : Expr :=
    match type_head e {
        Option.some n =>
            // Six comparisons over one `String`, which is `Copy`, so the reads
            // need no shared handle.
            if String.beq n "String" then sq "Shale.Schema.s_string"
            else if String.beq n "I64" then sq "Shale.Schema.s_integer"
            else if String.beq n "U8" then sq "Shale.Schema.s_integer"
            else if String.beq n "F64" then sq "Shale.Schema.s_number"
            else if String.beq n "Bool" then sq "Shale.Schema.s_boolean"
            else sq "Shale.Schema.s_any",
        Option.none => sq "Shale.Schema.s_any",
    }

/// Optional when the field's type IS `Option X`, or when it declares a
/// `:=` default (`FieldInfo.default`, filled from the struct's own defaults).
def field_optional (f : FieldInfo) : Bool :=
    match f {
        field_info _ typ _ default =>
            match default {
                Option.some _ => Bool.true,
                Option.none => is_head typ "Option",
            },
    }

def field_exprs (fields : List FieldInfo) : List Expr :=
    match fields {
        List.empty => List.empty,
        List.cons f rest =>
            match f {
                field_info name typ _ _ =>
                    List.cons (field_expr name (schema_of_type typ) (Bool.not (field_optional f))) (field_exprs rest),
            },
    }

// ─── One constructor -> one object schema ───────────────────────────────

/// The object schema for one constructor. A discriminated constructor (one of
/// several) also constrains a `type` property to the constructor's name, which
/// is what tells the alternatives apart inside `oneOf`.
def ctor_object_expr (name : String) (fields : List FieldInfo) (discriminated : Bool) : Expr :=
    if discriminated
    then e_app (sq "Shale.Schema.s_object") (list_expr (tag_field_exprs name fields))
    else e_app (sq "Shale.Schema.s_object") (list_expr (field_exprs fields))

/// The discriminant FIRST, then the constructor's own fields: `type` names the
/// alternative inside `oneOf`.
def tag_field_exprs (name : String) (fields : List FieldInfo) : List Expr :=
    List.cons
        (field_expr "type" (e_app (sq "Shale.Schema.s_const") (e_str name)) Bool.true)
        (field_exprs fields)

def ctor_exprs (ctors : List CtorInfo) : List Expr :=
    match ctors {
        List.empty => List.empty,
        List.cons c rest =>
            match c {
                ctor_info name fields =>
                    List.cons (ctor_object_expr name fields Bool.true) (ctor_exprs rest),
            }
    }

/// The schema `Expr` for one type: the constructor's object for a struct, a
/// `oneOf` for a sum, and `s_any` for a type with NO constructor (an opaque
/// native-backed type, whose representation the reflection cannot see).
def type_schema_expr (ctors : List CtorInfo) : Expr :=
    let cs := ctors in
    match cs {
        List.empty => sq "Shale.Schema.s_any",
        List.cons c rest =>
            match c {
                ctor_info name fields =>
                    match rest {
                        List.empty => ctor_object_expr name fields Bool.false,
                        List.cons _ _ =>
                            e_app (sq "Shale.Schema.s_one_of") (list_expr (ctor_exprs cs)),
                    },
            },
    }

// ─── TypeInfo accessors ─────────────────────────────────────────────────

def type_name_of (info : TypeInfo) : String :=
    match info {
        type_info name _ => name,
        type_info_params name _ _ => name,
    }

def ctors_of (info : TypeInfo) : List CtorInfo :=
    match info {
        type_info _ ctors => ctors,
        type_info_params _ _ ctors => ctors,
    }

def params_of (info : TypeInfo) : List String :=
    match info {
        type_info _ _ => List.empty,
        type_info_params _ params _ => params,
    }

// ─── The meta function and the macro ───────────────────────────────────

/// The declarations `reflect_type_info!` splices in -- see this file's header
/// for why both a dotted def and an instance.
///
/// A GENERIC type is rejected rather than half-described: its fields name type
/// parameters, and a schema built from `T` alone would claim every value of
/// such a field is admitted. `d_error` is the only reject channel a meta
/// function has (`init/src/meta.mo`'s note), and it fails at EXPANSION time,
/// where the caller can see it.
pub def derive_json_schema_meta (info : TypeInfo) : List MetaDecl :=
    // ONE destructure instead of three projections: `TypeInfo` carries no
    // `Copy` instance (`init/src/meta.mo` leaves it hand-written, with the
    // reason), and the meta evaluator cannot lower the `Shared` read path
    // (`View.clone` reaches a private native), so the fields are bound once
    // here and threaded into the helper below.
    match info {
        type_info name ctors => derive_json_schema_parts name List.empty ctors,
        type_info_params name params ctors => derive_json_schema_parts name params ctors,
    }

def derive_json_schema_parts (name : String) (params : List String) (ctors : List CtorInfo) : List MetaDecl :=
    let body : Expr := type_schema_expr ctors in
    match params {
        List.empty =>
            let method : MetaDecl :=
                d_def "json_schema" (List.empty : List MetaParam) schema_typ body in
            [
                d_instance schema_class (e_var name) (List.cons method List.empty),
                d_def (String.concat name ".json_schema") (List.empty : List MetaParam) schema_typ body
            ],
        List.cons _ _ =>
            [d_error (String.concat "`JsonSchema!`: `"
                (String.concat name "` has type parameters -- a schema for a generic type would have to describe the parameter as `true`, so derive it for a concrete type instead"))],
    }

/// `JsonSchema! Point` in a deriving file.
defmacro JsonSchema T := decls {
    reflect_type_info! T derive_json_schema_meta
}
