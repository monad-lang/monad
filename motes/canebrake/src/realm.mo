/// The realm: prototypes, the global object, and property access.
///
/// ## What a realm is, and why it is built in one place
///
/// §7's `CbRealm` is "globals + heap + shapes + IC table". Phase 3 needs the first
/// two: a fresh store with §3's prototype graph wired up (`Object.prototype`,
/// `Array.prototype`, `Function.prototype`, `String.prototype`,
/// `Number.prototype`, `Error.prototype` and four error subclasses), plus the
/// global bindings a page's feature detection reads.
///
/// Building it in a def rather than inside the interpreter matters for the
/// oracle: the whole realm is a VALUE, so a test can build one and inspect it, and
/// two runs of the same source produce the same handles because the order of
/// `cb_heap_object` calls is fixed here.
///
/// ## Objects have no hidden class yet
///
/// Every `CbVal.cb_obj` carries a shape id and this file always passes `0`
/// (`heap.mo`'s argument: Phase 4 interns them). Property lookup walks the
/// prototype chain (`cb_get_prop`); a shape-based fast path is Phase 4's, and the
/// tree interpreter must not have one, because it is what that path is graded
/// against (§8.1 law J8).
///
/// ## An array is an object with a `length`
///
/// Phase 5 gives `Array` element-kind hints. Phase 3 does not: `[1, 2]` is an
/// ordinary object with keys `"0"`, `"1"` and a `length`, so `a.length`, `a[0]`
/// and `a.length = 0` go through the same machinery every other object uses. Slow
/// and obviously right is the point of the oracle.
///
/// ## Why the prototypes are allocated in one call
///
/// A chain of `match cb_heap_object … { Pair.pair id s1 => … }` needs one def per
/// allocation, because a `match`-arm binder is affine even for `I64` and the id is
/// used as a struct field AND as a parent. `cb_alloc_all` sidesteps that: it
/// allocates the whole block with one parent and answers the ids as a LIST, which
/// one def then indexes. The ids are read through `cb_nth`, so no id is a binder.
use std::list {List.intercalate}
use lib::value {
    CbVal, cb_number, cb_number_of_i64, cb_string, cb_object, cb_fn_native,
    CbVal.is_undefined, CbVal.is_callable, CbVal.as_object,
}
use lib::string {CbStr, cb_str_new, cb_str_empty, cb_units_of_text, cb_text_of_units}
use lib::heap {
    CbStore, CbCell, CbObj, cb_store_empty, cb_heap_object, cb_heap_put, cb_own,
    cb_store_parent, cb_heap_env, cb_env_bind, cb_env_declare,
}
use lib::coerce {cb_number_to_text, cb_to_string_prim}

/// The realm: the store and the handles the interpreter needs by name.
pub struct CbRealm {
    store : CbStore,
    /// The global environment, whose `parent` is `-1`: an unresolved name walks to
    /// the end rather than looping.
    global : I64,
    obj_proto : I64,
    arr_proto : I64,
    fn_proto : I64,
    str_proto : I64,
    num_proto : I64,
    err_proto : I64,
    err_type_proto : I64,
    err_range_proto : I64,
    err_syntax_proto : I64,
    err_ref_proto : I64,
}

pub instance Copy CbRealm {
    def copy (r : CbRealm) : Pair CbRealm CbRealm := Pair.pair r r
}

pub def CbRealm.store (r : CbRealm) : CbStore := r.store

pub def CbRealm.global (r : CbRealm) : I64 := r.global

pub def CbRealm.obj_proto (r : CbRealm) : I64 := r.obj_proto

pub def CbRealm.arr_proto (r : CbRealm) : I64 := r.arr_proto

pub def CbRealm.str_proto (r : CbRealm) : I64 := r.str_proto

pub def CbRealm.num_proto (r : CbRealm) : I64 := r.num_proto

/// The Function prototype. Read when a FUNCTION value's property is not its own: `call`
/// and `toString` live here, not on each closure.
pub def CbRealm.fn_proto (r : CbRealm) : I64 := r.fn_proto

pub def CbRealm.err_proto (r : CbRealm) : I64 := r.err_proto

/// The prototype a fresh error of `kind` gets: `1` TypeError, `2` RangeError, `3`
/// SyntaxError, `4` ReferenceError, anything else `Error`.
pub def CbRealm.error_proto (r : CbRealm) (kind : I64) : I64 :=
    if I64.beq kind 1i64 then r.err_type_proto
    else if I64.beq kind 2i64 then r.err_range_proto
    else if I64.beq kind 3i64 then r.err_syntax_proto
    else if I64.beq kind 4i64 then r.err_ref_proto
    else r.err_proto

/// Replace the store, which the interpreter does after every mutation.
pub def CbRealm.with_store (r : CbRealm) (s : CbStore) : CbRealm :=
    let n : CbRealm :=
        { store := s, global := r.global, obj_proto := r.obj_proto,
            arr_proto := r.arr_proto, fn_proto := r.fn_proto, str_proto := r.str_proto,
            num_proto := r.num_proto, err_proto := r.err_proto,
            err_type_proto := r.err_type_proto, err_range_proto := r.err_range_proto,
            err_syntax_proto := r.err_syntax_proto, err_ref_proto := r.err_ref_proto } in
    n

// ─── the realm, built in a fixed order ───

/// Build the realm.
///
/// The order is part of the realm's identity: `Object.prototype` is handle `0`,
/// then the nine prototypes below it in `CbProtoIds`' field order. Nothing
/// compares handles across realms, so the order only has to be FIXED.
pub def cb_realm_new : CbRealm :=
    cb_realm_root (cb_heap_object cb_store_empty (-1i64))

/// The one `match`: split the root prototype off, then let PARAMETER-taking defs
/// do the rest (a parameter may be named many times; an arm binder may not, which
/// is `parse.mo`'s trap 4 and the reason this def exists at all).
def cb_realm_root (root : Pair I64 CbStore) : CbRealm :=
    match root {
        Pair.pair obj_id s0 => cb_realm_block obj_id s0,
    }

def cb_realm_block (obj_id : I64) (s0 : CbStore) : CbRealm :=
    match cb_alloc_all s0 obj_id 11i64 {
        Pair.pair ids s1 => cb_realm_with obj_id (cb_ids_of ids) s1,
    }

/// The child objects' handles, by NAME.
///
/// A struct rather than a `List I64` because a list cannot be shared: `List` has no
/// `Copy` instance (`init/src/copy.mo` explains why, and this mote does not add
/// one), so a def that wanted three of these handles would either thread the list
/// through a chain of `..._at` defs or trip the affine checker. A struct with a
/// `Copy` instance is read a field at a time, which is one use each.
///
/// The last two members are not prototypes: they are `console` and `Math`, which
/// are allocated with the block because the block is the one place an id is minted
/// without a `match` arm binder to work around.
struct CbProtoIds {
    arr : I64,
    fnp : I64,
    str : I64,
    num : I64,
    err : I64,
    terr : I64,
    rerr : I64,
    serr : I64,
    referr : I64,
    console : I64,
    math : I64,
}

instance Copy CbProtoIds {
    def copy (p : CbProtoIds) : Pair CbProtoIds CbProtoIds := Pair.pair p p
}

def cb_ids_of (ids : List I64) : CbProtoIds :=
    // ONE handle for all eleven reads: `Shared.of` moves its argument, so the list is
    // wrapped once here rather than at each `cb_nth` call.
    let shared : Shared (List I64) := Shared.of ids in
    let p : CbProtoIds :=
        { arr := cb_nth shared 0i64, fnp := cb_nth shared 1i64,
            str := cb_nth shared 2i64, num := cb_nth shared 3i64,
            err := cb_nth shared 4i64, terr := cb_nth shared 5i64,
            rerr := cb_nth shared 6i64, serr := cb_nth shared 7i64,
            referr := cb_nth shared 8i64, console := cb_nth shared 9i64,
            math := cb_nth shared 10i64 } in
    p

/// Allocate `n` objects, each with `parent`, answering the ids in order.
#[terminating]
def cb_alloc_all (s : CbStore) (parent : I64) (n : I64) : Pair (List I64) CbStore :=
    cb_alloc_go s parent n List.empty

#[terminating]
def cb_alloc_go (s : CbStore) (parent : I64) (n : I64) (acc : List I64)
    : Pair (List I64) CbStore :=
    if Bool.not (I64.gt n 0i64) then Pair.pair (List.reverse acc) s
    else
        match cb_heap_object s parent {
            Pair.pair id s1 => cb_alloc_go s1 parent (n - 1i64) (List.cons id acc),
        }

/// The `i`th id, or `-1`. The list arrives SHARED because a call site reads eleven
/// of these and `List` has no `Copy` instance: the caller wraps it once with `Shared.of`
/// and every read goes through `Shared.read_with` -- "inspect a value you are not consuming"
/// (AGENTS.md's affine quick reference). Ids are read only while the realm is built, so
/// the linear scan inside is not on a hot path.
#[terminating]
def cb_nth (ids : Shared (List I64)) (i : I64) : I64 :=
    Shared.read_with (fn list => cb_nth_go list i) ids

#[terminating]
def cb_nth_go (ids : List I64) (i : I64) : I64 :=
    match ids {
        List.empty => -1i64,
        List.cons x rest => if I64.beq i 0i64 then x else cb_nth_go rest (i - 1i64),
    }

/// The global environment, then the bindings on it, then the prototype methods.
///
/// Every global is a property of the global ENVIRONMENT, which is an object, so
/// `var x` at top level and `globalThis.x` are one slot: that is what makes
/// `this.x === x` true in a sloppy script.
def cb_realm_with (obj_id : I64) (ids : CbProtoIds) (s1 : CbStore) : CbRealm :=
    match cb_heap_env s1 (-1i64) {
        Pair.pair g s2 => cb_realm_bind obj_id ids g s2,
    }

def cb_realm_bind (obj_id : I64) (ids : CbProtoIds) (g : I64) (s2 : CbStore) : CbRealm :=
    let s3 : CbStore := cb_env_bind s2 g "undefined" CbVal.cb_undefined in
    let s4 : CbStore := cb_env_bind s3 g "NaN" (cb_number F64.nan) in
    let s5 : CbStore := cb_env_bind s4 g "Infinity" (cb_number F64.infinity) in
    let s6 : CbStore := cb_env_bind s5 g "globalThis" (cb_object g 0i64) in
    let s7 : CbStore := cb_env_bind s6 g "Object" (cb_builtin "Object" "Object") in
    let s8 : CbStore := cb_env_bind s7 g "Array" (cb_builtin "Array" "Array") in
    let s9 : CbStore := cb_env_bind s8 g "Function" (cb_builtin "Function" "Function") in
    let s10 : CbStore := cb_env_bind s9 g "String" (cb_builtin "String" "String") in
    let s11 : CbStore := cb_env_bind s10 g "Number" (cb_builtin "Number" "Number") in
    let s12 : CbStore := cb_env_bind s11 g "Boolean" (cb_builtin "Boolean" "Boolean") in
    let s13 : CbStore := cb_env_bind s12 g "Error" (cb_builtin "Error" "Error") in
    let s14 : CbStore := cb_env_bind s13 g "TypeError" (cb_builtin "TypeError" "TypeError") in
    let s15 : CbStore := cb_env_bind s14 g "RangeError" (cb_builtin "RangeError" "RangeError") in
    let s16 : CbStore :=
        cb_env_bind s15 g "SyntaxError" (cb_builtin "SyntaxError" "SyntaxError") in
    let s17 : CbStore :=
        cb_env_bind s16 g "ReferenceError" (cb_builtin "ReferenceError" "ReferenceError") in
    let s18 : CbStore := cb_console_fill ids.console s17 in
    let s19 : CbStore := cb_math_fill ids.math s18 in
    let s20 : CbStore := cb_env_bind s19 g "console" (cb_object ids.console 0i64) in
    let s21 : CbStore := cb_env_bind s20 g "Math" (cb_object ids.math 0i64) in
    let s22 : CbStore := cb_env_bind s21 g "parseInt" (cb_builtin "parseInt" "parseInt") in
    let s23 : CbStore := cb_env_bind s22 g "isNaN" (cb_builtin "isNaN" "isNaN") in
    let s23b : CbStore := cb_env_bind s23 g "parseFloat" (cb_builtin "parseFloat" "parseFloat") in
    let s24 : CbStore := cb_proto_methods s23b obj_id ids in
    let realm : CbRealm :=
        { store := s24, global := g, obj_proto := obj_id, arr_proto := ids.arr,
            fn_proto := ids.fnp, str_proto := ids.str, num_proto := ids.num,
            err_proto := ids.err, err_type_proto := ids.terr,
            err_range_proto := ids.rerr, err_syntax_proto := ids.serr,
            err_ref_proto := ids.referr } in
    realm

/// A builtin, identified by the key `interp.mo`'s native table knows it by. A
/// constructor is a FUNCTION (so `typeof Object` is `"function"`, which is what a
/// feature test reads), not an object.
def cb_builtin (name : String) (key : String) : CbVal := cb_fn_native name key

/// `console`, whose `log` joins its arguments with a space.
def cb_console_fill (id : I64) (s : CbStore) : CbStore :=
    cb_heap_put s id "log" (cb_builtin "log" "console.log")

/// `Math`, whose members are builtins with no receiver. The numeric ones delegate
/// to `init::math`; `random` is absent on purpose, because a realm with no clock
/// and no input is what makes §7's harness deterministic.
def cb_math_fill (id : I64) (s : CbStore) : CbStore :=
    let s1 : CbStore := cb_heap_put s id "PI" (cb_number 3.141592653589793) in
    let s2 : CbStore := cb_heap_put s1 id "E" (cb_number 2.718281828459045) in
    let s3 : CbStore := cb_heap_put s2 id "floor" (cb_builtin "floor" "math.floor") in
    let s4 : CbStore := cb_heap_put s3 id "ceil" (cb_builtin "ceil" "math.ceil") in
    let s5 : CbStore := cb_heap_put s4 id "round" (cb_builtin "round" "math.round") in
    let s6 : CbStore := cb_heap_put s5 id "abs" (cb_builtin "abs" "math.abs") in
    let s7 : CbStore := cb_heap_put s6 id "max" (cb_builtin "max" "math.max") in
    let s8 : CbStore := cb_heap_put s7 id "min" (cb_builtin "min" "math.min") in
    let s9 : CbStore := cb_heap_put s8 id "pow" (cb_builtin "pow" "math.pow") in
    let s10 : CbStore := cb_heap_put s9 id "sqrt" (cb_builtin "sqrt" "math.sqrt") in
    let s11 : CbStore := cb_heap_put s10 id "trunc" (cb_builtin "trunc" "math.trunc") in
    let s12 : CbStore := cb_heap_put s11 id "sign" (cb_builtin "sign" "math.sign") in
    let s13 : CbStore := cb_heap_put s12 id "cbrt" (cb_builtin "cbrt" "math.cbrt") in
    cb_heap_put s13 id "hypot" (cb_builtin "hypot" "math.hypot")

// ─── the methods on the prototypes ───

/// Install each prototype's own methods. `toString`, `valueOf` and
/// `hasOwnProperty` go on the ROOT prototype because every object inherits them.
def cb_proto_methods (s : CbStore) (obj_id : I64) (ids : CbProtoIds) : CbStore :=
    let s1 : CbStore := cb_heap_put s obj_id "toString" (cb_builtin "toString" "object.toString") in
    let s2 : CbStore := cb_heap_put s1 obj_id "valueOf" (cb_builtin "valueOf" "object.valueOf") in
    let s3 : CbStore :=
        cb_heap_put s2 obj_id "hasOwnProperty" (cb_builtin "hasOwnProperty" "object.hasOwnProperty") in
    let s4a : CbStore := cb_heap_put s3 ids.arr "toString"
        (cb_builtin "toString" "array.toString") in
    let s4 : CbStore := cb_heap_put s4a ids.arr "push" (cb_builtin "push" "array.push") in
    let s5 : CbStore := cb_heap_put s4 ids.arr "pop" (cb_builtin "pop" "array.pop") in
    let s6 : CbStore := cb_heap_put s5 ids.arr "join" (cb_builtin "join" "array.join") in
    let s7 : CbStore := cb_heap_put s6 ids.arr "indexOf" (cb_builtin "indexOf" "array.indexOf") in
    let s8 : CbStore := cb_heap_put s7 ids.str "charAt" (cb_builtin "charAt" "string.charAt") in
    let s9 : CbStore := cb_heap_put s8 ids.str "slice" (cb_builtin "slice" "string.slice") in
    let s10 : CbStore := cb_heap_put s9 ids.str "indexOf" (cb_builtin "indexOf" "string.indexOf") in
    let s11 : CbStore := cb_heap_put s10 ids.str "toUpperCase"
        (cb_builtin "toUpperCase" "string.toUpperCase") in
    let s12 : CbStore := cb_heap_put s11 ids.str "toLowerCase"
        (cb_builtin "toLowerCase" "string.toLowerCase") in
    let s13 : CbStore := cb_heap_put s12 ids.num "toFixed" (cb_builtin "toFixed" "number.toFixed") in
    // `toString` on Number and Function: both are OWN methods in the spec, and without
    // them the lookup fell through to `Object.prototype.toString`, so `(255).toString(16)`
    // answered `[object Object]`.
    let s14 : CbStore := cb_heap_put s13 ids.num "toString"
        (cb_builtin "toString" "number.toString") in
    let s15 : CbStore := cb_heap_put s14 ids.fnp "toString"
        (cb_builtin "toString" "function.toString") in
    let s16 : CbStore := cb_heap_put s15 ids.arr "slice" (cb_builtin "slice" "array.slice") in
    let s17 : CbStore := cb_heap_put s16 ids.arr "includes" (cb_builtin "includes" "array.includes") in
    let s18 : CbStore := cb_heap_put s17 ids.str "includes" (cb_builtin "includes" "string.includes") in
    let s19 : CbStore := cb_heap_put s18 ids.str "startsWith"
        (cb_builtin "startsWith" "string.startsWith") in
    let s20 : CbStore := cb_heap_put s19 ids.str "endsWith"
        (cb_builtin "endsWith" "string.endsWith") in
    let s21 : CbStore := cb_heap_put s20 ids.str "trim" (cb_builtin "trim" "string.trim") in
    let s22 : CbStore := cb_heap_put s21 ids.str "charCodeAt"
        (cb_builtin "charCodeAt" "string.charCodeAt") in
    let s23 : CbStore := cb_heap_put s22 ids.str "split" (cb_builtin "split" "string.split") in
    let s24 : CbStore := cb_heap_put s23 ids.str "substring"
        (cb_builtin "substring" "string.substring") in
    let s25 : CbStore := cb_heap_put s24 ids.arr "concat" (cb_builtin "concat" "array.concat") in
    let s26 : CbStore := cb_heap_put s25 ids.arr "lastIndexOf"
        (cb_builtin "lastIndexOf" "array.lastIndexOf") in
    let s27 : CbStore := cb_heap_put s26 ids.arr "reverse" (cb_builtin "reverse" "array.reverse") in
    cb_error_names s27 ids

/// Each error prototype's `name`, and `message` on the base one. `instanceof`
/// reads the prototype chain, and a `catch` that prints `e.name` reads this.
def cb_error_names (s : CbStore) (ids : CbProtoIds) : CbStore :=
    let s1 : CbStore := cb_heap_put s ids.err "message" (cb_string cb_str_empty) in
    let s2 : CbStore := cb_heap_put s1 ids.err "name" (cb_text_val "Error") in
    let s3 : CbStore := cb_heap_put s2 ids.terr "name" (cb_text_val "TypeError") in
    let s4 : CbStore := cb_heap_put s3 ids.rerr "name" (cb_text_val "RangeError") in
    let s5 : CbStore := cb_heap_put s4 ids.serr "name" (cb_text_val "SyntaxError") in
    cb_heap_put s5 ids.referr "name" (cb_text_val "ReferenceError")

// ─── property access ───

/// The value of `obj.name`, walking the prototype chain.
///
/// `cb_undefined` for a name that is nowhere on the chain, which is what a READ
/// does. `null.x` throws, and that check belongs to the caller: it has the
/// receiver.
#[terminating]
pub def cb_get_prop (s : CbStore) (obj : I64) (name : String) : CbVal :=
    cb_get_prop_go s obj name 0i64

/// `depth` is a guard: a prototype cycle is a bug this engine must not hang on,
/// and a chain deeper than 64 is already pathological.
#[terminating]
def cb_get_prop_go (s : CbStore) (obj : I64) (name : String) (depth : I64) : CbVal :=
    if I64.gt depth 64i64 then CbVal.cb_undefined
    else
        match cb_own s obj name {
            Option.some c => cb_cell_value s c,
            Option.none => cb_get_prop_go s (cb_store_parent s obj) name (depth + 1i64),
        }

/// A cell seen as a value.
///
/// A TDZ slot reached through a PROPERTY answers `undefined`: TDZ is a binding
/// rule, and only the name path (`cb_lookup_cell`) can report it. A `cb_slot_obj`
/// answer is an environment object, which a program can only reach via
/// `globalThis`, so its handle is `-1` and its shape `0`.
def cb_cell_value (s : CbStore) (c : CbCell) : CbVal :=
    match c {
        CbCell.cb_slot_val v => v,
        CbCell.cb_slot_obj o => cb_object (-1i64) 0i64,
        CbCell.cb_slot_tdz => CbVal.cb_undefined,
    }

/// Does `obj` or its chain have `name`? An own property whose value IS
/// `undefined` still counts, which is why this asks the store rather than the
/// value.
pub def cb_has_prop (s : CbStore) (obj : I64) (name : String) : Bool :=
    cb_has_prop_go s obj name 0i64

#[terminating]
def cb_has_prop_go (s : CbStore) (obj : I64) (name : String) (depth : I64) : Bool :=
    if I64.lt obj 0i64 then false
    else if I64.gt depth 64i64 then false
    else
        match cb_own s obj name {
            Option.some c => true,
            Option.none => cb_has_prop_go s (cb_store_parent s obj) name (depth + 1i64),
        }

/// Set `obj.name`. Always an OWN write: assigning through an instance never
/// creates a property on its prototype.
pub def cb_set_prop (s : CbStore) (obj : I64) (name : String) (v : CbVal) : CbStore :=
    cb_heap_put s obj name v

// ─── arrays ───

/// An array: an ordinary object with `0..n-1` and a `length`.
pub def cb_array_from (s : CbStore) (items : List CbVal) (parent : I64) : Pair I64 CbStore :=
    match cb_heap_object s parent {
        Pair.pair id s1 => cb_array_fill items id s1 0i64,
    }

#[terminating]
def cb_array_fill (items : List CbVal) (id : I64) (s : CbStore) (i : I64) : Pair I64 CbStore :=
    match items {
        List.empty => Pair.pair id (cb_heap_put s id "length" (cb_number_of_i64 i)),
        List.cons v rest => cb_array_fill rest id (cb_heap_put s id (I64.to_string i) v) (i + 1i64),
    }

/// `length` as an integer, or `0` when it is not a number.
pub def cb_array_length (s : CbStore) (id : I64) : I64 :=
    match cb_get_prop s id "length" {
        CbVal.cb_number n => F64.to_i64 n,
        _ => 0i64,
    }

/// An array's `ToString`: its elements joined with `,`, where `null` and
/// `undefined` print as the EMPTY string (`[null, 1]` is `",1"`). That is the one
/// surprise in `Array.prototype.toString`, and it is why `+` on an array is not a
/// `JSON`-shaped rendering.
pub def cb_join_text (s : CbStore) (id : I64) : String :=
    cb_join_go (cb_array_items s id) List.empty

#[terminating]
def cb_join_go (items : List CbVal) (acc : List String) : String :=
    match items {
        List.empty => cb_join_finish acc,
        List.cons v rest => cb_join_go rest (List.cons (cb_join_item v) acc),
    }

def cb_join_finish (acc : List String) : String :=
    List.intercalate "," (List.reverse acc)

/// One element's `ToString`, where nullish is `""`.
pub def cb_join_item (v : CbVal) : String :=
    if CbVal.is_nullish v then "" else cb_to_string_prim v

/// The elements, in index order. A hole reads as `undefined`, which is what a
/// dense walk over a sparse array gives.
pub def cb_array_items (s : CbStore) (id : I64) : List CbVal :=
    cb_array_walk s id (cb_array_length s id) 0i64 List.empty

#[terminating]
def cb_array_walk (s : CbStore) (id : I64) (n : I64) (i : I64) (acc : List CbVal)
    : List CbVal :=
    if Bool.not (I64.lt i n) then List.reverse acc
    else cb_array_walk s id n (i + 1i64) (List.cons (cb_get_prop s id (I64.to_string i)) acc)

// ─── small helpers ───

/// A string from UTF-8 text, through the code-unit boundary: the one place text
/// enters a JS string.
pub def cb_units_str (text : String) : CbStr := cb_str_new (cb_units_of_text text)

/// A value from UTF-8 text.
pub def cb_text_val (text : String) : CbVal := cb_string (cb_units_str text)

/// A `CbStr`'s text, for a builtin that must build another string from it.
pub def cb_str_text (s : CbStr) : String := cb_text_of_units (CbStr.to_units s)
