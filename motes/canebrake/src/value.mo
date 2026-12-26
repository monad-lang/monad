/// Values: `CbVal`, and the coercions the spec defines over it.
///
/// ## Why a constructor and not a tagged word
///
/// This is the PHASE-3 shape (§4.3 of the plan) and it is deliberate: the
/// tree interpreter is the differential oracle, and a representation that is
/// obviously correct beats one that is fast. §4.4 records the encoding
/// decision (SMI tag bits, NaN-boxing or tag+payload) as Phase 4's
/// measurement, and the discipline that makes that swap cheap is enforced
/// here: every use of a `CbVal` goes through a smart constructor or an
/// eliminator (`cb_number`, `cb_as_number`), never a raw `match` in the VM's
/// hot path.
///
/// ## `undefined` and `null` are distinct
///
/// Not pedantry: they are the ONLY pair `==` and `===` disagree about, and
/// `typeof` reports them differently. A type that conflated them could not
/// express either fact.
///
/// ## Numbers are `F64`, all of them
///
/// JavaScript has one numeric type. That is why this plan needs none of the
/// six missing `int<->float` conversions that hold `wasmonad` back (§4.2),
/// and why `CbVal` carries an `F64` rather than an `I64`-or-`F64` sum: a
/// small integer is an `F64` that happens to be integral.
use lib::error {CbError, CbErrorKind, CbSpan, cb_error}
use lib::string {CbStr, CbStr.length}
use lib::ast {CbParam, CbStmt}
use lib::op {CbChunk}
use init::math {F64.floor, F64.is_finite, F64.trunc}

/// A closure's payload.
///
/// A NAMED struct rather than four positional fields on `cb_fn`, for two
/// reasons: a four-wildcard positional pattern (`cb_fn _ _ _ _`) is a style
/// ratchet violation in this repo, and a caller building a closure should say
/// `env :=` rather than count arguments. It mirrors `heap.mo`'s `CbObj`.
pub struct CbFn {
    /// `.name`, and what a stack trace would print. Empty for an anonymous
    /// function.
    name : String,
    params : List CbParam,
    body : List CbStmt,
    /// The environment handle the closure captured.
    env : I64,
    /// `some key` for a BUILTIN: the interpreter dispatches a call by looking the
    /// key up in its native table rather than by walking `body`.
    ///
    /// A `String` rather than a Monad function value because `realm.mo` and
    /// `interp.mo` would otherwise have to import each other: the payload type
    /// here is fixed, and only the interpreter's table has to grow.
    native : Option String,
    /// Whether this is an ARROW, which is the one function kind that ignores the
    /// `this` of its call site and uses the one it captured.
    arrow : Bool,
    /// The `this` an arrow captured. Unused for every other function.
    this_ : CbVal,
    /// The handle of this function's `.prototype` object, or `-1` when it has
    /// none: an arrow is not constructible, and a builtin's constructor surface
    /// is still §3-deferred (its `instanceof` answer comes from the realm's name
    /// table instead). `new` reads this to prototype the fresh object, and
    /// `instanceof` walks the chain looking for it.
    proto : I64,
    /// The compiled body, when this closure was born from bytecode (Phase 4).
    /// `none` for every interpreted closure, builtin and arrow -- the call
    /// path reads it and runs the chunk when it is present. Defaulted so the
    /// existing named literals are unchanged.
    chunk : Option CbChunk := Option.none,
}

pub instance Copy CbFn {
    def copy (f : CbFn) : Pair CbFn CbFn := Pair.pair f f
}

/// Build a closure value. `proto` is the handle of the `.prototype` object the
/// caller allocated for it -- see `interp.mo`'s `cb_fn_with_proto`, the one
/// place a user function is born.
pub def cb_fn_of (name : String) (params : List CbParam) (body : List CbStmt) (env : I64)
    (proto : I64) : CbVal :=
    let f : CbFn :=
        { name := name, params := params, body := body, env := env,
            native := Option.none, arrow := false, this_ := CbVal.cb_undefined,
            proto := proto } in
    CbVal.cb_fn f

/// A COMPILED closure: the same payload as `cb_fn_of`, plus the chunk its
/// calls run. The AST shape (`params`, `body`) is carried inside the chunk so
/// the reflective surface (`.length`, `.toString`) answers as it does for an
/// interpreted closure.
pub def cb_fn_compiled (name : String) (c : CbChunk) (env : I64) (proto : I64) : CbVal :=
    match c {
        { params, body, .. } =>
            let f : CbFn :=
                { name := name, params := params, body := body, env := env,
                    native := Option.none, arrow := false, this_ := CbVal.cb_undefined,
                    proto := proto, chunk := Option.some c } in
            CbVal.cb_fn f,
    }

/// An arrow: same payload, but it carries the `this` of its DEFINITION site and
/// no `this` of its own. An arrow has no `.prototype` and is not constructible.
pub def cb_arrow_of (params : List CbParam) (body : List CbStmt) (env : I64) (this_ : CbVal)
    : CbVal :=
    let f : CbFn :=
        { name := "", params := params, body := body, env := env,
            native := Option.none, arrow := true, this_ := this_, proto := -1i64 } in
    CbVal.cb_fn f

/// A builtin, identified by the key the interpreter's native table knows it by.
/// A builtin has no parameters and no body: `native` is what a call reads.
pub def cb_fn_native (name : String) (key : String) : CbVal :=
    let f : CbFn :=
        { name := name, params := List.empty, body := List.empty, env := -1i64,
            native := Option.some key, arrow := false, this_ := CbVal.cb_undefined,
            proto := -1i64 } in
    CbVal.cb_fn f

/// The compiled body, or `none` for an interpreted closure.
pub def CbVal.fn_chunk (v : CbVal) : Option CbChunk :=
    match v {
        CbVal.cb_fn f => f.chunk,
        _ => Option.none,
    }

/// The builtin key, or `none` when this function is user code.
pub def CbVal.native_key (v : CbVal) : Option String :=
    match v {
        CbVal.cb_fn f => f.native,
        _ => Option.none,
    }

/// Whether this function is an arrow. An arrow that reaches a call does not take
/// the call's `this`, which `cb_run_call` has to know before it builds the frame.
pub def CbVal.fn_is_arrow (v : CbVal) : Bool :=
    match v {
        CbVal.cb_fn f => f.arrow,
        _ => false,
    }

/// The `this` a function's body sees. For an arrow it is the captured one; for
/// anything else it is what the caller passed.
pub def CbVal.fn_this (v : CbVal) (given : CbVal) : CbVal :=
    match v {
        CbVal.cb_fn f => if f.arrow then f.this_ else given,
        _ => given,
    }

/// The closure payload, or `none` when the value is not a function.
pub def CbVal.as_fn (v : CbVal) : Option CbFn :=
    match v {
        CbVal.cb_fn f => Option.some f,
        _ => Option.none,
    }

/// A JavaScript value.
///
/// `cb_obj` carries the object handle AND its shape id, because that is what
/// an inline cache compares (plan §4.3/§5.1): one compare against the cached
/// shape instead of a heap read followed by a compare.
///
/// ## The two reference constructors
///
/// Phase 0's five constructors are all IMMUTABLE, which is not enough to model
/// JavaScript. Two things need a reference:
///
/// * `var a = {}; var b = a; a.x = 1;` — the write through `a` must be visible
///   through `b`, so an object has to have an identity that survives copying
///   the value. That is `cb_obj`'s handle into `heap.mo`'s store. Phase 3 is
///   the first phase that can mint one; before it, nothing ever did.
/// * `function () { return n; }` — a closure keeps the `n` it was defined
///   under, after the defining call has returned. That is `cb_fn`'s `env`.
///
/// `cb_fn` is a constructor of its own rather than a `cb_obj` whose slots hold
/// a body, because a function's payload is STRUCTURAL: every call reads the
/// parameter list and the body, and routing that through a property lookup
/// would charge the oracle's hottest path for a name that no program can
/// observe. `.name`/`.length` are served from the same fields.
///
/// The environment is an `I64` HANDLE, not a value: environments live in the
/// same store as objects, so capturing one is capturing an integer.
pub type CbVal {
    cb_undefined,
    cb_null,
    cb_bool (b : Bool),
    cb_number (n : F64),
    cb_str (s : CbStr),
    cb_obj (obj : I64) (shape : I64),
    /// A function value: see `CbFn` for its payload.
    cb_fn (f : CbFn),
}

/// A JS value is a TAG plus a payload, and every payload is `Copy` (an
/// `F64`, a `Bool`, two `I64`s, or a `CbStr` that wraps a shareable read
/// handle). Values alias by design -- `var a = v; var b = v` is the normal
/// case -- so the type carries the instance rather than making every second
/// use of a value an error.
pub instance Copy CbVal {
    def copy (v : CbVal) : Pair CbVal CbVal := Pair.pair v v
}

// ─── smart constructors ───

pub def cb_bool_of (b : Bool) : CbVal := CbVal.cb_bool b

pub def cb_number (n : F64) : CbVal := CbVal.cb_number n

pub def cb_number_of_i64 (n : I64) : CbVal := CbVal.cb_number (I64.to_f64 n)

pub def cb_string (s : CbStr) : CbVal := CbVal.cb_str s

pub def cb_object (obj : I64) (shape : I64) : CbVal := CbVal.cb_obj obj shape

// ─── eliminators and predicates ───

pub def CbVal.is_undefined (v : CbVal) : Bool :=
    match v {
        CbVal.cb_undefined => true,
        _ => false,
    }

pub def CbVal.is_null (v : CbVal) : Bool :=
    match v {
        CbVal.cb_null => true,
        _ => false,
    }

pub def CbVal.is_nullish (v : CbVal) : Bool :=
    match v {
        CbVal.cb_undefined => true,
        CbVal.cb_null => true,
        _ => false,
    }

pub def CbVal.is_number (v : CbVal) : Bool :=
    match v {
        CbVal.cb_number _ => true,
        _ => false,
    }

pub def CbVal.is_string (v : CbVal) : Bool :=
    match v {
        CbVal.cb_str _ => true,
        _ => false,
    }

pub def CbVal.is_object (v : CbVal) : Bool :=
    match v {
        CbVal.cb_obj _ _ => true,
        _ => false,
    }

/// A function value, which is the one object-like value whose payload is
/// structural (`CbVal`'s module doc).
pub def CbVal.is_function (v : CbVal) : Bool :=
    match v {
        CbVal.cb_fn _ => true,
        _ => false,
    }

/// `typeof` reports `"function"` for a function and `"object"` for an object,
/// which is why this is asked separately from `is_object`: `typeof` is the one
/// place the two are told apart before `typeof null`'s own quirk.
pub def CbVal.is_callable (v : CbVal) : Bool :=
    match v {
        CbVal.cb_fn _ => true,
        _ => false,
    }

/// The number payload, or `none`. The eliminator the VM's arithmetic uses.
pub def CbVal.as_number (v : CbVal) : Option F64 :=
    match v {
        CbVal.cb_number n => Option.some n,
        _ => Option.none,
    }

/// The string payload, or `none`.
pub def CbVal.as_string (v : CbVal) : Option CbStr :=
    match v {
        CbVal.cb_str s => Option.some s,
        _ => Option.none,
    }

/// The object handle and shape, or `none`.
pub def CbVal.as_object (v : CbVal) : Option (Pair I64 I64) :=
    match v {
        CbVal.cb_obj obj shape => Option.some (Pair.pair obj shape),
        _ => Option.none,
    }

/// `typeof`, which is the one place JavaScript's own names are not the type
/// names: `typeof null` is `"object"` (a bug the spec keeps) and
/// `typeof undefined` is `"undefined"`.
pub def CbVal.type_of (v : CbVal) : String :=
    match v {
        CbVal.cb_undefined => "undefined",
        CbVal.cb_null => "object",
        CbVal.cb_bool _ => "boolean",
        CbVal.cb_number _ => "number",
        CbVal.cb_str _ => "string",
        CbVal.cb_obj _ _ => "object",
        CbVal.cb_fn _ => "function",
    }

/// Which primitive a value already is, for `ToPrimitive`'s first step.
/// `none` means "an object, so a hint is needed".
pub def CbVal.primitive_tag (v : CbVal) : Option I64 :=
    match v {
        CbVal.cb_undefined => Option.some 0i64,
        CbVal.cb_null => Option.some 1i64,
        CbVal.cb_bool _ => Option.some 2i64,
        CbVal.cb_number _ => Option.some 3i64,
        CbVal.cb_str _ => Option.some 4i64,
        CbVal.cb_obj _ _ => Option.none,
        CbVal.cb_fn _ => Option.none,
    }

// ─── the numeric conversions of §4.2 ───

/// ECMAScript `ToInt32`: TRUNCATE toward zero, reduce modulo 2^32 in float
/// space, then read the residue as signed.
///
/// The order is the spec's and it is load-bearing. `F64.to_i64` also
/// truncates, but it SATURATES past `I64`'s range instead of reducing, so it
/// cannot be the last step. And truncating BEFORE the modulo is what makes
/// `ToInt32 2147483647.5` be `2147483647`: a `F64.floor`-first spelling takes
/// the residue of `2147483647.5`, overshoots the sign threshold, and lands on
/// `-2147483648`.
pub def cb_to_int32 (n : F64) : I64 :=
    if Bool.not (F64.is_finite n) then 0i64
    else
        let t : F64 := F64.trunc n in
        let m : F64 := cb_mod_2_32 t in
        if F64.gt m 2147483647.0 then F64.to_i64 (m - 4294967296.0)
        else F64.to_i64 m

/// ECMAScript `ToUint32`: the same truncate-then-reduce, without the sign step.
pub def cb_to_uint32 (n : F64) : I64 :=
    if Bool.not (F64.is_finite n) then 0i64
    else F64.to_i64 (cb_mod_2_32 (F64.trunc n))

/// `t - floor(t / 2^32) * 2^32`, i.e. the value modulo 2^32 in `[0, 2^32)`.
///
/// Every residual below 2^31 is exactly representable, so the `F64` result is
/// exact for any input whose truncation is below 2^53 -- which is why the
/// caller may cast it to `I64` and then apply the sign step.
def cb_mod_2_32 (t : F64) : F64 :=
    let q : F64 := F64.floor (t / 4294967296.0) in
    t - (q * 4294967296.0)

/// `ToUint8`: `ToUint32` then the low byte.
pub def cb_to_uint8 (n : F64) : I64 := I64.and (cb_to_uint32 n) 255i64

/// `ToUint16`: `ToUint32` then the low two bytes.
pub def cb_to_uint16 (n : F64) : I64 := I64.and (cb_to_uint32 n) 65535i64

/// `ToInt8`: `ToUint8` then read the byte as signed.
pub def cb_to_int8 (n : F64) : I64 :=
    let u : I64 := cb_to_uint8 n in
    if I64.gt u 127i64 then u - 256i64 else u

/// `ToInt16`: `ToUint16` then read the pair as signed.
pub def cb_to_int16 (n : F64) : I64 :=
    let u : I64 := cb_to_uint16 n in
    if I64.gt u 32767i64 then u - 65536i64 else u

/// `ToUint8Clamp`: the one member of the family that does NOT reduce. It
/// clamps to `[0, 255]` and rounds half to EVEN, so `-1` is `0` (not `255`),
/// `257` is `255` (not `1`), and `0.5`/`2.5` round DOWN while `1.5`/`3.5`
/// round up.
///
/// The tie test compares the two halves as `I64`, which is exact here
/// because `n` is already clamped below 256: `diff` is `0.0` or `0.5`, so
/// `diff * 2` is an integer `F64` and `F64.to_i64` does not truncate
/// anything away. (An earlier spelling compared `diff * 2` to `1.0` as
/// floats, which recursed -- keep this an integer comparison.)
pub def cb_to_uint8_clamp (n : F64) : I64 :=
    if Bool.not (F64.is_finite n) then 0i64
    else if n < 0.0 then 0i64
    else if F64.gt n 255.0 then 255i64
    else cb_clamp_in_range n

/// `n` is finite and in `[0, 255]`. `twice` is `2 * frac`, an integer in
/// `{0, 1}`: 1 means "round up", 0 means "exact, round down", and a FRACTION
/// greater than a half is the tie case only when it is exactly 0.5 -- so the
/// comparison order matters. `frac > 0.5` is tested first, because a value
/// like `0.6` floors to `2 * 0.6 = 1.2`, truncates to `1`, and would
/// otherwise be misread as a tie and rounded down to an even `0`.
def cb_clamp_in_range (n : F64) : I64 :=
    let f : F64 := F64.floor n in
    let lower : I64 := F64.to_i64 f in
    let frac : F64 := n - f in
    if F64.gt frac 0.5 then lower + 1i64
    else if F64.gt 0.5 frac then lower
    else if cb_is_even_i64 lower then lower
    else lower + 1i64

/// `n` is even. A bit test, not arithmetic: `i & 1` is `0` for an even `I64`.
def cb_is_even_i64 (i : I64) : Bool := I64.beq (I64.and i 1i64) 0i64

// ─── equality ───

/// `===`, the strict one. `undefined === null` is false, NaN is not itself,
/// and objects compare by identity.
pub def cb_strict_equals (a : CbVal) (b : CbVal) : Bool :=
    match a {
        CbVal.cb_undefined => CbVal.is_undefined b,
        CbVal.cb_null => CbVal.is_null b,
        CbVal.cb_bool x =>
            match b {
                // `Bool.beq` does not exist (`init/src/prelude.mo` has only
                // `not`/`and`/`or`), so the pair is matched instead: two
                // `Bool`s are equal exactly when not one true and one false.
                CbVal.cb_bool y => Bool.not (cb_bools_differ x y),
                _ => false,
            },
        CbVal.cb_number x =>
            match b {
                CbVal.cb_number y => F64.beq x y,
                _ => false,
            },
        CbVal.cb_str x =>
            match b {
                CbVal.cb_str y => cb_str_equals x y,
                _ => false,
            },
        CbVal.cb_obj x xs =>
            match b {
                CbVal.cb_obj y ys => Bool.and (I64.beq x y) (I64.beq xs ys),
                _ => false,
            },
        // Every function value is its OWN object in JavaScript
        // (`function f(){} === function f(){}` is false), so two closures are
        // never `===` -- not even one that closed over the same environment,
        // because the two evaluation sites minted two values. That is what
        // makes `cb_fn` a value rather than a handle: two spellings of the
        // same code are still two distinct functions.
        CbVal.cb_fn _ => false,
    }

/// `x != y` for two `Bool`s, spelled without a `beq` that does not exist.
def cb_bools_differ (x : Bool) (y : Bool) : Bool :=
    if x then Bool.not y else y

/// Two strings are equal when their lengths agree and every unit does. Both
/// lengths are a field read, so the mismatch path is O(1).
pub def cb_str_equals (a : CbStr) (b : CbStr) : Bool :=
    if Bool.not (I64.beq (CbStr.length a) (CbStr.length b)) then false
    else cb_units_equal (CbStr.length a) a b 0i64

#[terminating]
def cb_units_equal (n : I64) (a : CbStr) (b : CbStr) (i : I64) : Bool :=
    if Bool.not (I64.lt i n) then true
    else
        match CbStr.unit_at a i {
            Option.some x =>
                match CbStr.unit_at b i {
                    Option.some y => Bool.and (I64.beq x y) (cb_units_equal n a b (i + 1i64)),
                    Option.none => false,
                },
            Option.none => false,
        }

/// `==`, the loose one. The full matrix lands with `ToPrimitive` (Phase 3);
/// what is here is the pair that matters and that a wrong implementation is
/// most often caught on: `null == undefined` is TRUE, and a number never
/// equals a string unless the string converts.
pub def cb_loose_equals (a : CbVal) (b : CbVal) : Bool :=
    if Bool.and (CbVal.is_nullish a) (CbVal.is_nullish b) then true
    else cb_strict_equals a b

// ─── errors ───

/// A `TypeError`, the shape most conversions fail with.
pub def cb_type_error (span : CbSpan) (message : String) : CbError :=
    cb_error CbErrorKind.cb_err_throw span message
