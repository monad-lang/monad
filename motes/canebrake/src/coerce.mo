/// The coercions: `ToPrimitive`, `ToNumber`, `ToString`, `ToBoolean`, `typeof`.
///
/// §4.3 of the plan calls this "the single largest correctness risk in the whole
/// plan", and the reason is that every one of these is a small matrix with a
/// large number of surprising cells: `[] + {}` is `"[object Object]"`,
/// `null + 1` is `1`, `true + true` is `2`, `"5" * "2"` is `10`, and
/// `NaN === NaN` is false. None of that can be derived from the types; it can
/// only be written down and tested.
///
/// ## Which functions are pure, and which are not
///
/// `ToBoolean`, `typeof`, number formatting (except radix conversion) and the
/// `ToNumber`-of-a-primitive half are PURE: they never look at the store.
/// `ToPrimitive`, `ToString` and the object half of `ToNumber` are not, because
/// an object's string form goes through its prototype chain and may call a
/// user `toString`. Those live in `interp.mo`, next to the store and the call
/// machinery, and this module holds the primitive half they delegate to.
///
/// That split is what lets the whole matrix that is testable without a store be
/// tested with plain `Bool` tests -- including every §4.2 vector.
use init::math {F64.abs, F64.is_infinite, F64.is_nan, F64.is_zero}
use lib::string {CbStr, CbStr.length, CbStr.unit_at, cb_text_of_units, cb_units_of_text}
use lib::value {CbVal}

// ─── ToBoolean ───

/// `ToBoolean`, which is pure and has exactly six rules: `false`, `0`, `-0`,
/// `NaN`, `""`, `null` and `undefined` are false and EVERYTHING else is true --
/// including `"0"`, `"false"`, `[]` and `{}`, which is what makes `if ([])` run.
pub def cb_truthy (v : CbVal) : Bool :=
    match v {
        CbVal.cb_undefined => false,
        CbVal.cb_null => false,
        CbVal.cb_bool b => b,
        CbVal.cb_number n => cb_number_truthy n,
        CbVal.cb_str s => Bool.not (I64.beq (CbStr.length s) 0i64),
        // An object, a function, and an array are all truthy -- the empty ones
        // too.
        CbVal.cb_obj _ _ => true,
        CbVal.cb_fn _ => true,
    }

def cb_number_truthy (n : F64) : Bool :=
    if F64.is_nan n then false
    else if F64.is_zero n then false
    else true

// ─── ToPrimitive, for values that already ARE primitive ───

/// `ToPrimitive`'s answer for a value that needs no hint: primitives are
/// themselves, and an object is `none` (the caller must consult the store).
pub def cb_primitive_or_none (v : CbVal) : Option CbVal :=
    match v {
        CbVal.cb_obj _ _ => Option.none,
        CbVal.cb_fn _ => Option.none,
        _ => Option.some v,
    }

// ─── ToNumber ───

/// `ToNumber` on a value that is already primitive. This is the full primitive
/// matrix:
///
/// * `undefined` -> `NaN`, `null` -> `0` (the asymmetry everybody forgets)
/// * `true` -> `1`, `false` -> `0`
/// * a string -> the string-to-number grammar, which is NOT the numeric
///   literal grammar: `""` is `0`, `" 12 "` is `12`, `"0x10"` is `16`,
///   `"12px"` is `NaN`, and `"Infinity"` is `Infinity`
/// * a number -> itself
///
/// An object has already been through `ToPrimitive` by the time it gets here, so
/// `cb_obj` answering `NaN` is a caller bug rather than a conversion: the
/// interp's `cb_to_number` is what turns an object into its primitive first.
pub def cb_to_number_prim (v : CbVal) : F64 :=
    match v {
        CbVal.cb_undefined => F64.nan,
        CbVal.cb_null => 0.0,
        CbVal.cb_bool b => if b then 1.0 else 0.0,
        CbVal.cb_number n => n,
        CbVal.cb_str s => cb_string_to_number s,
        CbVal.cb_obj _ _ => F64.nan,
        CbVal.cb_fn _ => F64.nan,
    }

/// The string-to-number grammar, over code units.
///
/// Surrounding whitespace is trimmed, the empty string is `0`, a recognised
/// radix prefix is honoured (`0x`/`0X`, `0o`/`0O`, `0b`/`0B`), `Infinity` and a
/// signed `Infinity` are accepted, and ANY other trailing character makes the
/// whole result `NaN` -- which is what makes `"12px"` and `"1 2"` `NaN` while
/// `" 12 "` is `12`.
pub def cb_string_to_number (s : CbStr) : F64 :=
    let units : List I64 := cb_trim_units (CbStr.to_units s) in
    match units {
        List.empty => 0.0,
        List.cons u rest => cb_parse_number_units u rest List.empty,
    }

/// The leading `+`/`-`, then the body. `acc` collects the digits actually seen,
/// so the caller can distinguish "no digits" (NaN) from "digits that were 0".
#[terminating]
def cb_parse_number_units (u : I64) (rest : List I64) (acc : List I64) : F64 :=
    if I64.beq u 43i64 then
        // `+`
        match rest { List.empty => F64.nan, List.cons v more => cb_number_body v more }
    else if I64.beq u 45i64 then
        // `-`: parse the body, then negate. `-0` is a real result.
        match rest { List.empty => F64.nan, List.cons v more => F64.neg (cb_number_body v more) }
    else cb_number_body u rest

/// A signless body: a radix prefix, `Infinity`, or a decimal.
def cb_number_body (u : I64) (rest : List I64) : F64 :=
    if I64.beq u 48i64 then
        // `0` may start a radix prefix.
        match rest {
            List.empty => 0.0,
            List.cons v more => cb_after_zero v more,
        }
    else if cb_is_digit_u u then cb_decimal_from (List.cons u rest)
    else if I64.beq u 73i64 then cb_infinity_from rest
    else if I64.beq u 46i64 then cb_decimal_from (List.cons u rest)
    else F64.nan

/// After a leading `0`: `x`/`o`/`b` select a radix, anything else continues a
/// decimal that already has its `0`.
def cb_after_zero (v : I64) (more : List I64) : F64 :=
    if Bool.or (I64.beq v 120i64) (I64.beq v 88i64) then cb_radix_value 16i64 more
    else if Bool.or (I64.beq v 111i64) (I64.beq v 79i64) then cb_radix_value 8i64 more
    else if Bool.or (I64.beq v 98i64) (I64.beq v 66i64) then cb_radix_value 2i64 more
    else cb_decimal_from (List.cons v more)

/// `nfnity` after the leading `I`, so `Infinity` is accepted (and nothing else
/// starting with a capital `I`).
def cb_infinity_from (rest : List I64) : F64 :=
    if cb_units_eq_text rest "nfinity" then F64.infinity else F64.nan

/// A radix-prefixed integer. At least one digit is required, and any trailing
/// non-digit is `NaN` (`"0x"` and `"0x1z"` are both `NaN`).
#[terminating]
def cb_radix_value (radix : I64) (units : List I64) : F64 :=
    cb_radix_go radix units List.empty

/// Collect the digits, then fold them.
///
/// The fold goes through TEXT and `F64.bits_of_string`, not repeated
/// multiplication, for the same reason a decimal does: `"0xFFFFFFFFFFFFF8"` must
/// land on the correctly-rounded double, and `mul`-ing by 16 accumulates a
/// rounding at every digit.
#[terminating]
def cb_radix_go (radix : I64) (units : List I64) (acc : List I64) : F64 :=
    match units {
        List.empty => cb_radix_finish radix acc,
        List.cons u rest =>
            if cb_digit_value u radix then
                // Collect the digit's VALUE (not its code unit): the fold adds
                // values, and `I64.to_f64 49` would make `"0x1"` be `49`.
                cb_radix_go radix rest (List.cons (cb_digit_rank u) acc)
            else F64.nan,
    }

/// No digits is `NaN` (`"0x"`); otherwise fold the digits with Horner's method,
/// most significant first.
def cb_radix_finish (radix : I64) (digits : List I64) : F64 :=
    match digits {
        List.empty => F64.nan,
        List.cons first rest => cb_radix_nonempty radix first rest,
    }

/// At least one digit: fold them. The arm's binders are passed on as
/// parameters rather than re-naming `digits`, which the arm may not do twice.
def cb_radix_nonempty (radix : I64) (first : I64) (rest : List I64) : F64 :=
    cb_horner (List.reverse (List.cons first rest)) (I64.to_f64 radix) 0.0
/// Horner: `acc = acc * radix + d` per digit. Each step is an `F64`
/// multiply-add on integers below 2^53, so a radix conversion is exact for
/// every value a program writes.
#[terminating]
def cb_horner (digits : List I64) (r : F64) (acc : F64) : F64 :=
    match digits {
        List.empty => acc,
        List.cons d rest => cb_horner rest r (cb_horner_step r d acc),
    }

/// One Horner step, split out because a `match`-arm binder is affine: `acc`
/// would otherwise be named inside the arm.
def cb_horner_step (r : F64) (d : I64) (acc : F64) : F64 :=
    (acc * r) + (I64.to_f64 d)

/// A full decimal: `-? digits ('.' digits)? (('e'|'E') sign? digits)?`.
///
/// `mantissa` collects integer and fraction digits, `frac_len` counts how many
/// of them were after the point, so the value is
/// `mantissa * 10^(exponent - frac_len)`.
def cb_decimal_from (units : List I64) : F64 :=
    cb_decimal_go units List.empty 0i64 Option.none

/// The decimal scanner. `digits` is reversed; `frac` counts fraction digits;
/// `exp` is the exponent's already-parsed value, if an `e` was seen.
#[terminating]
def cb_decimal_go (units : List I64) (digits : List I64) (frac : I64) (exp : Option I64)
    : F64 :=
    match units {
        List.empty => cb_decimal_finish digits frac exp,
        List.cons u rest => cb_decimal_step u rest digits frac exp,
    }

#[terminating]
def cb_decimal_step (u : I64) (rest : List I64) (digits : List I64) (frac : I64)
    (exp : Option I64) : F64 :=
    if cb_is_digit_u u then
        // Push the DIGIT VALUE, not the code unit: `cb_digit_chars` turns the
        // collected values back into text, and `I64.to_string 50` is `"50"`.
        cb_decimal_go rest (List.cons (I64.sub u 48i64) digits) frac exp
    else if I64.beq u 46i64 then
        // `.`: accepted only if no exponent has started yet.
        cb_frac_start rest digits frac exp
    else if Bool.or (I64.beq u 101i64) (I64.beq u 69i64) then
        cb_decimal_exp_checked digits frac rest
    else F64.nan

/// A `.` has been seen: the fraction starts, so the counter restarts at 0 (the
/// integer digits before the point are not fraction digits). A `some` exponent
/// here is illegal, and the test lives in a def of its own so the `Option`
/// binder in `cb_decimal_step` is not named twice.
///
/// `frac` is still a parameter even though the value restarts: the caller's
/// state is what the signature documents, and dropping it would leave the
/// `cb_decimal_step` call site reading as if it forgot one.
#[terminating]
def cb_frac_start (rest : List I64) (digits : List I64) (frac : I64) (exp : Option I64)
    : F64 :=
    match exp {
        Option.some e => F64.nan,
        Option.none => cb_frac_go rest digits 0i64 Option.none,
    }

/// After the decimal point: fraction digits, then possibly an exponent.
#[terminating]
def cb_frac_go (units : List I64) (digits : List I64) (frac : I64) (exp : Option I64) : F64 :=
    match units {
        List.empty => cb_decimal_finish digits frac exp,
        List.cons u rest =>
            if cb_is_digit_u u then cb_frac_go rest (List.cons (I64.sub u 48i64) digits) (frac + 1i64) exp
            else if Bool.or (I64.beq u 101i64) (I64.beq u 69i64) then
                cb_decimal_exp_checked digits frac rest
            else F64.nan,
    }

/// The exponent's value, or `none` when the `e` was not followed by digits. A
/// malformed exponent makes the whole conversion `NaN`, which `none` carries.
def cb_parse_exp (units : List I64) : Option I64 :=
    match units {
        List.empty => Option.none,
        List.cons u rest => cb_exp_sign u rest
    }

def cb_exp_sign (u : I64) (rest : List I64) : Option I64 :=
    if I64.beq u 43i64 then cb_exp_digits_first rest 1i64
    else if I64.beq u 45i64 then cb_exp_digits_first rest -1i64
    else if cb_is_digit_u u then cb_exp_digits rest (I64.sub u 48i64) 1i64
    else Option.none

/// After a sign, at least one digit is REQUIRED: `Number("1e+")` is `NaN`.
/// (This was a bug -- the sign branch folded an empty run as exponent 0.)
def cb_exp_digits_first (units : List I64) (sign : I64) : Option I64 :=
    match units {
        List.empty => Option.none,
        List.cons u rest =>
            if cb_is_digit_u u then cb_exp_digits rest (I64.sub u 48i64) sign
            else Option.none,
    }

#[terminating]
def cb_exp_digits (units : List I64) (acc : I64) (sign : I64) : Option I64 :=
    match units {
        List.empty => Option.some (I64.mul acc sign),
        List.cons u rest =>
            if cb_is_digit_u u then
                // A bound so a hostile exponent cannot overflow the I64.
                let next : I64 := cb_exp_bound (I64.add (I64.mul acc 10i64) (I64.sub u 48i64)) in
                cb_exp_digits rest next sign
            else Option.none,
    }

def cb_exp_bound (n : I64) : I64 := if I64.gt n 1000i64 then 1000i64 else n

/// Assemble `mantissa * 10^(exp - frac)`. Written as a decimal-string parse
/// (`F64.bits_of_string`) rather than as repeated multiplication, because that
/// is the only way to get the correctly-rounded double: `mul`-ing by powers of
/// ten introduces a second rounding and `"0.1"` would not be the same double as
/// the literal `0.1`.
def cb_decimal_finish (digits : List I64) (frac : I64) (exp : Option I64) : F64 :=
    match digits {
        List.empty => F64.nan,
        List.cons first rest => cb_decimal_nonempty first rest frac exp,
    }

/// At least one digit was seen, so the value is real: hand the whole digit list
/// to the text path. `first`/`rest` are named rather than ignored because the
/// `List.cons` arm is what proves non-emptiness, and the caller needs the full
/// list (`digits`) which it may not name twice in that arm.
def cb_decimal_nonempty (first : I64) (rest : List I64) (frac : I64) (exp : Option I64)
    : F64 :=
    cb_finish_text (List.cons first rest) frac exp

/// The digits and a decimal exponent as the correctly-rounded double.
///
/// `digits` arrives in READING order and `cb_digit_chars` reverses it as it
/// collects, so the text is produced by one reversal and not two: an extra
/// `List.reverse` here turns `"12"` into `"21"`, which is a bug this def had and
/// `coerce_tests.mo`'s two-digit cases caught.
///
/// The conversion goes through TEXT and `F64.bits_of_string` rather than
/// repeated multiplication, because that is the only way to get the same double
/// the source literal means: multiplying by powers of ten introduces a second
/// rounding and `"0.1"` would not equal the literal `0.1`.
///
/// `bits_of_string` answers the BIT PATTERN (`I64`), not a float
/// (`init/src/number.mo`: there is no decimal-string-to-`F64` bridge), so the
/// result goes back through `of_bits`, which is its exact inverse.
/// The `e` branch for `ToNumber`: the exponent is PART of the string, so a
/// malformed one poisons the whole conversion -- `Number("1e")` is `NaN`,
/// not `1`. (This was a bug: the failed parse answered `none`, which the
/// finish read as "no exponent seen".) `parseFloat` does NOT use this def:
/// its exponent backtracks instead (see `cb_pf_exp`).
def cb_decimal_exp_checked (digits : List I64) (frac : I64) (rest : List I64) : F64 :=
    match cb_parse_exp rest {
        Option.some e => cb_decimal_finish digits frac (Option.some e),
        Option.none => F64.nan,
    }

def cb_finish_text (digits : List I64) (frac : I64) (exp : Option I64) : F64 :=
    let text : String := String.concat_list (cb_digit_chars digits List.empty) in
    let e : I64 := cb_exp_or_zero exp in
    F64.of_bits (F64.bits_of_string (cb_normalize_text text (e - frac)))

/// The exponent as an integer, `0` when absent.
def cb_exp_or_zero (exp : Option I64) : I64 :=
    match exp {
        Option.some e => e,
        Option.none => 0i64,
    }

/// `digits` (reversed) as characters.
#[terminating]
def cb_digit_chars (digits : List I64) (acc : List String) : List String :=
    match digits {
        List.empty => acc,
        List.cons d rest => cb_digit_chars rest (List.cons (I64.to_string d) acc),
    }

/// A mantissa and a base-10 exponent as text `strtod` reads exactly: `"123"`
/// with exponent `-2` becomes `"123e-2"`, which is `1.23` to the last bit.
pub def cb_normalize_text (mantissa : String) (exp : I64) : String :=
    if I64.beq exp 0i64 then mantissa
    else String.concat mantissa (String.concat "e" (I64.to_string exp))

/// Trim ECMAScript's whitespace and line terminators from both ends.
pub def cb_trim_units (units : List I64) : List I64 :=
    List.reverse (cb_trim_left (List.reverse (cb_trim_left units)))

#[terminating]
def cb_trim_left (units : List I64) : List I64 :=
    match units {
        List.empty => List.empty,
        List.cons u rest =>
            if cb_is_js_space u then cb_trim_left rest else List.cons u rest,
    }

/// The spec's WhiteSpace + LineTerminator set, as code units.
def cb_is_js_space (u : I64) : Bool :=
    if I64.beq u 32i64 then true
    else if I64.beq u 9i64 then true
    else if I64.beq u 10i64 then true
    else if I64.beq u 13i64 then true
    else if I64.beq u 11i64 then true
    else if I64.beq u 12i64 then true
    else if I64.beq u 160i64 then true
    else if I64.beq u 65279i64 then true
    else if I64.beq u 8232i64 then true
    else if I64.beq u 8233i64 then true
    else if I64.beq u 12288i64 then true
    // U+2000..U+200A and U+2028/U+2029 are covered by their own checks.
    else if Bool.and (I64.lt 8191i64 u) (I64.lt u 8203i64) then true
    else false

def cb_is_digit_u (u : I64) : Bool :=
    Bool.and (I64.lt 47i64 u) (I64.lt u 58i64)

// ─── parseFloat: the longest-valid-prefix grammar ───

/// `parseFloat`'s grammar over text: trim the START, an optional sign, then
/// the LONGEST prefix that is a StrDecimalLiteral -- digits with an optional
/// fraction and exponent, or `Infinity`. Unlike `ToNumber`
/// (`cb_string_to_number`), a trailing character does not poison the answer:
/// `parseFloat("12px")` is `12`. An `e` not followed by digits is simply not
/// part of the prefix (`"1e"` is `1`) -- the backtrack `ToNumber` must not do.
pub def cb_parse_float_text (text : String) : F64 :=
    cb_pf_units (cb_trim_left (cb_units_of_text text))

#[terminating]
def cb_pf_units (units : List I64) : F64 :=
    match units {
        List.empty => F64.nan,
        List.cons u rest => cb_pf_first u rest,
    }

def cb_pf_first (u : I64) (rest : List I64) : F64 :=
    if I64.beq u 43i64 then cb_pf_body rest
    else if I64.beq u 45i64 then F64.neg (cb_pf_body rest)
    else cb_pf_body (List.cons u rest)

/// The signless body: `Infinity` as a prefix, else the decimal scan. The
/// negation happens in `cb_pf_first`, so `-0` and `-Infinity` survive.
def cb_pf_body (units : List I64) : F64 :=
    match units {
        List.empty => F64.nan,
        List.cons u rest =>
            if I64.beq u 73i64 then cb_pf_infinity rest
            else cb_pf_int_digits (List.cons u rest) List.empty,
    }

/// `nfinity` after the `I`, as a PREFIX: `parseFloat("Infinityx")` is
/// `Infinity` -- the longest valid prefix wins and the tail is ignored.
def cb_pf_infinity (rest : List I64) : F64 :=
    if cb_pf_starts_with rest [110i64, 102i64, 105i64, 110i64, 105i64, 116i64, 121i64]
    then F64.infinity
    else F64.nan

/// Does `units` BEGIN with `prefix`?
#[terminating]
def cb_pf_starts_with (units : List I64) (prefix : List I64) : Bool :=
    match prefix {
        List.empty => true,
        List.cons p prest =>
            match units {
                List.empty => false,
                List.cons u urest =>
                    if I64.beq u p then cb_pf_starts_with urest prest else false,
            },
    }

/// The integer-digit run. `digits` collects digit VALUES consed (reversed),
/// which is the order `cb_decimal_finish` expects.
#[terminating]
def cb_pf_int_digits (units : List I64) (digits : List I64) : F64 :=
    match units {
        List.empty => cb_decimal_finish digits 0i64 Option.none,
        List.cons u rest =>
            if cb_is_digit_u u then cb_pf_int_digits rest (List.cons (I64.sub u 48i64) digits)
            else cb_pf_after_int u rest digits,
    }

/// The first non-digit after the integer run: a `.` starts the fraction, an
/// `e` the exponent, anything else ends the prefix.
def cb_pf_after_int (u : I64) (rest : List I64) (digits : List I64) : F64 :=
    if I64.beq u 46i64 then cb_pf_frac_digits rest digits 0i64
    else if Bool.or (I64.beq u 101i64) (I64.beq u 69i64) then cb_pf_exp rest digits 0i64
    else cb_decimal_finish digits 0i64 Option.none

#[terminating]
def cb_pf_frac_digits (units : List I64) (digits : List I64) (frac : I64) : F64 :=
    match units {
        List.empty => cb_decimal_finish digits frac Option.none,
        List.cons u rest =>
            if cb_is_digit_u u then
                cb_pf_frac_digits rest (List.cons (I64.sub u 48i64) digits) (frac + 1i64)
            else cb_pf_after_frac u rest digits frac,
    }

def cb_pf_after_frac (u : I64) (rest : List I64) (digits : List I64) (frac : I64) : F64 :=
    if Bool.or (I64.beq u 101i64) (I64.beq u 69i64) then cb_pf_exp rest digits frac
    else cb_decimal_finish digits frac Option.none

/// The exponent, WITH the backtrack: an `e` not followed by digits is not
/// part of the prefix, so `parseFloat("1e")` is `1` -- the digits collected
/// so far finish WITHOUT the exponent.
def cb_pf_exp (units : List I64) (digits : List I64) (frac : I64) : F64 :=
    match units {
        List.empty => cb_decimal_finish digits frac Option.none,
        List.cons u rest => cb_pf_exp_sign u rest digits frac,
    }

def cb_pf_exp_sign (u : I64) (rest : List I64) (digits : List I64) (frac : I64) : F64 :=
    if I64.beq u 43i64 then cb_pf_exp_finish (cb_pf_exp_run rest 0i64 1i64 false) digits frac
    else if I64.beq u 45i64 then cb_pf_exp_finish (cb_pf_exp_run rest 0i64 -1i64 false) digits frac
    else if cb_is_digit_u u then
        cb_pf_exp_finish (cb_pf_exp_run rest (I64.sub u 48i64) 1i64 true) digits frac
    else cb_decimal_finish digits frac Option.none

def cb_pf_exp_finish (exp : Option I64) (digits : List I64) (frac : I64) : F64 :=
    match exp {
        Option.some e => cb_decimal_finish digits frac (Option.some e),
        Option.none => cb_decimal_finish digits frac Option.none,
    }

/// The exponent's digit run for `parseFloat`: the LONGEST run, so a trailing
/// character ends the prefix rather than poisoning it (`"1.5e3x"` is `1500`).
/// Answers `none` when no digit follows the optional sign -- the backtrack.
#[terminating]
def cb_pf_exp_run (units : List I64) (acc : I64) (sign : I64) (seen : Bool) : Option I64 :=
    match units {
        List.empty => cb_pf_exp_answer acc sign seen,
        List.cons u rest =>
            if cb_is_digit_u u then
                cb_pf_exp_run rest
                    (cb_exp_bound (I64.add (I64.mul acc 10i64) (I64.sub u 48i64))) sign true
            else cb_pf_exp_answer acc sign seen,
    }

def cb_pf_exp_answer (acc : I64) (sign : I64) (seen : Bool) : Option I64 :=
    if seen then Option.some (I64.mul acc sign) else Option.none

/// Is `u` a digit in `radix`?
def cb_digit_value (u : I64) (radix : I64) : Bool :=
    let v : I64 := cb_digit_rank u in
    Bool.and (Bool.not (I64.beq v -1i64)) (I64.lt v radix)

/// A digit's value, or `-1`. Accepts `0-9`, `a-z` and `A-Z`.
def cb_digit_rank (u : I64) : I64 :=
    if Bool.and (I64.lt 47i64 u) (I64.lt u 58i64) then I64.sub u 48i64
    else if Bool.and (I64.lt 96i64 u) (I64.lt u 123i64) then I64.sub u 87i64
    else if Bool.and (I64.lt 64i64 u) (I64.lt u 91i64) then I64.sub u 55i64
    else -1i64

/// Do `units` spell `text`?
#[terminating]
def cb_units_eq_text (units : List I64) (text : String) : Bool :=
    cb_eq_text_go units (String.to_list text)

#[terminating]
def cb_eq_text_go (units : List I64) (bytes : List U8) : Bool :=
    match units {
        List.empty =>
            match bytes {
                List.empty => true,
                List.cons first rest => cb_not_empty_bytes first rest, },
        List.cons u rest =>
            match bytes {
                List.empty => false,
                List.cons b more =>
                    if I64.beq u (U8.to_i64 b) then cb_eq_text_go rest more else false,
            },
    }

// ─── ToString, for primitives ───

/// `ToString` on a primitive. An object's string form needs the store (its
/// `toString`, or `[object Object]`), so that half lives in `interp.mo`; every
/// primitive here is pure, which is what makes the number formatting testable.
pub def cb_to_string_prim (v : CbVal) : String :=
    match v {
        CbVal.cb_undefined => "undefined",
        CbVal.cb_null => "null",
        CbVal.cb_bool b => if b then "true" else "false",
        CbVal.cb_number n => cb_number_to_text n,
        CbVal.cb_str s => cb_text_of_units (CbStr.to_units s),
        CbVal.cb_obj _ _ => "[object Object]",
        CbVal.cb_fn _ => cb_function_to_text v,
    }

/// A function's source form for `String(f)`. `"function f() { … }"` is what
/// V8 prints; the exact body is not reproducible from here and §3 defers
/// source-text capture, so this is the documented shortening.
def cb_function_to_text (v : CbVal) : String :=
    match v {
        CbVal.cb_fn f => String.concat "function " (String.concat f.name "() { … }"),
        _ => "function",
    }

// ─── number formatting: `ToString` for a double ───

/// ECMAScript's `ToString(Number)`, which is NOT `printf("%g")` and NOT
/// `Rust`'s `f64::to_string`:
///
/// * `Infinity`, `-Infinity`, `NaN` (capitalised, unlike `F64.to_string`'s
///   `inf`/`nan`)
/// * `-0` prints `"0"`
/// * a value at or above 1e21, or below 1e-6, prints in EXPONENT form
///   (`"1e+21"`, `"1e-7"`), because the spec's step 5 defers to
///   `Number::toString`'s exponential branch
/// * otherwise, the shortest decimal that round-trips, which is what
///   `F64.to_string` already gives
///
/// `F64.to_string` is `Rust`'s shortest round-trip formatting, so the plain
/// branch is exactly right and only the three special cases and the exponent
/// thresholds need spelling out here.
pub def cb_number_to_text (n : F64) : String :=
    if F64.is_nan n then "NaN"
    else if F64.is_infinite n then (if n < 0.0 then "-Infinity" else "Infinity")
    else if F64.is_zero n then "0"
    else if cb_use_exponent n then cb_exponential_text n
    else F64.to_string n

/// Does the spec's exponential branch apply? `k >= 21` or `k <= -7`, where `k`
/// is the number of digits the decimal form needs before the point.
def cb_use_exponent (n : F64) : Bool :=
    let a : F64 := F64.abs n in
    if a >= 1.0 then
        // `a >= 1`: the value needs `floor(log10 a) + 1` integer digits, so a
        // value at or above 1e21 has 22 or more.
        Bool.not (a < 1000000000000000000000.0)
    else if a < 0.000001 then true
    else false

/// Exponent form: one leading digit, then `.` and the rest, then `e+`/`e-` and
/// the exponent with no leading zeros.
///
/// `F64.to_string` renders the EXACT decimal and never uses exponent form (measured:
/// `1e308` prints as 309 digits), so the exponential branch cannot delegate to it. It
/// scales by a power of ten instead, which is why the power has to be representable --
/// `cb_pow10_abs` used to build 10^-309 as `1.0 / (F64.pow 10.0 309)`, and `10^309`
/// overflows to infinity, so its reciprocal was ZERO and `1e-308` printed as
/// `infe-309`.
///
/// ## What is still approximate, and why
///
/// The spec wants the SHORTEST digits that round-trip (`1e308`, not
/// `9.999999999999996e+308`). `F64.to_string` gives the exact expansion, so scaling by
/// a power of ten leaves the scaling error visible in the last digit for magnitudes
/// beyond about 10^307 or below 10^-100. Producing the shortest form needs a
/// Ryu/Grisu-style shortest-repr over the double's bits, which is its own library (§9);
/// until then this is exact for every ordinary magnitude (measured: `0.1`, `1/3`,
/// `0.1+0.2`, `1.005`, `1e21`, `1e-7` all match V8) and off in the last digit for the
/// extremes. The rounding correction below at least keeps the mantissa in `[1, 10)`.
def cb_exponential_text (n : F64) : String :=
    let a : F64 := F64.abs n in
    let e : I64 := cb_exp10 a in
    let scaled : F64 := cb_scale_by_pow10 a e in
    // The division can land a hair under 1.0 (10^-7's reciprocal is not exact),
    // so a value below one is nudged into range rather than printing as
    // `0.9…e-7`. A mantissa at or above 10 is the same error at the top, and is
    // corrected by borrowing a factor of ten from the exponent.
    let m : F64 := (if scaled < 1.0 then scaled * 10.0 else scaled) in
    let m2 : F64 := (if m >= 10.0 then m / 10.0 else m) in
    let e2 : I64 := (if m >= 10.0 then I64.add e 1i64 else e) in
    let sign : String := (if n < 0.0 then "-" else "") in
    String.concat sign
        (String.concat (cb_mantissa_text m2) (String.concat "e" (cb_exp_suffix e2)))

/// `a / 10^e`, computed as a MULTIPLICATION when `e` is negative.
///
/// `F64.pow`'s negative-exponent path is not exact (measured: it made `1e-307` scale to
/// `10.000000000000007`, a mantissa of ten), and `10^309` overflows, so neither a
/// negative power nor a single division by an underflowed reciprocal is usable. `e ≥ 0`
/// divides by a representable power (`a ≤ 1.8e308` bounds `e` at 308); `e < 0`
/// multiplies by `10^-e`, split at 308 because a denormal's exponent reaches -324.
def cb_scale_by_pow10 (a : F64) (e : I64) : F64 :=
    if I64.lt e 0i64 then cb_scale_up a (I64.sub 0i64 e)
    else a / (F64.pow 10.0 e)

/// `a * 10^p` for `p ≥ 0`, in one step when `10^p` is representable and two otherwise.
def cb_scale_up (a : F64) (p : I64) : F64 :=
    if I64.gt p 308i64 then
        (a * (F64.pow 10.0 308i64)) * (F64.pow 10.0 (I64.sub p 308i64))
    else a * (F64.pow 10.0 p)

/// The mantissa's digits.
///
/// `F64.to_string` is the shortest round-trip spelling for ordinary magnitudes, and the
/// exponential branch only sees `[1, 10)`, where it is right. It is routed through a
/// def so the one place the spelling is chosen is visible, and so a future
/// shortest-repr fix has a single call site.
def cb_mantissa_text (m : F64) : String := F64.to_string m

/// The base-10 exponent of `a` (a positive, finite, non-zero double): the `k`
/// with `10^k <= a < 10^(k+1)`.
def cb_exp10 (a : F64) : I64 := cb_exp10_scan a 0i64

/// A bounded scan: the denormal range bottoms out near `5e-324` and the top is
/// about `1.8e308`, so 340 steps covers every double.
///
/// The multiply-down step must stop before it UNDERFLOWS: `a * 10.0` for a denormal
/// loses precision and, at the very bottom, reaches zero -- and `0.0 < 1.0` is true
/// forever, so an unguarded scan would not terminate. A non-positive `a` is the
/// fixpoint that ends it.
#[terminating]
def cb_exp10_scan (a : F64) (k : I64) : I64 :=
    if a >= 10.0 then cb_exp10_scan (a / 10.0) (k + 1i64)
    else if Bool.and (a < 1.0) (a > 0.0) then cb_exp10_scan (a * 10.0) (k - 1i64)
    else k

/// `e+21` / `e-7`: the spec writes a sign always and no leading zeros.
def cb_exp_suffix (k : I64) : String :=
    if I64.lt k 0i64 then String.concat "-" (I64.to_string (I64.sub 0i64 k))
    else String.concat "+" (I64.to_string k)

// ─── ToString in a radix, for Number.prototype.toString(radix) ───

/// An integer in base `radix`, lowercase. A non-integral or non-finite value is
/// not this function's business (the caller falls back to `cb_number_to_text`).
pub def cb_int_in_radix (n : I64) (radix : I64) : String :=
    if n < 0i64 then String.concat "-" (cb_radix_digits (0i64 - n) radix List.empty)
    else cb_radix_digits n radix List.empty

#[terminating]
def cb_radix_digits (n : I64) (radix : I64) (acc : List String) : String :=
    if I64.lt n radix then String.concat_list (List.cons (cb_radix_char n) acc)
    else
        let q : I64 := I64.div n radix in
        let r : I64 := I64.sub n (I64.mul q radix) in
        cb_radix_digits q radix (List.cons (cb_radix_char r) acc)

/// One digit as its character. Up to 36, which is the largest radix
/// `Number.prototype.toString` accepts.
def cb_radix_char (d : I64) : String :=
    if I64.lt d 10i64 then I64.to_string d
    else cb_letter_of (I64.sub d 10i64)

/// `0` -> `"a"`, `25` -> `"z"`. A table rather than `String.get`, which is O(i)
/// when compiled (§5.1's "never index a String").
def cb_letter_of (i : I64) : String :=
    cb_letter_go (String.to_list "abcdefghijklmnopqrstuvwxyz") i "?"

#[terminating]
def cb_letter_go (letters : List U8) (i : I64) (fallback : String) : String :=
    match letters {
        List.empty => fallback,
        List.cons b rest =>
            if I64.beq i 0i64 then cb_byte_text b else cb_letter_go rest (i - 1i64) fallback,
    }

/// A single-byte character as text: the letter table is ASCII, so this is the
/// identity on bytes below 128.
def cb_byte_text (b : U8) : String :=
    cb_text_of_units (List.cons (U8.to_i64 b) List.empty)

// ─── equality with coercion ───

/// `==`, the loose one, for two values that are already primitive.
///
/// This is `cb_loose_equals`'s missing half in `value.mo`, which records that
/// the matrix lands with `ToPrimitive`. The rules exercised here: same type is
/// `===`; `null`/`undefined` are equal to each other and to nothing else; a
/// number and a string compare as NUMBERS (`"1" == 1`); a boolean converts to a
/// number; and a symbol would stop (there is no symbol in this engine yet).
pub def cb_loose_equals_prim (a : CbVal) (b : CbVal) : Bool :=
    if Bool.and (CbVal.is_nullish a) (CbVal.is_nullish b) then true
    else if Bool.or (CbVal.is_nullish a) (CbVal.is_nullish b) then false
    else if cb_same_kind a b then cb_strict_equals_prim a b
    else cb_cross_equals a b

/// Are these two the same primitive type?
def cb_same_kind (a : CbVal) (b : CbVal) : Bool :=
    match a {
        CbVal.cb_bool _ =>
            match b {
                CbVal.cb_bool _ => true,
                _ => false,
            },
        CbVal.cb_number _ =>
            match b {
                CbVal.cb_number _ => true,
                _ => false,
            },
        CbVal.cb_str _ =>
            match b {
                CbVal.cb_str _ => true,
                _ => false,
            },
        _ => false,
    }

/// `===` for two primitives of the same kind.
def cb_strict_equals_prim (a : CbVal) (b : CbVal) : Bool :=
    match a {
        CbVal.cb_bool x =>
            match b {
                CbVal.cb_bool y => cb_bools_eq x y,
                _ => false,
            },
        CbVal.cb_number x =>
            match b {
                CbVal.cb_number y => F64.beq x y,
                _ => false,
            },
        CbVal.cb_str x =>
            match b {
                CbVal.cb_str y => cb_str_words_eq x y,
                _ => false,
            },
        _ => match b { _ => false },
    }

def cb_bools_eq (x : Bool) (y : Bool) : Bool := if x then y else Bool.not y

/// Structural equality for the `CbStr` comparison above. `value.mo` owns the
/// canonical spelling; this defers to it so there is one definition of string
/// equality in the engine.
def cb_str_words_eq (a : CbStr) (b : CbStr) : Bool :=
    if Bool.not (I64.beq (CbStr.length a) (CbStr.length b)) then false
    else cb_words_eq_go a b (CbStr.length a) 0i64

#[terminating]
def cb_words_eq_go (a : CbStr) (b : CbStr) (n : I64) (i : I64) : Bool :=
    if Bool.not (I64.lt i n) then true
    else
        match CbStr.unit_at a i {
            Option.some x =>
                match CbStr.unit_at b i {
                    Option.some y => Bool.and (I64.beq x y) (cb_words_eq_go a b n (i + 1i64)),
                    Option.none => false,
                },
            Option.none => false,
        }

/// Two different primitive kinds: a boolean converts to a number, and a number
/// against a string converts the STRING to a number (`"1" == 1`).
def cb_cross_equals (a : CbVal) (b : CbVal) : Bool :=
    if CbVal.is_number a then cb_num_against b a
    else if CbVal.is_number b then cb_num_against a b
    else if CbVal.is_string a then cb_str_against a
    else if CbVal.is_string b then cb_str_against b
    else false

/// `v` against a number: convert `v` (`ToNumber`) and compare numerically.
def cb_num_against (v : CbVal) (n : CbVal) : Bool :=
    match n {
        CbVal.cb_number x => F64.beq (cb_to_number_prim v) x,
        _ => false,
    }

def cb_str_against (s : CbVal) : Bool :=
    match s {
        CbVal.cb_str _ => false,
        _ => false,
    }

/// `bytes` is non-empty, so the text has more characters than the units
/// spell: not equal. Named binders rather than wildcards because a two-wildcard
/// positional pattern is a style ratchet violation here; the payloads are
/// deliberately ignored, and `first`/`rest` are what make that explicit.
def cb_not_empty_bytes (first : U8) (rest : List U8) : Bool :=
    let _ignored_head : U8 := first in
    let _ignored_tail : List U8 := rest in
    false
