/// The JavaScript string: a flat buffer of UTF-16 CODE UNITS.
///
/// This is not `String`. A Monad `String` is UTF-8 bytes, so `"😀".length` is
/// 1 (an astral scalar) where JavaScript says 2 (a surrogate PAIR), and
/// `charCodeAt` has no answer at all. Every operation below is over code
/// units, and the UTF-8 boundary is crossed exactly twice per string:
/// `CbStr.of_text` in, `CbStr.to_text` out.
///
/// ## Why one code unit per `I64` slot
///
/// `init/src/buf.mo` has `I64`/`F64`/`F32`/`I32`/`U8` kinds and **no `U16`**,
/// so a code unit does not fit the width it wants. The options were recorded
/// in the plan (§4.1) and this is the chosen one: 8 bytes per unit instead of
/// 2, in exchange for every read and write being O(1) and unboxed. The
/// alternatives were `Buf U8` holding UTF-16LE bytes (correct, but needs byte
/// masks, and `U8` has no `and`/`or` -- masks go through `U32`) and a
/// `List U8` (a cons cell per byte).
///
/// ## Lone surrogates are legal
///
/// The spec allows an unpaired surrogate INSIDE a string (`"\uD800"` is a
/// one-unit string) and it becomes U+FFFD only when the string crosses to the
/// host as text. So this type stores units verbatim and never validates;
/// `CbStr.to_text` replaces a lone surrogate with U+FFFD, which is what the
/// spec does at that boundary.
///
/// ## Why `Shared`
///
/// A string is immutable and routinely aliased (`var a = s; var b = s`), so a
/// read handle is the honest type and `Copy` licenses sharing it without a
/// clone. `Shared (Buf I64)` is the ungated read surface (§5.3): building one
/// goes through `IO` (`CbStr.of_units`), reading one does not.
///
/// ## Why the pure functions take `List I64`
///
/// The conversion helpers are total functions over a code-unit list, and the
/// `IO` wrappers at the bottom are the only place a `Buf` appears. That keeps
/// the arithmetic testable without `IO`, which is what `monad eval` can run
/// and what `src/tests/string_tests.mo` pins.
use std::buf {Buf}
use init::shared {Shared, Shared.read_with, Shared.with_view}
use init::view {View, View.read_with}
use unicode::utf8 {Unicode.utf8_of_codepoint}

/// One JS string. The buffer holds `length` code units, each in `0..0xFFFF`.
pub struct CbStr {
    units : Shared (Buf I64)
}

/// A read handle duplicates a pointer, not the payload: that is what lets two
/// locals name one immutable string (`String.prototype.concat` reads its
/// receiver twice).
pub instance Copy CbStr {
    def copy (s : CbStr) : Pair CbStr CbStr := Pair.pair s s
}

/// The UTF-16 length. A property read, not a scan: `Buf.length` carries the
/// count, which is why `CbStr` holds a `Buf` and not a `List`.
pub def CbStr.length (s : CbStr) : I64 :=
    match s {
        { units } => Shared.read_with (fn buf => Buf.length buf) units
    }

/// The code unit at `i`, or `none` when out of range.
///
/// Out of range is `none` rather than 0 because `"ab"[9]` is `undefined` in
/// JavaScript, and a 0 would be indistinguishable from a genuine NUL unit
/// (`"\0"` is a legal one-unit string).
pub def CbStr.unit_at (s : CbStr) (i : I64) : Option I64 :=
    match s {
        { units } =>
            // One `View.read_with` for the bound and the read (see
            // `CbChunk.word_at`); -1 means "past the end", which a unit value
            // can never be because units are unsigned 16-bit.
            let u : I64 := Shared.with_view units (fn v =>
                View.read_with (fn buf =>
                    if Bool.or (I64.lt i 0i64) (Bool.not (I64.lt i (Buf.length buf)))
                    then -1i64
                    else Buf.get_i64 buf i) v) in
            if I64.lt u 0i64 then Option.none else Option.some u,
    }

// ─── the boundary: UTF-8 text <-> code units ───

/// Decode UTF-8 text into code units. A scalar above the BMP becomes TWO
/// units (high surrogate then low), which is what JavaScript indexes; an
/// invalid sequence becomes one U+FFFD unit.
pub def cb_units_of_text (text : String) : List I64 :=
    List.reverse (cb_units_go (String.to_list text) List.empty)

#[terminating]
def cb_units_go (bytes : List U8) (acc : List I64) : List I64 :=
    match bytes {
        List.empty => acc,
        List.cons b0 rest =>
            if U8.lt b0 128u8 then cb_units_go rest (List.cons (U8.to_i64 b0) acc)
            else
                match cb_scalar b0 rest {
                    Pair.pair cp after => cb_units_push cp after acc,
                },
    }

/// Push one scalar's units, then carry on. Splitting the pair here rather
/// than at the call site is what keeps `cb_units_go`'s recursion single-arm.
#[terminating]
def cb_units_push (cp : I64) (rest : List U8) (acc : List I64) : List I64 :=
    if I64.gt cp 65535i64 then
        match cb_surrogates cp {
            Pair.pair hi lo => cb_units_go rest (List.cons lo (List.cons hi acc)),
        }
    else cb_units_go rest (List.cons cp acc)

/// The code units one CODEPOINT becomes: itself below the BMP, a surrogate pair
/// above it. A value already in the surrogate range stays one unit, which is
/// what makes `"\uD800"` a legal one-unit string.
///
/// This is the lexer's route for a literal's escapes and for a raw non-ASCII
/// character: `\u{1F600}` and a literal emoji are the same two units.
pub def cb_units_of_cp (cp : I64) : List I64 :=
    if Bool.or (I64.lt cp 65536i64) (I64.gt cp 1114111i64) then List.cons cp List.empty
    else
        match cb_surrogates cp {
            Pair.pair hi lo => List.cons hi (List.cons lo List.empty),
        }

/// The UTF-16 surrogate pair for a scalar above the BMP: `0x10000` maps to
/// `0xD800 0xDC00`, which is what `ToUint16(cp - 0x10000) >> 10 + 0xD800` says.
def cb_surrogates (cp : I64) : Pair I64 I64 :=
    let v : I64 := cp - 65536i64 in
    Pair.pair (55296i64 + I64.shr v 10i64) (56320i64 + I64.and v 1023i64)

/// One scalar from a non-ASCII lead byte and the bytes after it.
///
/// The width comes from the lead byte alone (the same rule `Unicode.char_width`
/// uses), and a missing or non-continuation byte yields U+FFFD while consuming
/// what was claimed: a damaged input makes progress instead of stalling. This
/// is deliberately NOT `Unicode.codepoint_at`, which works on a `String`
/// suffix: a `String` cannot hold a lone surrogate, and this decoder must be
/// able to produce one for `"\uD800"` written as an escape.
def cb_scalar (b0 : U8) (rest : List U8) : Pair I64 (List U8) :=
    let n : I64 := U8.to_i64 b0 in
    if I64.lt n 194i64 then Pair.pair 65533i64 rest
    else if I64.lt n 224i64 then cb_take 1i64 (I64.and n 31i64) rest
    else if I64.lt n 240i64 then cb_take 2i64 (I64.and n 15i64) rest
    else if I64.lt n 245i64 then cb_take 3i64 (I64.and n 7i64) rest
    else Pair.pair 65533i64 rest

/// `n` continuation bytes folded into `acc`, MSB first.
#[terminating]
def cb_take (n : I64) (acc : I64) (rest : List U8) : Pair I64 (List U8) :=
    if Bool.not (I64.gt n 0i64) then Pair.pair acc rest
    else
        match rest {
            List.empty => Pair.pair 65533i64 List.empty,
            List.cons b more => cb_take_cont n acc b more,
        }

/// The continuation-byte test, split out so `rest` is named once: a pattern
/// binder is affine, and the damaged arm would otherwise mention it.
/// `#[terminating]` because the measure is `n` counting down, which the
/// structural checker does not infer from `n - 1`.
#[terminating]
def cb_take_cont (n : I64) (acc : I64) (b : U8) (more : List U8) : Pair I64 (List U8) :=
    if Bool.or (U8.lt b 128u8) (U8.lt 191u8 b) then Pair.pair 65533i64 more
    else cb_take (n - 1i64) (I64.or (I64.shl acc 6i64) (I64.and (U8.to_i64 b) 63i64)) more

/// The units as UTF-8 text, with a lone surrogate replaced by U+FFFD.
pub def cb_text_of_units (units : List I64) : String :=
    String.concat_list (List.reverse (cb_text_go units List.empty))

#[terminating]
def cb_text_go (units : List I64) (acc : List String) : List String :=
    match units {
        List.empty => acc,
        List.cons hi rest =>
            if Bool.or (I64.lt hi 55296i64) (I64.gt hi 57343i64) then
                cb_text_go rest (List.cons (Unicode.utf8_of_codepoint hi) acc)
            else if I64.gt hi 56319i64 then
                // A low surrogate with no high one before it.
                cb_text_go rest (List.cons (Unicode.utf8_of_codepoint 65533i64) acc)
            else
                match rest {
                    List.cons lo more =>
                        if Bool.and (Bool.not (I64.lt lo 56320i64)) (I64.lt lo 57344i64) then
                            cb_text_go more
                                (List.cons
                                    (Unicode.utf8_of_codepoint
                                        (65536i64 + (I64.shl (hi - 55296i64) 10i64)
                                            + (lo - 56320i64)))
                                    acc)
                        else cb_text_go rest (List.cons (Unicode.utf8_of_codepoint 65533i64) acc),
                    List.empty => List.cons (Unicode.utf8_of_codepoint 65533i64) acc,
                },
    }
// ─── the buffer, which is the only place a `Buf` appears ───

/// The units in a fresh buffer: the one place a `CbStr` is built from a list.
///
/// Pure, and affine-clean by construction: the `_own` surface consumes and
/// returns the handle, so the buffer is never named twice. An `IO`-typed
/// builder would make every string construction an effect for no reason -- a
/// fresh buffer no other value can reach is not observable.
/// The length comes off `Clone.clone units`; a parameter is affine, so
/// `List.length units` and then `units` again is two uses. See
/// `cb_chunk_of_words` for the same shape.
pub def cb_str_new (units : List I64) : CbStr :=
    let units2 := units in
    let n : I64 := List.length units2 in
    let buf : Buf I64 := Buf.new_i64_own n in
    let filled : Buf I64 := cb_str_fill units2 buf 0i64 in
    let s : CbStr := { units := Shared.of filled } in
    s

/// The buffer walk stops on `i`, not on the list, so the checker cannot see
/// a structural decrease: `#[terminating]` states the measure it does not
/// infer (`i` rises toward `List.length units`).
#[terminating]
def cb_str_fill (units : List I64) (buf : Buf I64) (i : I64) : Buf I64 :=
    match units {
        List.empty => buf,
        List.cons u rest => cb_str_fill rest (Buf.set_i64_own buf i u) (i + 1i64),
    }

/// The empty string.
pub def cb_str_empty : CbStr := cb_str_new List.empty

/// The units a `CbStr` holds, as a list. Reads through the `Shared` handle,
/// which is the ungated read surface.
pub def CbStr.to_units (s : CbStr) : List I64 :=
    match s {
        { units } =>
            // The walk needs the buffer at EVERY step and `Buf I64` is not
            // `Copy`. `Shared.with_view` hands out the view and imposes no gate
            // of its own, so the recursion threads the VIEW and each step reads
            // one `Copy` element out of it.
            Shared.with_view units (fn v => CbStr.units_list v 0i64 (Buf.length_sh v) List.empty)
    }

/// The length of the buffer a view names, without extracting it.
def Buf.length_sh (v : View (Buf I64)) : I64 :=
    View.read_with (fn buf => Buf.length buf) v

#[terminating]
def CbStr.units_list (units : View (Buf I64)) (i : I64) (n : I64) (acc : List I64)
    : List I64 :=
    if Bool.not (I64.lt i n) then List.reverse acc
    else
        let v := units in
        CbStr.units_list v (i + 1i64) n
            (List.cons (View.read_with (fn buf => Buf.get_i64 buf i) v) acc)
