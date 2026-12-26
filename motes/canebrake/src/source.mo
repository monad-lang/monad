/// The lexer's source: the bytes, and a cursor over them.
///
/// ## Why a `Buf U8` and not a `String`
///
/// Compiled `String.get s i` pays a `strlen` for every `i != 0`, so indexing a
/// `String` per byte is quadratic. `parsec`'s own `Text` cursor keeps a suffix
/// to dodge that, but a lexer needs random access (`\u{1F600}` looks ahead up
/// to six hex digits, a template scan looks ahead for `${`), and a suffix
/// cursor cannot do that without re-slicing. So the source is one
/// `Shared (Buf U8)`: `buf_get` is O(1) at any offset, and `Shared` is the
/// ungated read surface (§5.3).
///
/// This is `parsec::Bytes`'s shape (`input.mo`), reached independently; the
/// difference is that `CbSrc` exposes the absolute index rather than an
/// `Input`-class-relative one, because every token carries its own absolute
/// span and every scanner walks two indices at once.
///
/// ## Built through the pure `_own` surface
///
/// `Buf.of_list_own` and `Buf.get_u8` are ungated and pure, so `cb_src_of_text`
/// is a total function and not an `IO` action: a lexer over an in-memory string
/// has no effect to perform.
use std::buf {Buf}
use init::shared {Shared, Shared.read_with}

/// A source text under a byte cursor: the buffer and its byte length.
pub struct CbSrc {
    bytes : Shared (Buf U8),
    len : I64,
}

/// A read handle plus an integer, so sharing a source is honest.
pub instance Copy CbSrc {
    def copy (s : CbSrc) : Pair CbSrc CbSrc := Pair.pair s s
}

/// The source's bytes in a buffer.
pub def cb_src_of_text (text : String) : CbSrc :=
    cb_src_with_buf (Buf.of_list_own (String.to_list text))

/// The construction half, split out so the byte list is named once: a
/// parameter is affine, so `String.to_list text` and then `text` again is two
/// uses (see `cb_chunk_of_words` for the same shape).
def cb_src_with_buf (b : Buf U8) : CbSrc :=
    let shared : Shared (Buf U8) := Shared.of b in
    let n : I64 := Shared.read_with (fn buf => Buf.length buf) shared in
    let s : CbSrc := { bytes := shared, len := n } in
    s

/// How many bytes the source holds.
pub def CbSrc.length (s : CbSrc) : I64 := s.len

/// The byte at `i`, or `none` past the end. O(1) at any index, which is the
/// whole reason this type exists.
pub def CbSrc.byte_at (s : CbSrc) (i : I64) : Option U8 :=
    match s {
        { bytes, len } =>
            if Bool.or (I64.lt i 0i64) (Bool.not (I64.lt i len))
            then Option.none
            else Option.some (Shared.read_with (fn buf => Buf.get_u8 buf i) bytes),
    }

/// The byte at `i`, or 0 past the end.
///
/// A scanner spends most of its time asking "is the next byte a digit?" and an
/// `Option` per byte is a constructor per byte. 0 is safe as a sentinel because
/// NUL never begins or continues any JavaScript token, so every caller that
/// uses this compares it against bytes a token CAN contain.
pub def CbSrc.at (s : CbSrc) (i : I64) : U8 :=
    match s {
        { bytes, len } =>
            if Bool.or (I64.lt i 0i64) (Bool.not (I64.lt i len)) then 0u8
            else Shared.read_with (fn buf => Buf.get_u8 buf i) bytes,
    }

/// Whether `i` is inside the source.
pub def CbSrc.has (s : CbSrc) (i : I64) : Bool :=
    match s {
        { bytes, len } => Bool.and (Bool.not (I64.lt i 0i64)) (I64.lt i len)
    }

/// The bytes `[start, end)` as a `String`, clamped.
///
/// Lossy for invalid UTF-8, which is fine: this is the diagnostic and
/// token-text path, never a source of truth. A token's identity is its span.
pub def CbSrc.text (s : CbSrc) (start : I64) (end : I64) : String :=
    match s {
        { bytes, len } =>
            CbSrc.text_go bytes (CbSrc.clamp start len) (CbSrc.clamp end len) List.empty,
    }

/// `i` clamped into `[0, len]`.
def CbSrc.clamp (i : I64) (len : I64) : I64 :=
    if I64.lt i 0i64 then 0i64
    else if I64.gt i len then len
    else i

#[terminating]
def CbSrc.text_go (b : Shared (Buf U8)) (i : I64) (end : I64) (acc : List U8) : String :=
    if Bool.not (I64.lt i end) then String.from_list (List.reverse acc)
    else Shared.read_with (fn buf =>
        CbSrc.text_go b (i + 1i64) end (List.cons (Buf.get_u8 buf i) acc)) b

/// The byte `b`'s ASCII view, or `none` when it is not ASCII. For keyword and
/// punctuator comparison, which is ASCII by definition.
pub def cb_ascii_of (b : U8) : Option I64 :=
    if Bool.not (U8.lt b 128u8) then Option.none
    else Option.some (U8.to_i64 b)
