/// A tiny WebAssembly assembler for tests and fixtures.
///
/// No `wat2wasm`/`wasm-tools` is present in this environment, so a fixture is
/// built as a byte list here. It is deliberately the minimum the decoder
/// tests need: LEB128, sections, vectors, function types and bodies.
use std::list {}

pub def wv_magic : List U8 :=
    let m : List U8 := [0u8, 97u8, 115u8, 109u8, 1u8, 0u8, 0u8, 0u8] in m

/// The descent is `n >> 7`, a computed I64 that no syntactic subterm states,
/// so this is `#[partial]` rather than a false measure (the termination
/// plan's I64-counter family).
#[partial]
def wv_asm_uleb_go (n : I64) (acc : List U8) : List U8 :=
    let low : I64 := I64.and n 127i64 in
    let rest : I64 := I64.shr n 7i64 in
    if I64.beq rest 0i64 then
        List.reverse (List.cons (U32.to_u8 (I64.to_u32 low)) acc)
    else
        wv_asm_uleb_go rest
            (List.cons (U32.to_u8 (I64.to_u32 (I64.or low 128i64))) acc)

/// Unsigned LEB128 encoding of a non-negative value.
pub def wv_asm_uleb (n : I64) : List U8 := wv_asm_uleb_go n List.empty

/// Same computed descent as `wv_asm_uleb_go`: `#[partial]`, not a false
/// measure.
#[partial]
def wv_asm_sleb_go (n : I64) (acc : List U8) : List U8 :=
    let byte : I64 := I64.and n 127i64 in
    let rest : I64 := I64.shr n 7i64 in
    let negative : Bool := I64.beq (I64.and byte 64i64) 64i64 in
    if Bool.and (I64.beq rest 0i64) (Bool.not negative) then
        List.reverse (List.cons (U32.to_u8 (I64.to_u32 byte)) acc)
    else if Bool.and (I64.beq rest (0i64 - 1i64)) negative then
        List.reverse (List.cons (U32.to_u8 (I64.to_u32 byte)) acc)
    else
        wv_asm_sleb_go rest
            (List.cons (U32.to_u8 (I64.to_u32 (I64.or byte 128i64))) acc)

/// Signed LEB128 encoding.
pub def wv_asm_sleb (n : I64) : List U8 := wv_asm_sleb_go n List.empty

/// Byte-list concatenation, spelled out because there is no `Append List`
/// instance (`++` does not resolve for a list).
pub def wv_cat (a : List U8) (b : List U8) : List U8 := List.append a b

/// Byte-list concatenation of already-encoded items.
pub def wv_concat (items : List (List U8)) : List U8 :=
    match items {
        List.empty => List.empty,
        List.cons x rest => List.append x (wv_concat rest),
    }

/// The walk behind `wv_prefixed`: counts and copies in one pass.
def wv_prefixed_go (rest : List U8) (n : I64) (acc : List U8) : List U8 :=
    match rest {
        List.empty => List.append (wv_asm_uleb n) (List.reverse acc),
        List.cons x more => wv_prefixed_go more (I64.add n 1i64) (List.cons x acc),
    }

/// `xs` with its byte length as an unsigned LEB128 prefix. One walk counts
/// and copies so `xs` is consumed once — a two-pass `length` then `append`
/// would use it twice (the affine rule).
def wv_prefixed (xs : List U8) : List U8 := wv_prefixed_go xs 0i64 List.empty

/// The walk behind `wv_vec`: counts items and concatenates in one pass.
def wv_vec_go (items : List (List U8)) : Pair I64 (List U8) :=
    match items {
        List.empty => Pair.pair 0i64 List.empty,
        List.cons x rest =>
            match wv_vec_go rest {
                Pair.pair n body => Pair.pair (I64.add n 1i64) (List.append x body),
            },
    }

/// A length-prefixed vector of already-encoded items. The prefix is the ITEM
/// count, not the byte length; one walk produces both so `items` is consumed
/// once (the affine rule).
pub def wv_vec (items : List (List U8)) : List U8 :=
    match wv_vec_go items {
        Pair.pair n body => List.append (wv_asm_uleb n) body,
    }

/// A section: id byte, byte length, body.
pub def wv_section (id : I64) (body : List U8) : List U8 :=
    List.cons (U32.to_u8 (I64.to_u32 id)) (wv_prefixed body)

/// A length-prefixed name.
pub def wv_name (s : String) : List U8 :=
    wv_prefixed (String.to_list s)

pub def wv_bytes1 (b : I64) : List U8 :=
    let x : List U8 := [U32.to_u8 (I64.to_u32 b)] in x

// Value-type bytes.
pub def wv_bt_i32 : List U8 := wv_bytes1 0x7Fi64
pub def wv_bt_i64 : List U8 := wv_bytes1 0x7Ei64
pub def wv_bt_f32 : List U8 := wv_bytes1 0x7Di64
pub def wv_bt_f64 : List U8 := wv_bytes1 0x7Ci64
pub def wv_bt_funcref : List U8 := wv_bytes1 0x70i64

/// A function type: `0x60`, params, results.
pub def wv_functype (params : List (List U8)) (results : List (List U8)) : List U8 :=
    List.append (wv_bytes1 0x60i64) (List.append (wv_vec params) (wv_vec results))

/// An encoded instruction byte.
pub def wv_op (code : I64) : List U8 := wv_bytes1 code

/// A little-endian 4-byte unsigned value (for f32 const bits).
pub def wv_le32 (v : U32) : List U8 :=
    let b0 : I64 := U32.to_i64 (U32.and v 0xFFu32) in
    let b1 : I64 := U32.to_i64 (U32.and (U32.shr v 8u32) 0xFFu32) in
    let b2 : I64 := U32.to_i64 (U32.and (U32.shr v 16u32) 0xFFu32) in
    let b3 : I64 := U32.to_i64 (U32.and (U32.shr v 24u32) 0xFFu32) in
    List.append [U32.to_u8 (I64.to_u32 b0)] (List.append [U32.to_u8 (I64.to_u32 b1)]
        (List.append [U32.to_u8 (I64.to_u32 b2)] [U32.to_u8 (I64.to_u32 b3)]))

/// A little-endian 8-byte value (for f64 const bits).
pub def wv_le64 (v : I64) : List U8 :=
    let lo : U32 := I64.to_u32 v in
    let hi : U32 := I64.to_u32 (I64.shr v 32i64) in
    List.append (wv_le32 lo) (wv_le32 hi)

/// A function body: locals declaration, code, and the terminating `end`.
/// `locals` is a list of (count, valtype-bytes) pairs.
pub def wv_body (locals : List (Pair I64 (List U8))) (code : List U8) : List U8 :=
    let local_bytes : List U8 :=
        match wv_local_entries locals {
            Pair.pair n entries => List.append (wv_asm_uleb n) entries,
        } in
    let full : List U8 :=
        List.append local_bytes (List.append code (wv_op 0x0Bi64)) in
    wv_prefixed full

/// The locals declaration entries with their count: one walk produces both
/// so `locals` is consumed once (the affine rule).
def wv_local_entries (locals : List (Pair I64 (List U8))) : Pair I64 (List U8) :=
    match locals {
        List.empty => Pair.pair 0i64 List.empty,
        List.cons p rest =>
            match p {
                Pair.pair count ty =>
                    match wv_local_entries rest {
                        Pair.pair n entries =>
                            Pair.pair (I64.add n 1i64)
                                (List.append (List.append (wv_asm_uleb count) ty) entries),
                    },
            },
    }

/// A module from its sections.
pub def wv_module (sections : List (List U8)) : List U8 :=
    List.append wv_magic (wv_concat sections)
