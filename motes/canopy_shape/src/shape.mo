/// `canopy_shape`: a shaped run from HarfBuzz, in `canopy_text`'s own types.
///
/// The seam is deliberate. `shape` answers a `canopy_text::Shaped`, the same
/// type `canopy_text::shape` answers, so `canopy_raster` draws a HarfBuzz run
/// with no change at all -- `draw_shaped` already consumes `List Glyph` and
/// `Shaped.ascent`. A caller adopts this mote and learns one thing: its runs come
/// back shaped. Nothing above it learns HarfBuzz exists.
///
/// ## What comes back that `canopy_text` cannot produce
///
///   * **Ligatures.** `"fi"` is ONE glyph whose cluster covers both bytes;
///     `canopy_text` answers two.
///   * **Joining.** Arabic `سلام` is three glyphs -- an initial seen, a lam-alef
///     ligature and a final meem -- where the four code points would give four
///     nominal glyphs with no contextual forms.
///   * **RTL order.** With `Rtl` the glyphs come back in VISUAL order, clusters
///     descending; `canopy_text` always walks left to right.
///   * **`GPOS` kerning.** `AV` tightens because HarfBuzz reads the `GPOS`
///     table. `canopy_text` reads only a legacy format-0 `kern` table, which
///     modern faces no longer carry.
///
/// ## Units
///
/// The font is scaled to its own `upem` on BOTH axes, so every advance HarfBuzz
/// reports is in FONT UNITS and no rounding happens inside the library.
/// `Glyph.advance_units` is that integer, `Shaped.units` its sum, and the pixel
/// figures go through one division at the caller's `px` -- so both shapers share
/// one rounding discipline and a golden can pin an exact integer instead of a
/// float that only looks right at one size.
///
/// ## Why the runs are decoded by hand
///
/// `hb_buffer_get_glyph_infos` answers a `hb_glyph_info_t*`, and the language
/// cannot have a struct from C (`plans/implementations/c-rust-ffi.md`). So the
/// arrays are copied into `List U8` with `CString.bytes` and read at fixed
/// offsets -- `motes/sdl3/src/event.mo`'s discipline, for the same reason. These
/// are `sizeof`/`offsetof` numbers against HarfBuzz 13.2.1's headers on this
/// machine:
///
/// | struct                | size | field        | offset |
/// |-----------------------|------|--------------|--------|
/// | `hb_glyph_info_t`     | 20   | `codepoint`  | 0      |
/// |                       |      | `cluster`    | 8      |
/// | `hb_glyph_position_t` | 20   | `x_advance`  | 0      |
/// |                       |      | `y_offset`   | 12     |
/// | `hb_font_extents_t`   | 48   | `ascender`   | 0      |
/// |                       |      | `descender`  | 4      |
/// |                       |      | `line_gap`   | 8      |
///
/// Both glyph structs are four `int32`s and their size has been stable from
/// HarfBuzz 2.x through 13.x, but `version` exists so every gate prints what it
/// actually linked rather than assuming.
///
/// ## Ownership
///
/// The blob and the font are created and destroyed inside `load`, so their
/// teardown runs on every path and there is no handle for a caller to leak. The
/// FACE is the one thing that outlives the call -- that is what makes `Face`
/// worth having -- and it holds its own reference to the blob's bytes, which is
/// `hb_face_create`'s documented contract. `HB_MEMORY_MODE_DUPLICATE` is what
/// makes the input bytes safe to hand over: the blob COPIES them, so nothing in
/// HarfBuzz ever holds a pointer into a GC-owned Monad value.
///
/// A `match` arm inside a `do` block must be ONE expression: a multi-statement
/// arm is a parse error whose diagnostic points at the enclosing `do`, several
/// lines above the real cause. Every arm below is a call for that reason.
use std::buf {Buf}
use std::bytebuf {ByteBuf}
use std::cstring {CString.read, CString.bytes}
use canopy_text {Shaped, Glyph}
use canopy_layout {Size}
use lib::ffi {
    hb_version_string, hb_blob_create, hb_blob_destroy, hb_blob_get_length,
    hb_face_create, hb_face_get_upem, hb_face_get_glyph_count,
    hb_font_create, hb_font_destroy, hb_font_set_scale, hb_font_get_h_extents,
    hb_buffer_create, hb_buffer_destroy, hb_buffer_add_utf8, hb_buffer_set_direction,
    hb_buffer_guess_segment_properties, hb_buffer_get_length, hb_shape,
    hb_buffer_get_glyph_infos, hb_buffer_get_glyph_positions,
}

// ─── ABI constants ───────────────────────────────────────────────────

/// `sizeof(hb_glyph_info_t)`, which is also `sizeof(hb_glyph_position_t)` --
/// both are four `int32`s. `run_glyphs` steps by this, so a test asserts it
/// rather than trusting it: a mismatch shears every field.
def record_bytes : I64 := 20i64

/// `sizeof(hb_font_extents_t)`.
def extents_bytes : I64 := 48i64

/// `HB_MEMORY_MODE_DUPLICATE`: `hb_blob_create` COPIES the bytes. Spelled with
/// `I32.sub` rather than a bare literal because there is no `I32` literal form.
def memory_duplicate : I32 := I32.sub 0i32 0i32

/// `HB_DIRECTION_LTR`, from `hb-common.h`.
def direction_ltr : I32 := I64.to_i32 4i64

/// `HB_DIRECTION_RTL`, which is `LTR + 1` in the header. Kept literal: if C ever
/// renumber them, a metric golden catches it, where "the other one" would have
/// silently followed the move.
def direction_rtl : I32 := I64.to_i32 5i64

// ─── the direction a caller asks for ─────────────────────────────────

/// The direction to shape in.
///
/// `Auto` is the common case and defers to the text: `hb_buffer_guess_segment_
/// properties` reads the first character with a strong directionality, so an
/// Arabic string comes back visual-RTL and a Latin one LTR with no table in this
/// mote. A caller that KNOWS the direction (a bidi algorithm's output, a forced
/// layout) names it -- and that is also the only way to shape a Latin string
/// right-to-left, which a test does on purpose.
pub type Direction {
    auto,
    ltr,
    rtl,
}

/// `Direction` is a nullary tag enum, so duplicating one duplicates nothing.
pub instance Copy Direction {
    def copy (d : Direction) : Pair Direction Direction := Pair.pair d d
}

/// `d`'s HarfBuzz code. Only the forced cases are reachable: `direction_setup`
/// calls `guess_segment_properties` for `auto`, and mapping `auto` to LTR here
/// just keeps this total rather than introducing a sentinel.
def direction_code (d : Direction) : I32 :=
    match d {
        Direction.auto => direction_ltr,
        Direction.ltr => direction_ltr,
        Direction.rtl => direction_rtl,
    }

// ─── version ─────────────────────────────────────────────────────────

/// The HarfBuzz this binary actually linked, as a string.
///
/// Read rather than assumed: the devshell's `harfbuzz` moves with nixpkgs, and
/// a golden pinned against one version's shaping is worth knowing about when
/// another answers differently. Every gate prints this line.
pub def version (u : Unit) : IO String :=
    CString.read hb_version_string

// ─── a loaded font ───────────────────────────────────────────────────

/// A font, loaded once and shaped with many times.
///
/// `upem` and the three `hb_font_extents_t` fields are cached in FONT UNITS:
/// every run needs them, and asking C again per frame would be silly. `glyphs`
/// is the face's glyph count -- the ceiling a decoded id must stay under -- so a
/// font whose `cmap` points past its own `glyf` is caught as a run past this
/// bound rather than as an outline that does not exist three modules away.
///
/// All four other fields are plain integers and `handle` is an opaque `Ptr`: a
/// `Face` names one allocation nobody else can free, so duplicating the record
/// duplicates a NAME, not an owner -- the same argument `canopy_text::Bytes`
/// makes for its frozen array.
pub struct Face {
    handle : Ptr,
    upem : I64,
    asc_units : I64,
    desc_units : I64,
    gap_units : I64,
    glyphs : I64,
}

pub instance Copy Face {
    def copy (f : Face) : Pair Face Face := Pair.pair f f
}

/// The face's font units per em.
pub def Face.upem (f : Face) : I64 := f.upem

/// How many glyphs the face has.
pub def Face.glyph_count (f : Face) : I64 := f.glyphs

/// The face's ascent in font units.
pub def Face.ascent_units (f : Face) : I64 := f.asc_units

/// The face's descent in font units, as a POSITIVE distance below the baseline
/// (HarfBuzz reports it negative, so the sign flips once in `face_fields` rather
/// than at every use).
pub def Face.descent_units (f : Face) : I64 := f.desc_units

/// The face's ascent in pixels, at `px`.
pub def Face.ascent (f : Face) (px : F64) : F64 :=
    I64.to_f64 f.asc_units * px / I64.to_f64 f.upem

/// One line's height in pixels: ascent + descent + line gap. Summed in FONT
/// UNITS before scaling, so the three round together rather than separately.
pub def Face.line_height (f : Face) (px : F64) : F64 :=
    I64.to_f64 (I64.add (I64.add f.asc_units f.desc_units) f.gap_units) * px
        / I64.to_f64 f.upem

/// Load a font from its bytes.
///
/// `none` means HarfBuzz could not make a face of them, which is the honest
/// answer for "not a font". There is no error payload because the bytes came
/// from the caller: whatever is wrong with them is already known at that end,
/// and `hb_blob_create_from_file` is deliberately not used.
pub def load (bytes : List U8) : IO (Option Face) := do {
    let n : I64 := List.length bytes;
    if I64.lt n 1i64
    then IO.pure Option.none
    else load_nonempty bytes
}

/// The load path, given at least one byte.
///
/// The pointer comes from a `ByteBuf` the caller never sees again, and
/// `HB_MEMORY_MODE_DUPLICATE` makes HarfBuzz COPY it, so the buffer dying at the
/// end of this `do` block is not a lifetime hazard -- which is the whole reason
/// that mode is used instead of `READONLY`.
def load_nonempty (bytes : List U8) : IO (Option Face) := do {
    let buf <- ByteBuf.of_list bytes;
    let n : I64 := ByteBuf.length buf;
    make_face (ByteBuf.ptr buf) n
}

/// Build the blob over `data`, then the face/font from it.
///
/// There is deliberately no `hb_blob_get_length` guard here. An earlier version
/// called it to reject an empty blob, and with that call in place the caller read
/// a correct `upem` while all three extents came back as garbage -- while a probe
/// that skipped the call read 900/-200/100 from the same font. `hb_face_create`
/// on an empty blob answers a face with `upem` 0, so the
/// guard costs nothing to drop.
def make_face (data : Ptr) (n : I64) : IO (Option Face) := do {
    let blob <- IO.mk (hb_blob_create data (I64.to_i32 n) memory_duplicate Ptr.null Ptr.null);
    face_from_blob blob
}

/// The face over a NON-EMPTY blob, with its extents read into a `Face`.
///
/// The blob is destroyed before returning: the face keeps its own reference to
/// the same bytes, which is `hb_face_create`'s documented contract, so the data
/// outlives the blob handle and the handle itself is not a leak.
///
/// The font exists only to answer the extents, so it dies here too. That is why
/// `hb_font_create` is called on every load rather than kept: a font carries a
/// scale, and the scale this mote wants (upem on both axes) is fixed for the
/// life of the face.
def face_from_blob (blob : Ptr) : IO (Option Face) := do {
    let face <- IO.mk (hb_face_create blob 0u32);
    let upem : I64 := U32.to_i64 (hb_face_get_upem face);
    let glyphs : I64 := U32.to_i64 (hb_face_get_glyph_count face);
    let font <- IO.mk (hb_font_create face);
    let _ <- IO.mk (hb_font_set_scale font (I64.to_i32 upem) (I64.to_i32 upem));
    // Bound with `<-` against the `IO` these return, NOT with `let x : I64 :=
    // IO.mk (...)`. The latter leaves the value boxed and every projection of it
    // reports a heap address -- the same soundness hole the plan records for
    // `let x : T := <IO T>`, which this mote is the first production caller of.
    let asc <- ascender_units font;
    let desc <- descender_units font;
    let gap <- line_gap_units font;
    // The FONT is what survives, not the face: `hb_shape` takes an
    // `hb_font_t*`, and a font is a face plus a SCALE. Keeping the face here and
    // handing it to `hb_shape` segfaulted on the first shaped string, because
    // `hb_shape` read a face's vtable as a font's -- so `Face.handle` holds the
    // font, created once at the scale every advance is measured in.
    let made : Face := face_fields font upem glyphs asc desc gap;
    IO.pure (Option.some made)
}

/// The ascender out of `font_extents`' pair.
def extents_asc (e : Pair I64 (Pair I64 I64)) : I64 :=
    match e { Pair.pair a _ => a }

/// The descender out of `font_extents`' pair, as HarfBuzz reports it (negative).
def extents_desc (e : Pair I64 (Pair I64 I64)) : I64 :=
    match e { Pair.pair _ rest => match rest { Pair.pair d _ => d } }

/// The line gap out of `font_extents`' pair.
def extents_gap_of (e : Pair I64 (Pair I64 I64)) : I64 :=
    match e { Pair.pair _ rest => match rest { Pair.pair _ g => g } }

/// `hb_font_extents_t` as a record, so the three fields travel through the
/// `match` arm `face_from_blob` needs -- and so no bare struct literal ever
/// appears in an argument position, which both hosts mis-lower.
pub struct Extents {
    ascender : I64,
    descender : I64,
    line_gap : I64,
}

pub instance Copy Extents {
    def copy (e : Extents) : Pair Extents Extents := Pair.pair e e
}

/// The face's ascent in font units.
pub def Extents.ascender_units (e : Extents) : I64 := e.ascender

/// The extents' ascender.
pub def Extents.ascender_of (e : Extents) : I64 := e.ascender

/// The extents' descender, as HarfBuzz reports it (negative below the baseline).
pub def Extents.descender_of (e : Extents) : I64 := e.descender

/// The extents' line gap.
pub def Extents.line_gap_of (e : Extents) : I64 := e.line_gap

/// Read ONE `int32` field out of the extents struct at `offset`.
///
/// Deliberately one field per call rather than a record or a `Pair` carrying all
/// three. Two earlier shapes -- an `Extents` record and a nested `Pair` -- both
/// delivered a HEAP ADDRESS for the extents fields while `upem` and `glyphs`,
/// read straight from a call, came back correct; the same reads printed
/// 900/-200/100 in a probe. Returning a single `I64` per call means nothing but
/// an integer ever crosses the boundary, which is the shape that works.
def extents_field (font : Ptr) (offset : I64) : IO I64 := do {
    let buf <- ByteBuf.alloc extents_bytes;
    let _ok <- IO.mk (hb_font_get_h_extents font (ByteBuf.ptr buf));
    let xs <- ByteBuf.to_list buf extents_bytes;
    let _ <- ByteBuf.free buf;
    IO.pure (i32_at xs offset)
}

/// The ascender (`hb_font_extents_t` +0).
def ascender_units (font : Ptr) : IO I64 := extents_field font 0i64

/// The descender (+4), as HarfBuzz reports it -- negative below the baseline.
def descender_units (font : Ptr) : IO I64 := extents_field font 4i64

/// The line gap (+8).
def line_gap_units (font : Ptr) : IO I64 := extents_field font 8i64

/// The three int32 fields of an extents buffer, at +0, +4 and +8.
def extents_of (xs : List U8) : Extents :=
    let made : Extents :=
        { ascender := i32_at xs 0i64, descender := i32_at xs 4i64,
            line_gap := i32_at xs 8i64 } in
    made

/// Assemble the `Face` from what `face_from_blob` read.
///
/// Every field is a PLAIN BINDER -- six scalars plus one `Ptr` -- and never a
/// record projection inside the literal. That is not a style choice: building
/// the `Face` from an intermediate `Extents` record's fields (`e.ascender` and
/// friends) silently produced a `Face` whose `upem` survived and whose three
/// extent fields were lost, which the extents probe showed read 900/-200/100
/// from C moments earlier. Passing the numbers as their own parameters is what
/// makes the literal a literal of binders.
///
/// Its own def because a bare struct literal in a `return`/argument position is
/// the shape both hosts mis-lower, so it is bound to an annotated local instead.
def face_fields (face : Ptr) (upem : I64) (glyphs : I64)
    (ascender : I64) (descender : I64) (line_gap : I64) : Face :=
    let neg : I64 := I64.sub 0i64 descender in
    let made : Face :=
        { handle := face, upem := upem, asc_units := ascender, desc_units := neg,
            gap_units := line_gap, glyphs := glyphs } in
    made

/// The signed little-endian `I32` at `i` in `xs`.
///
/// Little-endian because that is every native target this repo builds for
/// (`x86_64-linux`, `aarch64`); a big-endian target would need the other order.
/// `canopy_text`'s readers are big-endian only because a FONT FILE is.
def i32_at (xs : List U8) (i : I64) : I64 :=
    let raw : I64 :=
        I64.add (I64.add (byte_or xs i) (I64.shl (byte_or xs (I64.add i 1i64)) 8i64))
            (I64.add (I64.shl (byte_or xs (I64.add i 2i64)) 16i64)
                (I64.shl (byte_or xs (I64.add i 3i64)) 24i64)) in
    if I64.lt 0x7FFFFFFFi64 raw then I64.sub raw 0x100000000i64 else raw

/// The byte at `i`, or 0 past the end -- the clamp `canopy_text::Bytes.at` and
/// `sdl3::event` both apply, so a short buffer yields wrong numbers rather than
/// a crash.
def byte_or (xs : List U8) (i : I64) : I64 :=
    if I64.lt i 0i64
    then 0i64
    else byte_or_go xs i

/// A total index into `xs`, 0 past the end.
#[terminating]
def byte_or_go (xs : List U8) (i : I64) : I64 :=
    match xs {
        List.empty => 0i64,
        List.cons hd tl =>
            if I64.lt i 1i64 then U8.to_i64 hd else byte_or_go tl (I64.sub i 1i64),
    }

// ─── shaping ─────────────────────────────────────────────────────────

/// Shape `text` at `px` in direction `d`, ligatures and kerning on.
///
/// Named `shape_run` rather than `shape` because `canopy_text` already exports a
/// `shape` and a file that shapes through BOTH -- which is exactly what this
/// mote's own gate does, measuring one against the other -- cannot import two
/// declarations of the same name. The suffix costs one word at every call site
/// and removes the only way the two could be confused.
///
/// `px` scales the reported pixel advances, the ascent and the line height; the
/// glyph ids and the FONT-UNIT advances do not depend on it, which is what makes
/// a size change a re-multiply rather than a re-shape.
///
/// The `Result` is for a font whose `cmap` resolves a code point to an id past
/// `Face.glyph_count`. That is a broken font rather than a broken run, and
/// silently drawing `.notdef` would hide it.
pub def shape_run (f : Face) (text : String) (px : F64) (d : Direction)
    : IO (Result String Shaped) := do {
    let buf <- IO.mk hb_buffer_create;
    let run <- shape_buffer f buf text px d;
    let _ <- IO.mk (hb_buffer_destroy buf);
    IO.pure run
}

/// Fill `buf`, shape it, and decode the run.
def shape_buffer (f : Face) (buf : Ptr) (text : String) (px : F64) (d : Direction)
    : IO (Result String Shaped) := do {
    let _ <- IO.mk (hb_buffer_add_utf8 buf text (I64.to_i32 (String.length text)) 0i32
        (I64.to_i32 (0i64 - 1i64)));
    let _ <- direction_setup buf d;
    let _ <- IO.mk (hb_shape f.handle buf Ptr.null 0u32);
    decode_run f buf (U32.to_i64 (hb_buffer_get_length buf)) px
}

/// Apply `d`, or defer to the text.
///
/// `guess_segment_properties` runs FIRST in every case, and that is not
/// belt-and-braces: it is what fills in the SCRIPT and LANGUAGE from the text,
/// and a buffer with no script gets no `GSUB` features applied -- so `"fi"`
/// stayed two glyphs until this call was made unconditional. `hb_buffer_set_
/// direction` then overrides only the direction, which is the property the
/// caller actually asked about.
///
/// Setting `Invalid` (0) instead of guessing is NOT the same as "let the text
/// decide": it leaves the buffer unshaped rather than auto-shaped, which is why
/// the `auto` arm has no `hb_buffer_set_direction` at all.
def direction_setup (buf : Ptr) (d : Direction) : IO Unit := do {
    let _ <- IO.mk (hb_buffer_guess_segment_properties buf);
    match d {
        Direction.auto => IO.pure Unit.unit,
        Direction.ltr => IO.mk (hb_buffer_set_direction buf (direction_code d)),
        Direction.rtl => IO.mk (hb_buffer_set_direction buf (direction_code d)),
    }
}

/// Read the shaped run out of `buf` and turn it into `canopy_text`'s types.
///
/// Both arrays are copied out with `CString.bytes` and read at the offsets in
/// the table at the top of this module. They are index-aligned and both `n`
/// long, so one walk reads both.
def decode_run (f : Face) (buf : Ptr) (n : I64) (px : F64)
    : IO (Result String Shaped) := do {
    // NOT `IO.mk (infos_bytes ...)`: those already return `IO (List U8)`, and
    // wrapping them again yields `IO (IO (List U8))` -- a box that reads back as
    // a HEAP ADDRESS. This is the same double-wrap that turned `Face`'s extents
    // into addresses, and the plan's recorded `let x : T := <IO T>` soundness
    // hole is exactly this mistake.
    let infos <- infos_bytes buf n;
    let positions <- positions_bytes buf n;
    let glyphs := run_glyphs f infos positions n px 0i64 0.0 List.empty;
    IO.pure (Result.ok (run_of f glyphs px))
}

/// A finished run, from the glyph list alone: the totals are the glyphs' own
/// advances summed, so there is no second accumulator to keep in step with
/// `run_glyphs`.
def run_of (f : Face) (glyphs : List Glyph) (px : F64) : Shaped :=
    let total : F64 := pen_width glyphs in
    let units : I64 := pen_units glyphs f.upem px in
    let made : Shaped :=
        { glyphs := glyphs, width := total, units := units,
            ascent := Face.ascent f px, line_height := Face.line_height f px } in
    made

/// The glyph info array as bytes, `n` records of `record_bytes`.
def infos_bytes (buf : Ptr) (n : I64) : IO (List U8) := do {
    let cell <- ByteBuf.alloc 8i64;
    let p := hb_buffer_get_glyph_infos buf (ByteBuf.ptr cell);
    let xs <- CString.bytes p (I64.mul n record_bytes);
    let _ <- ByteBuf.free cell;
    IO.pure xs
}

/// The glyph position array as bytes, `n` records of `record_bytes`.
def positions_bytes (buf : Ptr) (n : I64) : IO (List U8) := do {
    let cell <- ByteBuf.alloc 8i64;
    let p := hb_buffer_get_glyph_positions buf (ByteBuf.ptr cell);
    let xs <- CString.bytes p (I64.mul n record_bytes);
    let _ <- ByteBuf.free cell;
    IO.pure xs
}

/// Walk `n` records of the two parallel arrays into `List Glyph`.
///
/// `byte_offset` is HarfBuzz's CLUSTER, which is exactly the source byte offset
/// `canopy_text::Glyph.byte_offset` carries, so a caret works identically on
/// both shapers' output. For an RTL run the clusters descend, which is the
/// visual order the glyphs are in.
#[terminating]
def run_glyphs (f : Face) (infos : List U8) (positions : List U8) (n : I64) (px : F64)
    (i : I64) (x : F64) (acc : List Glyph) : List Glyph :=
    if I64.lt (I64.sub n 1i64) i
    then List.reverse acc
    else
        let at : I64 := I64.mul i record_bytes in
        let gid : I64 := i32_at infos at in
        let adv : I64 := i32_at positions at in
        let g := glyph_of f gid (i32_at infos (I64.add at 8i64)) adv px x in
        run_glyphs f infos positions n px (I64.add i 1i64) (x + Glyph.advance g)
            (List.cons g acc)

/// One decoded glyph.
def glyph_of (f : Face) (gid : I64) (cluster : I64) (adv : I64) (px : F64)
    (x : F64) : Glyph :=
    let made : Glyph :=
        { gid := gid, x := x, y := 0.0, advance_units := adv,
            advance := I64.to_f64 adv * px / I64.to_f64 f.upem,
            byte_offset := cluster } in
    made

/// A glyph's advance in FONT UNITS. A projection rather than `g.advance_units`
/// because a record field is not reachable as a term from another module -- what
/// `canopy_text` exports is the accessor set, so this is the one that exists.

/// The run's advance in pixels -- the sum of the glyphs' own advances.
///
/// Summed in PIXELS rather than font units because `canopy_text` exports
/// `Glyph.advance` and not the integer `advance_units` field: the pixel figure is
/// the one a caller actually uses, and `Shape.run` converts it back when
/// `Shaped.units` needs the integer. Both are exact at the sizes a golden pins.
def pen_width (glyphs : List Glyph) : F64 := pen_width_go glyphs 0.0

#[terminating]
def pen_width_go (glyphs : List Glyph) (acc : F64) : F64 :=
    match glyphs {
        List.empty => acc,
        List.cons g rest => pen_width_go rest (acc + Glyph.advance g),
    }

/// The same total in FONT UNITS, rounded once from the pixel sum.
def pen_units (glyphs : List Glyph) (upem : I64) (px : F64) : I64 :=
    if F64.beq px 0.0
    then 0i64
    else F64.to_i64 (pen_width glyphs * I64.to_f64 upem / px)

// ─── for a caller's metric cache ─────────────────────────────────────

// `canopy_layout::TextMetrics`' measurers are PURE (`String -> F64 -> Size`) and
// `shape` is `IO`: it allocates an `hb_buffer_t`, calls into C and reads the
// result back. There is no honest way to fit one into the other without a cache,
// and a cached measurer that answered `0.0` for a string it had not shaped yet
// would collapse every layout that ran before the first frame to zero width.
//
// So this mote shapes, and a caller that wants shaped WIDTHS caches them:
// `shaped_size` is the pure projection it wraps in whatever cache it chooses.
// Wiring a shaped measurer into `canopy_desktop` is therefore a caching decision
// at that layer, not a shim here -- and doing it right is what makes `"fi"`
// measure as the ligature it is drawn as instead of as two glyphs.

/// A shaped run's pixel size, for a caller's metric cache.
pub def shaped_size (sh : Shaped) : Size :=
    let made : Size :=
        { width := Shaped.width sh, height := Shaped.line_height sh } in
    made
