/// Text editing: the state machine behind `text_input`.
///
/// A text field is the one widget whose behaviour cannot be read off its
/// arguments. A caret moves, a selection extends, Backspace deletes the character
/// before it or the whole selection, Home jumps to the start of the line, and
/// every one of those has to land on a UTF-8 boundary or the next render draws
/// half a character. That is a state machine, and putting it in a pure module
/// with `String`-in/`String`-out functions is what makes it testable without a
/// window, a keyboard or a clock.
///
/// ## Offsets are BYTE offsets, kept on boundaries
///
/// `String.slice` and `String.drop` are byte-oriented (AGENTS.md says so, and the
/// rasterizer's `shape` walks bytes), so a caret is a byte offset. Every motion
/// below is expressed in whole UTF-8 characters -- `prev_boundary`/`next_boundary`
/// walk one code point at a time -- so the invariant "the caret is on a boundary"
/// holds after any key, and a test pins it over multi-byte text.
///
/// ## What is here and what is not
///
/// Here: the caret and selection model, and the edit each key performs. Not here:
/// which KEY means which edit, which is `canopy::keys` (a portable key name from a
/// shell), and what a click at a pixel means, which needs the font's advance
/// widths and so is the widget's business with a `TextMetrics` in hand
/// (`canopy_widgets`' `caret_at_x`).
use canopy_layout {Size, TextMetrics}
use lib::widget {WidgetState}

/// A text field's editing state: the value, and the caret/selection pair.
///
/// Separating the value from `WidgetState` is deliberate: the VALUE is the app's
/// (it arrives and leaves through `Msg`), and the caret is the runtime's. An
/// `Edit` below therefore takes and returns both.
pub struct Field {
    value : String,
    state : WidgetState,
}

/// `Field` is `Copy`: a `String` (an immutable pointer) and a `WidgetState`.
pub instance Copy Field {
    def copy (f : Field) : Pair Field Field := Pair.pair f f
}

/// The value and the caret/selection it is being edited at.
pub def Field.of_state (value : String) (s : WidgetState) : Field :=
    let f : Field := { value := value, state := s } in f

/// A field with its caret at the end of `value`, which is the shape a caller
/// starts from when the model has a value and the runtime has no state yet.
pub def Field.of_value (value : String) : Field :=
    Field.of_state value (WidgetState.text_initial value)

pub def Field.value (f : Field) : String := f.value
pub def Field.state (f : Field) : WidgetState := f.state
pub def Field.caret (f : Field) : I64 := f.state.caret

/// The selected text, or `""` when nothing is selected.
///
/// `WidgetState.sel_start s`, not `f.state.sel_start`: `x.y.z` on a struct is a
/// CHAIN of field reads, so a def named `WidgetState.sel_start` cannot be reached
/// by dotting onto the record that holds a `WidgetState`.
pub def Field.selection (f : Field) : String :=
    let s : WidgetState := f.state in
    let a : I64 := WidgetState.sel_start s in
    let b : I64 := WidgetState.sel_end s in
    String.slice f.value a (I64.sub b a)

/// Whether `f` has a non-empty selection.
pub def Field.has_selection (f : Field) : Bool := WidgetState.has_selection f.state

// ═══ UTF-8 boundaries ═══

/// The width in bytes of the code point starting at `b`.
///
/// The same table `init/src/string.mo`'s `utf8_lead_width` uses: a lead byte's
/// high bits say how many continuation bytes follow. A continuation byte or an
/// invalid lead answers 1, so a malformed string still advances rather than
/// looping -- a text editor that hangs on bad text is worse than one that shows
/// a replacement.
pub def utf8_width (b : U8) : I64 :=
    let n : I64 := U8.to_i64 b in
    if I64.lt n 128i64
    then 1i64
    else if n < 224i64
    then 2i64
    else if n < 240i64
    then 3i64
    else if n < 248i64
    then 4i64
    else 1i64

/// The lead byte of the character starting at `i`, or 0 past the end.
def byte_at (s : String) (i : I64) : U8 :=
    match String.get s i {
        Option.some b => b,
        Option.none => U8.sub 0u8 0u8,
    }

/// The byte offset of the character boundary after `i`, clamped to `limit`.
///
/// `limit` is the string's length: a caret at the end stays at the end.
pub def next_boundary (s : String) (i : I64) (limit : I64) : I64 :=
    if Bool.not (I64.lt i limit)
    then limit
    else
        let w : I64 := utf8_width (byte_at s i) in
        let j : I64 := I64.add i w in
        if I64.gt j limit then limit else j

/// The byte offset of the character boundary before `i`, clamped to 0.
///
/// Walks BACK over continuation bytes (`10xxxxxx`), so a caret placed mid-sequence
/// by an out-of-band edit still lands on a boundary.
#[terminating]
pub def prev_boundary (s : String) (i : I64) : I64 :=
    if Bool.not (I64.gt i 0i64)
    then 0i64
    else
        let j : I64 := I64.sub i 1i64 in
        let b : I64 := U8.to_i64 (byte_at s j) in
        if I64.beq (I64.and b 192i64) 128i64 then prev_boundary s j else j

/// `i` snapped DOWN to the nearest boundary at or before it. What a click that
/// landed mid-character becomes.
#[terminating]
pub def snap_back (s : String) (i : I64) : I64 :=
    if Bool.not (I64.gt i 0i64)
    then 0i64
    else
        let b : I64 := U8.to_i64 (byte_at s i) in
        if I64.beq (I64.and b 192i64) 128i64 then snap_back s (I64.sub i 1i64) else i

/// How many characters `s` holds -- what a caret column means to a user.
#[terminating]
pub def char_count_from (s : String) (i : I64) (n : I64) : I64 :=
    let len : I64 := String.length s in
    if Bool.not (I64.lt i len)
    then n
    else char_count_from s (next_boundary s i len) (I64.add n 1i64)

/// How many characters `s` holds.
pub def char_count (s : String) : I64 := char_count_from s 0i64 0i64

// ═══ Insertion and deletion ═══

/// `f` with `text` inserted at its caret, replacing any selection.
///
/// The caret ends after the inserted text and the selection collapses, which is
/// what every editor does: typing over a selection replaces it.
pub def insert (f : Field) (text : String) : Field :=
    let st : WidgetState := f.state in
    let a : I64 := WidgetState.sel_start st in
    let b : I64 := WidgetState.sel_end st in
    replace_range f a b text

/// `f` with its selection deleted, or the character BEFORE the caret when
/// nothing is selected. What Backspace does.
pub def backspace (f : Field) : Field :=
    if Field.has_selection f
    then delete_selection f
    else
        let at : I64 := f.state.caret in
        let from : I64 := prev_boundary f.value at in
        replace_range f from at ""

/// `f` with its selection deleted, or the character AFTER the caret when nothing
/// is selected. What Delete does.
pub def delete_forward (f : Field) : Field :=
    if Field.has_selection f
    then delete_selection f
    else
        let len : I64 := String.length f.value in
        let at : I64 := f.state.caret in
        let to : I64 := next_boundary f.value at len in
        replace_range f at to ""

/// `f` with its selection replaced by the empty string.
pub def delete_selection (f : Field) : Field :=
    let st : WidgetState := f.state in
    let a : I64 := WidgetState.sel_start st in
    let b : I64 := WidgetState.sel_end st in
    replace_range f a b ""

/// `f.value` with `[from, to)` replaced by `text`, the caret at `from` plus the
/// text's length.
def replace_range (f : Field) (from : I64) (to : I64) (text : String) : Field :=
    let head : String := String.slice f.value 0i64 from in
    let tail : String := String.drop to f.value in
    let value : String := String.concat (String.concat head text) tail in
    let at : I64 := I64.add from (String.length text) in
    let s : WidgetState := { f.state with caret := at, anchor := at } in
    Field.of_state value s

// ═══ Motion ═══

/// The caret `delta` characters from where it is, selection collapsed. What the
/// arrow keys do without Shift.
pub def move (f : Field) (delta : I64) : Field :=
    let to : I64 := advance f.value f.state.caret delta in
    let s : WidgetState := { f.state with caret := to, anchor := to } in
    Field.of_state f.value s

/// The caret `delta` characters from where it is with the ANCHOR held. What the
/// arrow keys do with Shift: the selection grows or shrinks from the anchor.
pub def extend (f : Field) (delta : I64) : Field :=
    let to : I64 := advance f.value f.state.caret delta in
    let s : WidgetState := { f.state with caret := to } in
    Field.of_state f.value s

/// The caret to the start of the value, selection collapsed (Home).
pub def to_start (f : Field) : Field :=
    let s : WidgetState := { f.state with caret := 0i64, anchor := 0i64 } in
    Field.of_state f.value s

/// The caret to the end of the value, selection collapsed (End).
pub def to_end (f : Field) : Field :=
    let len : I64 := String.length f.value in
    let s : WidgetState := { f.state with caret := len, anchor := len } in
    Field.of_state f.value s

/// Select everything (Cmd/Ctrl-A).
pub def select_all (f : Field) : Field :=
    let len : I64 := String.length f.value in
    let s : WidgetState := { f.state with caret := len, anchor := 0i64 } in
    Field.of_state f.value s

/// The caret `delta` characters from `from`, without leaving the string.
///
/// One character at a time in the direction of travel, so a huge `delta` (a click
/// far past the end, an End key on a long value) walks to the boundary rather than
/// computing an offset that might land mid-character.
#[terminating]
pub def advance (s : String) (from : I64) (delta : I64) : I64 :=
    advance_go s (String.length s) from delta

#[terminating]
def advance_go (s : String) (limit : I64) (at : I64) (delta : I64) : I64 :=
    if I64.beq delta 0i64
    then at
    else
        let step : I64 := if I64.gt delta 0i64 then 1i64 else I64.neg 1i64 in
        let next : I64 :=
            if I64.gt delta 0i64
            then next_boundary s at limit
            else prev_boundary s at in
        if I64.beq next at
        then at
        else advance_go s limit next (I64.sub delta step)

// ═══ Pointer to caret ═══
//
// Which CHARACTER a click at a pixel means needs the font's advances, so it lives
// here (with a `TextMetrics`) rather than in the key state machine.

/// The byte offset the nearest character boundary to `x` names.
///
/// `x` is field-local (the field's left edge is 0). A click past the end puts the
/// caret at the end; a click before the start puts it at 0. Each step measures the
/// prefix up to the NEXT boundary and compares against the midpoint, so a click
/// half-way across a glyph picks the nearer side rather than always snapping left.
pub def caret_at_x (s : String) (m : TextMetrics) (px : F64) (x : F64) : I64 :=
    if F64.gt 0.0 x then 0i64 else caret_walk s m px x 0i64

#[terminating]
def caret_walk (s : String) (m : TextMetrics) (px : F64) (x : F64) (i : I64) : I64 :=
    let len : I64 := String.length s in
    if Bool.not (I64.lt i len)
    then len
    else
        let j : I64 := next_boundary s i len in
        let wi : F64 := TextMetrics.prefix m s px i in
        let wj : F64 := TextMetrics.prefix m s px j in
        let mid : F64 := (wi + wj) / 2.0 in
        if F64.gt x mid
        then (if Bool.not (I64.lt j len) then len else caret_walk s m px x j)
        else i

/// The horizontal scroll a field needs so `caret` stays visible in `width`.
///
/// Zero when the value fits; otherwise at most `text_width - width + 4`, so there
/// is always a little air after the caret rather than it sitting on the rim.
pub def text_offset (value : String) (m : TextMetrics) (px : F64) (width : F64)
    (caret : I64) : F64 :=
    let text_size : Size := TextMetrics.size_of m value px in
    let caret_x : F64 := TextMetrics.prefix m value px caret in
    let max_off : F64 := F64.max 0.0 (text_size.width - width) in
    let want : F64 := caret_x - (width - 4.0) in
    if F64.gt want max_off then max_off else if F64.gt 0.0 want then 0.0 else want
