/// The byte-level scanners: trivia, identifiers, numbers, strings, hashes.
///
/// `plans/library-ideas/css.md` §"Parsing" (Phase 1).
///
/// ## The cursor is `parsec`'s `Text`, not a `Css.Cursor` struct
///
/// The plan sketches `Css.Cursor { source, at }`. This file does not build it, because
/// `motes/parsec` already ships exactly that abstraction with the one property this mote
/// needs: `Text` keeps the *current suffix* alongside the absolute byte offset, so
/// advancing is a pointer add and the only O(n) operation is one `String.slice` at a
/// token boundary. A second cursor type would have had to re-earn
/// `Text.of_string`'s single `strlen` and `Input.input_scan`'s monomorphic-per-cursor
/// loop, and the two would then have to be kept in step.
///
/// The `Cursor.*` helpers below are therefore THIN aliases for the plan's vocabulary
/// (`Cursor.peek`, `Cursor.advance`, `Cursor.slice`) over `Text`; they exist so the
/// declaration parser reads in the plan's terms and so a future real `Cursor` is a
/// change to this file alone. `Cursor` itself is a `def ... : Type`, not a `type ... :=`
/// alias -- Monad has no type-alias syntax (measured: `pub type Cursor := Text` is
/// `expected '(' at 47:18`).
///
/// ## Why this is not parsec combinators
///
/// `motes/markdown/mote.toml` records the measurement: a stylesheet is a shape with many
/// failing alternatives at `{`, `;` and `:`, and the combinators' `alt` pays a `strlen`
/// per failed branch. Every scanner here is one `Input.input_scan` run plus one slice,
/// which is one allocation per token and linear in the sheet. What this file keeps from
/// the plan's parsec split is the division of labour: parsec owns the CURSOR (`Text`,
/// `Input`), this file owns the CSS token classes.
///
/// ## The compiled `String.get` rule
///
/// `String.get s i` for `i != 0` is O(i) in a compiled binary (`memchr` for the
/// terminator, `runtime/src/runtime_core.c`). Every loop here therefore works on the
/// SUFFIX under the cursor -- `Input.input_head` (the offset-0 read, the cheap one) plus
/// `Input.input_advance` (a pointer add) -- and never indexes into the whole source.
/// `Input.input_scan` is the same rule pushed into the instance: one call per run, not
/// one per byte.
///
/// ## Termination
///
/// Each loop is self-tail-recursive in ONE def, because `apply_self_tco`
/// (`codegen/src/emit.mo`) rewrites only self-recursion into a loop. Splitting a skip
/// into a mutual `loop`/`check` pair is exactly what blew the 8 MB stack in
/// `parsec::combinators`' history (`combinators.mo`'s `take_while` note). Where a def
/// descends through a native (`String.drop`, `Input.input_advance`) the structural
/// checker cannot see the measure, so the attribute is `#[terminating]` -- never
/// `#[partial]`: the measure is a byte offset towards the end of the input, or a list
/// tail, and it is real.
use std::list {}
use std::derive {derive_beq}
use parsec {Text}
use parsec::input {Input}
use parsec::input {Text.of_string, Text.at_offset}
use parsec::char_preds {is_digit_byte, is_space_byte}
use lib::value {Component}

// ═══ The cursor ═══

/// A read position in a sheet.
///
/// The plan's `Css.Cursor`, built ON `parsec`'s `Text` rather than beside it: `Text` is
/// the suffix plus the absolute offset, which is what makes advancing a pointer add and
/// every position question a field read. Wrapping it (one extra field, no allocation)
/// keeps the plan's vocabulary -- `Cursor.peek`, `Cursor.advance`, `Cursor.slice` -- while
/// leaving the O(1) machinery where parsec already proved it.
#[derive BEq]
pub struct Cursor {
    /// The parsec cursor: the source suffix from the current position, plus the offset.
    inner : Text,
}

pub instance Copy Cursor {
    def copy (c : Cursor) : Pair Cursor Cursor := Pair.pair c c
}

/// `Cursor` satisfies `Input` by DELEGATING to the `Text` inside it.
///
/// Not optional plumbing: `Input.input_scan` and friends are CLASS methods, so calling one
/// through a cursor whose type has no instance fails at CODEGEN with
/// "no instance found for `parsec.input::Input.input_scan`" while `monad check` is perfectly
/// clean -- measured, not assumed. Every field below is one call on `c.inner`, so the
/// delegation costs a field read and keeps the monomorphic-per-cursor loop in `Text`'s own
/// instance (the property that makes scanning linear).
pub instance Input Cursor {
    def input_len (c : Cursor) : I64 := Input.input_len c.inner
    def input_offset (c : Cursor) : I64 := Input.input_offset c.inner
    def input_head (c : Cursor) : Option U8 := Input.input_head c.inner
    def input_byte_at (n : I64) (c : Cursor) : Option U8 := Input.input_byte_at n c.inner
    def input_advance (n : I64) (c : Cursor) : Cursor :=
        let next : Cursor := { inner := Input.input_advance n c.inner } in next
    def input_slice (n : I64) (c : Cursor) : Cursor :=
        let window : Cursor := { inner := Input.input_slice n c.inner } in window
    def input_scan (pred : U8 -> Bool) (c : Cursor) : I64 := Input.input_scan pred c.inner
    def input_text (n : I64) (c : Cursor) : String := Input.input_text n c.inner
    def input_starts_with (lit : String) (c : Cursor) : Bool :=
        Input.input_starts_with lit c.inner
}

/// A cursor at the start of a whole stylesheet.
pub def Cursor.of (source : String) : Cursor :=
    let c : Cursor := { inner := Text.of_string source } in c

/// A cursor with nothing behind it at absolute byte `off` -- what an error carries when
/// the caller has an offset but no suffix (the `parsec::core` contract).
pub def Cursor.at (off : I64) : Cursor :=
    let c : Cursor := { inner := Text.at_offset off } in c

/// The cursor's absolute byte offset in its source. A field read, never a `strlen`.
pub def Cursor.offset (c : Cursor) : I64 := Input.input_offset c.inner

/// How many bytes are left under the cursor.
pub def Cursor.remaining (c : Cursor) : I64 := Input.input_len c.inner

/// Whether the cursor is at the end of its region.
pub def Cursor.at_end (c : Cursor) : Bool := Input.at_end c.inner

/// The byte under the cursor, or `none` at the end. O(1) in a compiled binary: it is the
/// offset-0 read that skips the `memchr`.
pub def Cursor.peek (c : Cursor) : Option U8 := Input.input_head c.inner

/// The cursor moved forward `n` bytes, clamped to its region.
pub def Cursor.advance (c : Cursor) (n : I64) : Cursor :=
    let next : Cursor := { inner := Input.input_advance n c.inner } in next

/// The next `n` bytes as a `String`, clamped.
pub def Cursor.text (c : Cursor) (n : I64) : String := Input.input_text n c.inner

/// Whether the bytes under the cursor are exactly `lit`.
pub def Cursor.starts_with (lit : String) (c : Cursor) : Bool :=
    Input.input_starts_with lit c.inner

/// The source text between two cursors from the same source.
///
/// The plan's `Cursor.slice`. It slices the SUFFIX at `from` (not the whole source at
/// `from`'s offset), so the result is exactly the token and nothing is copied twice. A
/// reversed pair answers `""` rather than reading backwards.
pub def Cursor.slice (from : Cursor) (to : Cursor) : String :=
    let n : I64 := I64.sub (Cursor.offset to) (Cursor.offset from) in
    if I64.lt n 0i64 then "" else Cursor.text from n

// ═══ Byte classes ═══
//
// CSS's own classes, not Monad's. `parsec::char_preds`' `is_ident_char_byte` is
// ASCII-alphanumeric-or-underscore; a CSS ident additionally takes `-`, so `oak-btn` and
// `--oak-space` (and a leading `-webkit-flex`) scan as one token instead of three. Every
// class is ASCII, so a UTF-8 lead or continuation byte fails all of them and a scan stops
// at a character boundary rather than splitting a character -- the argument
// `take_while_byte`'s own note makes.

/// Whitespace as CSS defines it: space, tab, newline, carriage return. Not `\f` or `\v`,
/// which CSS does not treat as whitespace.
pub def is_css_space (b : U8) : Bool := is_space_byte b

/// A CSS ident START byte: a letter, `_`, or `-`.
///
/// `-` is here because `--custom` and `-webkit-` both begin with it; `token_ident` refuses
/// a LONE `-` separately, so a stray dash never becomes a component.
pub def is_ident_start (b : U8) : Bool :=
    let n : I64 := U8.to_i64 b in
    if I64.beq n 45i64 then true
    else if I64.beq n 95i64 then true
    else if I64.lt n 65i64 then false
    else if I64.gt n 122i64 then false
    else if I64.gt n 90i64 then I64.gt n 96i64
    else true

/// A CSS ident CONTINUE byte: a start byte or a digit.
pub def is_ident_char (b : U8) : Bool :=
    if is_ident_start b then true else is_digit_byte b

/// A byte that may appear in a NUMBER's source spelling: a digit, `.`, `-`, `+`, `e`, `E`.
///
/// Deliberately loose, and validated by `token_number` rather than by this predicate: the
/// component keeps the SOURCE TEXT (`Component.comp_number`), so the only question here is
/// where the token ends, never what it means. `1e-3`, `.5em` and `0.8125em` all scan whole.
pub def is_number_char (b : U8) : Bool :=
    if is_digit_byte b then true
    else
        let n : I64 := U8.to_i64 b in
        if I64.beq n 46i64 then true
        else if I64.beq n 45i64 then true
        else if I64.beq n 43i64 then true
        else if I64.beq n 101i64 then true
        else I64.beq n 69i64

/// A byte that terminates an unquoted atom: whitespace, the declaration grammar's
/// punctuation (`;`, `{`, `}`), a string's quote, a function's `(`/`)`, a `,` (its own
/// component -- see `Component.comp_comma`), a `!` (`!important`), and the comment
/// opener's `/`.
pub def is_atom_stop (b : U8) : Bool :=
    if is_space_byte b then true
    else
        let n : I64 := U8.to_i64 b in
        if I64.beq n 59i64 then true
        else if I64.beq n 123i64 then true
        else if I64.beq n 125i64 then true
        else if I64.beq n 40i64 then true
        else if I64.beq n 41i64 then true
        else if I64.beq n 44i64 then true
        else if I64.beq n 34i64 then true
        else if I64.beq n 39i64 then true
        else if I64.beq n 33i64 then true
        else I64.beq n 47i64

// ═══ Trivia ═══

/// The cursor past every whitespace byte and `/* … */` comment.
///
/// One self-tail-recursive def, so a compiled skip is a loop for any input. An
/// UNTERMINATED comment leaves the cursor at its `/*` (`skip_comment`'s note), which
/// `at_unterminated_comment` lets the caller report at that exact offset -- skipping to
/// end-of-input would lose the position.
#[terminating]
pub def skip_trivia (c : Cursor) : Cursor :=
    match Cursor.peek c {
        Option.none => c,
        Option.some b =>
            if is_css_space b then skip_trivia (Cursor.advance c 1i64)
            else if Cursor.starts_with "/*" c then skip_comment_trivia (Cursor.advance c 2i64) c
            else c,
    }

/// A closed comment continues the trivia scan; an UNCLOSED one ENDS it, at the `/*`.
///
/// This split is not stylistic. `skip_comment` hands back the opening cursor when the input
/// ends first, so writing `skip_trivia (skip_comment body c)` makes `c` unchanged on that path
/// and the skip loops forever -- which is exactly what it did (a test run that never returned
/// rather than one that failed). Stopping is also the honest answer: `/* oops` has no trivia to
/// skip past, and `at_unterminated_comment` is what tells the caller why.
#[terminating]
pub def skip_comment_trivia (body : Cursor) (begin_at : Cursor) : Cursor :=
    let closed : Cursor := skip_comment body begin_at in
    if I64.beq (Cursor.offset closed) (Cursor.offset begin_at)
    then begin_at
    else skip_trivia closed

/// The cursor past the `*/` closing a comment whose body starts at `body`.
///
/// `begin_at` is the cursor AT the `/*`, handed back unchanged when the input ends first.
/// Keeping the scanner TOTAL (rather than a `Result`) is what lets `skip_trivia` stay the
/// one trivia entry point; the caller detects the case with `at_unterminated_comment` and
/// reports it with a real position.
#[terminating]
pub def skip_comment (body : Cursor) (begin_at : Cursor) : Cursor :=
    if Cursor.at_end body then begin_at
    else if Cursor.starts_with "*/" body then Cursor.advance body 2i64
    else skip_comment (Cursor.advance body 1i64) begin_at

/// Whether `c` sits at a `/*` that no `*/` closes -- i.e. `skip_trivia` stopped at a
/// comment it could not finish.
pub def at_unterminated_comment (c : Cursor) : Bool :=
    match Cursor.peek c {
        Option.none => false,
        Option.some _ => Cursor.starts_with "/*" c,
    }

// ═══ Tokens ═══

/// A run of ident bytes under the cursor, as a `String`. `""` when there is none.
///
/// `Input.input_scan` runs the loop inside the cursor's own instance, so this is one call
/// plus one slice per token, not one call per byte.
pub def scan_ident (c : Cursor) : String :=
    Cursor.text c (Input.input_scan is_ident_char c)

/// An ident under the cursor, or `""` when no ident starts here.
///
/// `-` alone is refused: it starts an ident so `--custom` scans whole, but CSS reads a
/// bare `-` as the start of a number or as an error, and accepting it would turn a stray
/// dash into a component that re-renders as a word.
pub def token_ident (c : Cursor) : String :=
    let run : String := scan_ident c in
    if String.beq run "-" then ""
    else if String.is_empty run then ""
    else
        match String.get run 0i64 {
            Option.some first => if is_ident_start first then run else "",
            Option.none => "",
        }

/// A number run under the cursor, in its SOURCE SPELLING, or `""`.
///
/// `0.8125em`, `.5e-3` and `100` all come back byte for byte, because
/// `Component.comp_number` keeps the text and the printer writes it straight back -- that
/// is the round-trip property the value model is founded on. The shape check is structural
/// rather than a full CSS numeric grammar: a run must contain a digit, or the loose
/// `is_number_char` would turn a bare `.` into a number.
pub def token_number (c : Cursor) : String :=
    let run : String := Cursor.text c (Input.input_scan is_number_char c) in
    if has_digit run then run else ""

/// Whether `s` holds a digit.
#[terminating]
pub def has_digit (s : String) : Bool :=
    if String.is_empty s then false
    else
        match String.get s 0i64 {
            Option.some b =>
                if is_digit_byte b then true else has_digit (String.drop 1i64 s),
            Option.none => false,
        }

/// The bytes after a `#`, up to an atom stop.
///
/// The `#` itself is consumed by the caller and is not part of the value: the printer
/// re-adds it (`render.mo`'s `comp_hash` arm), which is what makes `#fff` round-trip.
pub def scan_hash (c : Cursor) : String :=
    Cursor.text c (Input.input_scan is_ident_char c)

/// An unquoted atom: every byte up to `is_atom_stop`.
///
/// This is the arm that carries value text the component model has no constructor for --
/// `*` in `calc(var(--x) * 2)`, `>` in a font shorthand, `#` inside an unquoted URL. It is
/// what lets the model stay small while the printer stays total: an atom this mote does
/// not understand is still reproduced verbatim, the same choice `Rule.selectors` makes for
/// a selector it cannot parse.
pub def scan_atom (c : Cursor) : String :=
    Cursor.text c (Input.input_scan (fn b => Bool.not (is_atom_stop b)) c)

/// A quoted string under the cursor: its quotes REMOVED and its escapes resolved, together
/// with the cursor past the closing quote. `none` when no quote opens here, or when the
/// string never closes.
pub def token_string (c : Cursor) : Option (Pair String Cursor) :=
    match Cursor.peek c {
        Option.none => Option.none,
        Option.some quote_byte => open_string c quote_byte,
    }

/// The "a string opens here" arm of `token_string`.
///
/// A separate def for the same reason `parsec::number`'s `number_body_out` is one: a
/// `match` binder is typed by the constructor's payload variable, so the affine walk sees
/// `quote_byte : A` rather than `U8` and treats a second mention as an affine use. A
/// parameter declared `(quote_byte : U8)` is `Copy`, and the warning disappears without
/// asserting anything untrue.
#[terminating]
pub def open_string (c : Cursor) (quote_byte : U8) : Option (Pair String Cursor) :=
    if is_quote quote_byte
    then string_body (Cursor.advance c 1i64) quote_byte List.empty
    else Option.none

/// Whether `b` opens and closes a CSS string.
pub def is_quote (b : U8) : Bool :=
    let n : I64 := U8.to_i64 b in
    if I64.beq n 34i64 then true else I64.beq n 39i64

/// The body of a string whose opening quote is `quote_byte`, from `c`.
///
/// The pieces are accumulated reversed (so the loop is self-tail-recursive: one frame per
/// byte) and joined once; they are `String`s rather than `U8`s because an escape
/// contributes more than one byte (`\a` is a newline).
#[terminating]
pub def string_body (c : Cursor) (quote_byte : U8) (chars : List String) : Option (Pair String Cursor) :=
    match Cursor.peek c {
        Option.none => Option.none,
        Option.some b => string_body_byte c quote_byte chars b,
    }

/// One byte of a string body, with the byte TYPED (`U8` is `Copy`, so it may be read
/// more than once) -- see `open_string`'s note on match binders.
#[terminating]
pub def string_body_byte (c : Cursor) (quote_byte : U8) (chars : List String) (b : U8) : Option (Pair String Cursor) :=
    if U8.beq b quote_byte then string_done c chars
    else if U8.beq b 92u8 then string_escape (Cursor.advance c 1i64) quote_byte chars
    else if U8.beq b 10u8 then Option.none
    else string_body (Cursor.advance c 1i64) quote_byte (List.cons (Cursor.text c 1i64) chars)

/// An escaped byte: `\a` is a newline, `\A` a space, `\`+newline vanishes as a line
/// continuation, and any other escaped byte stands for itself.
///
/// A CSS HEX escape (`\201C`) would additionally consume up to six hex digits and one
/// trailing space; this mote keeps the run as literal text after the backslash instead of
/// guessing. That is a documented gap rather than a silent one -- the text still
/// round-trips, since the printer re-escapes only `"` and `\` (`render.mo`) -- and the
/// decoded form is Phase 3's `simple_attr` work.
#[terminating]
pub def string_escape (c : Cursor) (quote_byte : U8) (chars : List String) : Option (Pair String Cursor) :=
    match Cursor.peek c {
        Option.none => Option.none,
        Option.some b => escape_step c quote_byte chars b,
    }

/// The escaped byte, typed -- `\<newline>` is a line continuation and vanishes.
#[terminating]
pub def escape_step (c : Cursor) (quote_byte : U8) (chars : List String) (b : U8) : Option (Pair String Cursor) :=
    if U8.beq b 10u8 then string_body (Cursor.advance c 1i64) quote_byte chars
    else escape_char b c quote_byte chars

/// What one non-newline escape contributes.
#[terminating]
pub def escape_char (b : U8) (c : Cursor) (quote_byte : U8) (chars : List String) : Option (Pair String Cursor) :=
    let n : I64 := U8.to_i64 b in
    if I64.beq n 97i64 then string_body (Cursor.advance c 1i64) quote_byte (List.cons "\n" chars)
    else if I64.beq n 65i64 then string_body (Cursor.advance c 1i64) quote_byte (List.cons " " chars)
    else string_body (Cursor.advance c 1i64) quote_byte (List.cons (Cursor.text c 1i64) chars)

/// The finished string and the cursor past its closing quote.
#[terminating]
pub def string_done (c : Cursor) (chars : List String) : Option (Pair String Cursor) :=
    Option.some (Pair.pair (String.concat_all (List.reverse chars)) (Cursor.advance c 1i64))

// ═══ Components ═══

/// Whether the cursor has reached a byte a component list must not consume.
///
/// `!` is a stop so `!important` is the declaration grammar's business, not a value
/// atom's; the same predicate then serves a rule body (`}`), an at-rule prelude and a
/// function's argument list (`)`), which is why there is one scanner rather than three.
pub def at_value_end (c : Cursor) : Bool :=
    match Cursor.peek c {
        Option.none => true,
        Option.some b => is_value_stop b,
    }

/// A byte that ends a component list: `;`, `{`, `}`, `)`, `!` and `:`.
///
/// `:` is here for a diagnosis rather than for grammar: CSS allows a colon inside a VALUE only
/// within a function (`url(http://…)`), so a top-level colon after a value run means a missing
/// semicolon. Without this stop, `color: red background: blue` parses as one declaration whose
/// value is `red background : blue` -- printed back as `red background : blue`, which is neither
/// what was written nor a declaration any browser would honour. Stopping turns the same input
/// into "expected `;`" AT the offending colon, which is the diagnostic the author needs.
pub def is_value_stop (b : U8) : Bool :=
    let n : I64 := U8.to_i64 b in
    if I64.beq n 59i64 then true
    else if I64.beq n 125i64 then true
    else if I64.beq n 123i64 then true
    else if I64.beq n 41i64 then true
    else if I64.beq n 33i64 then true
    else I64.beq n 58i64

/// One component at `c`, if a component starts there.
///
/// The order is the CSS tokenizer's and is load-bearing: a number is tried before an ident
/// (so `1fr` is not an ident), a `#` and a quote before anything else, and a function is
/// recognised by scanning the ident and then looking for `(`.
#[terminating]
pub def read_component (c : Cursor) : Option (Pair Component Cursor) :=
    match Cursor.peek c {
        Option.none => Option.none,
        Option.some b => component_byte c b,
    }

/// Which reader a lead byte selects, in the CSS tokenizer's order.
#[terminating]
pub def component_byte (c : Cursor) (b : U8) : Option (Pair Component Cursor) :=
    if U8.beq b 35u8 then hash_component c
    else if is_quote b then string_component c
    else if starts_number c then number_component c
    else ident_or_function c

/// A `#`-token as a component.
pub def hash_component (c : Cursor) : Option (Pair Component Cursor) :=
    let after : Cursor := Cursor.advance c 1i64 in
    let name : String := scan_hash after in
    if String.is_empty name then Option.none
    else
        Option.some
            (Pair.pair (Component.comp_hash name) (Cursor.advance after (String.length name)))

/// A quoted string as a component. `none` for an unterminated string, which the
/// declaration parser reports at the opening quote_byte.
pub def string_component (c : Cursor) : Option (Pair Component Cursor) :=
    match token_string c {
        Option.some pair =>
            match pair {
                Pair.pair value next => Option.some (Pair.pair (Component.comp_string value) next),
            },
        Option.none => Option.none,
    }

/// Whether a NUMBER starts at `c`.
///
/// A leading `-`, `+` or `.` is a number only when a digit follows it, which is the check
/// that keeps `-webkit-flex` an ident and a lone `-` an error rather than a number.
pub def starts_number (c : Cursor) : Bool :=
    match Cursor.peek c {
        Option.none => false,
        Option.some b => lead_byte_starts_number c b,
    }

/// Whether the lead byte `b` starts a number, with the byte typed.
#[terminating]
pub def lead_byte_starts_number (c : Cursor) (b : U8) : Bool :=
    if is_digit_byte b then true
    else if is_sign_or_dot b then digit_after_one (Cursor.advance c 1i64)
    else false

/// Whether `b` is `-`, `+` or `.`.
pub def is_sign_or_dot (b : U8) : Bool :=
    let n : I64 := U8.to_i64 b in
    if I64.beq n 45i64 then true
    else if I64.beq n 43i64 then true
    else I64.beq n 46i64

/// Whether a digit is the first byte under `c`.
pub def digit_after_one (c : Cursor) : Bool :=
    match Cursor.peek c {
        Option.none => false,
        Option.some b => is_digit_byte b,
    }

/// A number, with its unit folded in, as one component.
///
/// A DIMENSION (`0.8125em`, `1fr`) and a PERCENTAGE (`100%`) keep their source spelling
/// whole: splitting the number from its unit would render `100%` as `100 %`, and the
/// printer's contract is that a value re-renders as it was written. The unit is either an
/// ident run or a single `%`.
pub def number_component (c : Cursor) : Option (Pair Component Cursor) :=
    let run : String := token_number c in
    if String.is_empty run then Option.none
    else dimension_component c (String.length run)

/// A number run plus the unit that follows it, if any.
pub def dimension_component (c : Cursor) (digits : I64) : Option (Pair Component Cursor) :=
    let after : Cursor := Cursor.advance c digits in
    match Cursor.peek after {
        Option.none =>
            Option.some (Pair.pair (Component.comp_number (Cursor.text c digits)) after),
        Option.some b =>
            if U8.beq b 37u8
            then
                Option.some
                    (Pair.pair (Component.comp_number (Cursor.text c (I64.add digits 1i64)))
                        (Cursor.advance after 1i64))
            else unit_component c digits after,
    }

/// The ident-run arm of `dimension_component`.
pub def unit_component (c : Cursor) (digits : I64) (after : Cursor) : Option (Pair Component Cursor) :=
    let unit : String := scan_ident after in
    if String.is_empty unit
    then Option.some (Pair.pair (Component.comp_number (Cursor.text c digits)) after)
    else
        let whole : String := Cursor.text c (I64.add digits (String.length unit)) in
        Option.some
            (Pair.pair (Component.comp_number whole) (Cursor.advance after (String.length unit)))

/// An ident, or a `name(...)` function whose arguments are components. Anything else is an
/// atom.
#[terminating]
pub def ident_or_function (c : Cursor) : Option (Pair Component Cursor) :=
    let name : String := token_ident c in
    if String.is_empty name then atom_component c
    else
        let after : Cursor := Cursor.advance c (String.length name) in
        match Cursor.peek after {
            Option.some b =>
                if U8.beq b 40u8 then function_component name (Cursor.advance after 1i64)
                else Option.some (Pair.pair (Component.comp_ident name) after),
            Option.none => Option.some (Pair.pair (Component.comp_ident name) after),
        }

/// `name(...)`: the argument list scanned as components, then the closing `)`.
///
/// `url(...)` is the one token-model special case (see `url_component`); everything else
/// converges on `general_function`. A missing `)` answers `none`, so the caller reports a
/// syntax error instead of accepting a truncated value.
#[terminating]
pub def function_component (name : String) (args_at : Cursor) : Option (Pair Component Cursor) :=
    if String.beq (String.to_lowercase name) "url" then url_component args_at
    else general_function name args_at

/// The general `name(args)` reader: components, then `)`.
#[terminating]
pub def general_function (name : String) (args_at : Cursor) : Option (Pair Component Cursor) :=
    let scanned : Pair (List Component) Cursor := read_components args_at List.empty in
    match scanned {
        Pair.pair args after => close_function name args after,
    }

/// Close a function call at `after`: one `)` or nothing.
#[terminating]
pub def close_function (name : String) (args : List Component) (after : Cursor) : Option (Pair Component Cursor) :=
    match Cursor.peek after {
        Option.none => Option.none,
        Option.some b =>
            if U8.beq b 41u8
            then
                Option.some
                    (Pair.pair (Component.comp_function name args) (Cursor.advance after 1i64))
            else Option.none,
    }

/// A `url(...)` argument, kept as ONE bare string component.
///
/// The printer emits `url` arguments unquoted (`render.mo`'s `render_url_args`), so
/// `url("a.css")` and `url(a.css)` converge on the same bytes after one round-trip. The
/// argument is read as raw text up to `)` rather than as components: a URL holds `/`, `:`,
/// `#`, `?` and `%`, none of which a component list can carry without inventing
/// constructors for them.
#[terminating]
pub def url_component (args_at : Cursor) : Option (Pair Component Cursor) :=
    let spaced : Cursor := skip_trivia args_at in
    match Cursor.peek spaced {
        Option.none => Option.none,
        Option.some b =>
            if is_quote b then url_quoted spaced
            else url_bare spaced List.empty,
    }

/// A quoted `url("…")` argument.
#[terminating]
pub def url_quoted (c : Cursor) : Option (Pair Component Cursor) :=
    match token_string c {
        Option.none => Option.none,
        Option.some pair =>
            match pair {
                Pair.pair value next => close_url (skip_trivia next) value,
            },
    }

/// Close `url(...)` at `at`, with `value` as its single argument.
#[terminating]
pub def close_url (at : Cursor) (value : String) : Option (Pair Component Cursor) :=
    match Cursor.peek at {
        Option.none => Option.none,
        Option.some b =>
            if U8.beq b 41u8
            then
                Option.some
                    (Pair.pair
                        (Component.comp_function "url"
                            (List.cons (Component.comp_string value) List.empty))
                        (Cursor.advance at 1i64))
            else Option.none,
    }

/// A bare `url(…)` argument: every byte up to `)`.
#[terminating]
pub def url_bare (c : Cursor) (chars : List String) : Option (Pair Component Cursor) :=
    match Cursor.peek c {
        Option.none => Option.none,
        Option.some b =>
            if U8.beq b 41u8
            then close_url c (String.concat_all (List.reverse chars))
            else url_bare (Cursor.advance c 1i64) (List.cons (Cursor.text c 1i64) chars),
    }

/// An unquoted atom as an ident component.
#[terminating]
pub def atom_component (c : Cursor) : Option (Pair Component Cursor) :=
    let atom : String := scan_atom c in
    if String.is_empty atom then Option.none
    else
        Option.some
            (Pair.pair (Component.comp_ident atom) (Cursor.advance c (String.length atom)))

// ═══ The component list ═══

/// Every component from `c` up to `at_value_end`, and the cursor where the list stopped.
///
/// Trivia is skipped BEFORE each token and never after the last one, so the returned cursor
/// is the value's real end -- what lets the declaration parser look straight at `;`, `}` or
/// `!`. Total: a component that cannot be read stops the list rather than failing, so the
/// caller's own grammar decides what the leftover bytes mean (which is how `color red;`
/// produces a "expected `:`" at `red` rather than a value error).
///
/// A `,` is a COMPONENT here (`Component.comp_comma`), not a list separator: CSS comma lists
/// nest (a function's arguments and a top-level value list both use them), and one leaf
/// serves both readers while the printer owns the spacing. See `value.mo`'s `comp_comma`
/// note.
///
/// Self-tail-recursive through the native cursor advance, and the offset check is what
/// makes progress a fact rather than an assumption: a component reader that consumed nothing
/// cannot loop.
#[terminating]
pub def read_components (c : Cursor) (acc : List Component) : Pair (List Component) Cursor :=
    let at : Cursor := skip_trivia c in
    if at_value_end at then Pair.pair (List.reverse acc) at
    else read_component_at at acc

/// One step of `read_components`: a `,` or an ordinary token.
#[terminating]
pub def read_component_at (at : Cursor) (acc : List Component) : Pair (List Component) Cursor :=
    match Cursor.peek at {
        Option.none => Pair.pair (List.reverse acc) at,
        Option.some b =>
            if is_comma_byte b
            then read_components (Cursor.advance at 1i64) (List.cons Component.comp_comma acc)
            else component_step at acc,
    }

/// The ordinary-token arm of `read_component_at`.
#[terminating]
pub def component_step (at : Cursor) (acc : List Component) : Pair (List Component) Cursor :=
    match read_component at {
        Option.none => Pair.pair (List.reverse acc) at,
        Option.some pair => component_landed at acc pair,
    }

/// One component landed: continue, or stop if it consumed nothing (which cannot happen,
/// and is checked so that it CANNOT: a reader that answered without advancing would
/// otherwise loop forever).
#[terminating]
pub def component_landed
    (at : Cursor) (acc : List Component) (pair : Pair Component Cursor)
    : Pair (List Component) Cursor :=
    match pair {
        Pair.pair comp after => landed_from at acc comp after,
    }

/// The destructured arm of `component_landed`. A `Pair.pair` match binder is typed by the
/// payload variable (so `after : B`, read twice, is an affine warning); a TYPED parameter
/// is `Cursor`, which is `Copy` and may be read freely.
#[terminating]
pub def landed_from
    (at : Cursor) (acc : List Component) (comp : Component) (after : Cursor)
    : Pair (List Component) Cursor :=
    if I64.lt (Cursor.offset after) (Cursor.offset at)
    then Pair.pair (List.reverse acc) at
    else read_components after (List.cons comp acc)

/// Whether `b` is a `,`.
pub def is_comma_byte (b : U8) : Bool :=
    let n : I64 := U8.to_i64 b in
    I64.beq n 44i64
