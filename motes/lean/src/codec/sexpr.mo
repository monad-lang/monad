/// S-expressions: the wire format between Lean and this kernel.
///
/// ## Why s-expressions, and why hand-rolled
///
/// The plan's Phase-4 sketch read `.olean` directly -- a compacted binary
/// region with Lean's private serialization. That is a large amount of
/// fragile code to reproduce, and an error in it looks like a kernel
/// disagreement rather than a decoder bug. Instead the Lean-side exporter
/// (`lean/`, run under the real Lean toolchain) loads the `.olean`, walks the
/// environment, and prints declarations as TEXT. This module reads that text.
///
/// The reader is hand-rolled over `String` rather than built on `parsec`: the
/// kernel's whole value is being an independent second opinion, and every
/// dependency is another thing that could share a bug with the compiler it is
/// checking. `parsec` is this repo's own parser (used by `lang/`), so reusing
/// it would make the codec's mistakes correlated with the front end's. The
/// grammar is small enough that a hand-written reader is the cheaper safety.
///
/// ## The format
///
/// A minimal, unambiguous s-expression dialect:
///
///   * `(` ... `)` a list;
///   * an ATOM is a run of non-space, non-paren, non-quote characters;
///   * `"..."` a quoted atom, with `\"` and `\\` escapes -- needed because a
///     `Name` component or a `Nat` literal can be empty or contain spaces;
///   * `,` and whitespace between elements are ignored, and `;` starts a
///     comment running to end of line.
///
/// Every declaration is ONE line (`codec/decl.mo` guarantees no newlines
/// inside a `repr`), so the CLI can stream declarations with `IO.read_line`
/// and never has to read a whole multi-megabyte export into memory -- which
/// matters because the compiled backend's whole-file read fails past 64 KiB.
///
/// Depends on the prelude only.
use std::list {}

/// A parsed s-expression.
pub type Sexpr {
    /// `(...)`: a list, in source order.
    sx_list (items : List Sexpr),
    /// A bare atom (`Sort`, `0`, `imax`).
    sx_atom (text : String),
    /// A quoted atom, kept distinct so a WRITER can re-quote exactly what was
    /// quoted. Nothing in the grammar depends on the distinction.
    sx_quoted (text : String),
}

pub instance Copy Sexpr {
    def copy (s : Sexpr) : Pair Sexpr Sexpr := Pair.pair s s
}

/// A parse failure: the byte offset and what was expected.
pub struct SexprError {
    at : I64,
    what : String,
}

pub instance Copy SexprError {
    def copy (e : SexprError) : Pair SexprError SexprError := Pair.pair e e
}

pub def SexprError.to_string (e : SexprError) : String :=
    match e {
        { at, what } =>
            String.concat "sexpr: " (String.concat what (String.concat " at byte " (I64.to_string at))),
    }

/// Build a `SexprError`. A named constructor rather than a struct literal at
/// each site: a struct's fields are not reachable by plain names outside its
/// own module, and four literals repeating the shape is four places to update.
def fail_at (at : I64) (what : String) : SexprError :=
    { at := at, what := what }

/// Parse EVERYTHING in `s` as a sequence of top-level s-expressions.
pub def parse_all (s : String) : Result SexprError (List Sexpr) :=
    parse_all_at s 0i64 List.empty

/// The driver: skip whitespace and comments, then read one form, until the
/// input is exhausted.
///
/// `#[terminating]`: the index strictly increases on every recursive call (the
/// `skip_ws` and `parse_one` calls both advance it past at least the character
/// they looked at), which the termination checker cannot see through two
/// functions -- so the annotation states the measure.
#[terminating]
def parse_all_at (s : String) (i : I64) (acc : List Sexpr) : Result SexprError (List Sexpr) :=
    let j : I64 := skip_ws s i in
    match String.get s j {
        Option.none => Result.ok (List.reverse acc),
        Option.some _ =>
            match parse_one s j {
                Result.err e => Result.err e,
                Result.ok r =>
                    match r {
                        Pair.pair form next => parse_all_at s next (List.cons form acc),
                    },
            },
    }

/// Skip whitespace, commas and `;` comments. Returns the first index that is
/// not skippable, which may be the input's length.
///
/// A `;` consumes to end of line HERE rather than being reported as skippable,
/// which is the difference between a comment and a bug: a "keep going one byte"
/// answer from the caller would skip the `;` and then read the comment text as
/// atoms.
#[terminating]
def skip_ws (s : String) (i : I64) : I64 :=
    match String.get s i {
        Option.none => i,
        Option.some b => skip_ws_at s i (U8.to_i64 b),
    }

/// The skip decision, taking the byte as an `I64` so it is named once.
#[terminating]
def skip_ws_at (s : String) (i : I64) (n : I64) : I64 :=
    match I64.beq n 59i64 {
        true => skip_ws s (skip_to_eol s i),
        false =>
            match I64.beq n 32i64 {
                true => skip_ws s (I64.add i 1i64),
                false =>
                    match I64.beq n 9i64 {
                        true => skip_ws s (I64.add i 1i64),
                        false =>
                            match I64.beq n 10i64 {
                                true => skip_ws s (I64.add i 1i64),
                                false =>
                                    match I64.beq n 13i64 {
                                        true => skip_ws s (I64.add i 1i64),
                                        false =>
                                            match I64.beq n 44i64 {
                                                true => skip_ws s (I64.add i 1i64),
                                                false => i,
                                            },
                                    },
                            },
                    },
            },
    }

/// The index of the newline that ends the line containing `i` (the input's
/// length when there is none).
#[terminating]
def skip_to_eol (s : String) (i : I64) : I64 :=
    match String.get s i {
        Option.none => i,
        Option.some b =>
            if U8.beq b 10u8
            then I64.add i 1i64
            else skip_to_eol s (I64.add i 1i64),
    }

/// Whitespace and the `,` separator. `;` is handled by `skip_ws` itself.
def is_semicolon (b : U8) : Bool :=
    U8.beq b 59u8

def is_ws (b : U8) : Bool :=
    let n : I64 := U8.to_i64 b in
    if I64.beq n 32i64 then true
    else if I64.beq n 9i64 then true
    else if I64.beq n 10i64 then true
    else if I64.beq n 13i64 then true
    else if I64.beq n 44i64 then true
    else false

/// Read one form starting at `i` (which must not be whitespace). Returns the
/// form and the index just past it.
#[terminating]
def parse_one (s : String) (i : I64) : Result SexprError (Pair Sexpr I64) :=
    match String.get s i {
        Option.none => Result.err (fail_at i "unexpected end of input"),
        Option.some b => parse_one_at s i (U8.to_i64 b),
    }

/// The dispatch on the byte at `i`, taking it as an `I64` so each comparison
/// names it once (`U8` is affine).
#[terminating]
def parse_one_at (s : String) (i : I64) (n : I64) : Result SexprError (Pair Sexpr I64) :=
    match I64.beq n 40i64 {
        true => parse_list s (I64.add i 1i64) List.empty,
        false =>
            match I64.beq n 34i64 {
                true => parse_quoted s (I64.add i 1i64) "",
                false =>
                    match I64.beq n 41i64 {
                        true => Result.err (fail_at i "unexpected close paren"),
                        false => parse_atom s i i,
                    },
            },
    }

/// A list: forms until `)`. Accumulated reversed, reversed once at the end.
#[terminating]
def parse_list (s : String) (i : I64) (acc : List Sexpr) : Result SexprError (Pair Sexpr I64) :=
    let j : I64 := skip_ws s i in
    match String.get s j {
        Option.none => Result.err (fail_at j "unterminated list"),
        Option.some b =>
            if U8.beq b 41u8
            then Result.ok (Pair.pair (sx_list (List.reverse acc)) (I64.add j 1i64))
            else
                match parse_one s j {
                    Result.err e => Result.err e,
                    Result.ok r =>
                        match r {
                            Pair.pair form next => parse_list s next (List.cons form acc),
                        },
                },
    }

/// A quoted atom, with `\"` and `\\` unescaped and any other backslash kept
/// literally (a `Name` component may contain a backslash from `Name.encode`).
#[terminating]
def parse_quoted (s : String) (i : I64) (acc : String) : Result SexprError (Pair Sexpr I64) :=
    match String.get s i {
        Option.none => Result.err (fail_at i "unterminated string"),
        Option.some b =>
            let n : I64 := U8.to_i64 b in
            match I64.beq n 34i64 {
                true => Result.ok (Pair.pair (sx_quoted acc) (I64.add i 1i64)),
                false => parse_quoted_more s i n acc,
            },
    }

/// A non-quote byte inside a quoted atom: a backslash starts an escape, any
/// other byte is taken literally. Split out so `parse_quoted`'s arm is a single
/// comparison and this one names the byte ONCE (`U8` is affine, so two `beq`
/// tests on the same binding are a diagnostic).
#[terminating]
def parse_quoted_more (s : String) (i : I64) (n : I64) (acc : String) : Result SexprError (Pair Sexpr I64) :=
    match I64.beq n 92i64 {
        true => parse_quoted_escape s (I64.add i 1i64) acc,
        false => parse_quoted s (I64.add i 1i64) (String.concat acc (String.slice s i 1i64)),
    }

/// An escaped byte that is neither a quote nor a control character: `\\` is one
/// backslash, and any other byte keeps BOTH the backslash and the byte, so
/// `Name.encode`'s `\#` survives.
#[terminating]
#[terminating]
def parse_quoted_escape_keep (s : String) (i : I64) (n : I64) (acc : String) : Result SexprError (Pair Sexpr I64) :=
    match I64.beq n 92i64 {
        true => parse_quoted s (I64.add i 1i64) (String.concat acc (bs 92u8)),
        false =>
            parse_quoted s (I64.add i 1i64)
                (String.concat acc (String.concat (bs 92u8) (String.slice s i 1i64))),
    }

/// The byte after a backslash.
///
/// `\"` and `\\` are the quote and the backslash; `\n`, `\t` and `\r` are the
/// control characters, which the writer MUST escape because the format is one
/// declaration per line and a raw newline inside a string literal would split a
/// declaration in two. Any other escaped byte keeps its backslash, so
/// `Name.encode`'s `\#` survives unchanged.
#[terminating]
def parse_quoted_escape (s : String) (i : I64) (acc : String) : Result SexprError (Pair Sexpr I64) :=
    match String.get s i {
        Option.none => Result.err (fail_at i "unterminated escape"),
        Option.some b =>
            let n : I64 := U8.to_i64 b in
            if I64.beq n 34i64
            then parse_quoted s (I64.add i 1i64) (String.concat acc (bs 34u8))
            else if I64.beq n 92i64
            then parse_quoted s (I64.add i 1i64) (String.concat acc (bs 92u8))
            else if I64.beq n 110i64
            then parse_quoted s (I64.add i 1i64) (String.concat acc (bs 10u8))
            else if I64.beq n 116i64
            then parse_quoted s (I64.add i 1i64) (String.concat acc (bs 9u8))
            else if I64.beq n 114i64
            then parse_quoted s (I64.add i 1i64) (String.concat acc (bs 13u8))
            else parse_quoted_escape_keep s i n acc,
    }

/// A bare atom: from `start` to the first delimiter.
#[terminating]
def parse_atom (s : String) (start : I64) (i : I64) : Result SexprError (Pair Sexpr I64) :=
    match String.get s i {
        Option.none => Result.ok (Pair.pair (sx_atom (String.slice s start (I64.sub i start))) i),
        Option.some b =>
            if is_delim b
            then Result.ok (Pair.pair (sx_atom (String.slice s start (I64.sub i start))) i)
            else parse_atom s start (I64.add i 1i64),
    }

/// A one-byte string from a byte. Used instead of a string literal anywhere the
/// text is a `"` or a `\\`: Monad's string literals have no `\"` escape, so a
/// literal quoting must be built from bytes.
def bs (b : U8) : String :=
    String.from_list (List.cons b List.empty)

def is_delim (b : U8) : Bool :=
    let n : I64 := U8.to_i64 b in
    if I64.beq n 32i64 then true
    else if I64.beq n 9i64 then true
    else if I64.beq n 10i64 then true
    else if I64.beq n 13i64 then true
    else if I64.beq n 40i64 then true
    else if I64.beq n 41i64 then true
    else if I64.beq n 44i64 then true
    else if I64.beq n 34i64 then true
    else if I64.beq n 59i64 then true
    else false

// ─── Writing ─────────────────────────────────────────────────────────

/// Render an s-expression. Atoms are written bare when they cannot be
/// misread, quoted otherwise -- which is what makes the writer's output
/// re-readable by `parse_all`.
#[partial]
pub def Sexpr.to_string (s : Sexpr) : String :=
    match s {
        sx_list items => String.concat "(" (String.concat (write_all items) ")"),
        sx_atom text => written_atom text,
        sx_quoted text => quoted text,
    }

/// An atom that might need quoting. Its own def so `to_string`'s arms are one
/// call each -- a `match` arm whose body is a `match` with a continuation does
/// not parse in this grammar.
def written_atom (text : String) : String :=
    write_atom text

/// An atom is written bare when it cannot be misread, and quoted otherwise --
/// which is exactly the condition that makes the writer's output re-readable by
/// `parse_all`.
def write_atom (text : String) : String :=
    match atom_needs_quotes text {
        true => quoted text,
        false => text,
    }

/// Render a list's elements, single-space separated.
///
/// A `write_all`/`write_head` pair CANNOT work here: the two are mutually
/// recursive, Monad's termination checker rejects that, and `#[terminating]`
/// would be a false claim because neither argument is a subterm of the other.
/// So the separator policy lives in the two defs below, each of which recurses
/// on its own `items` directly.
def write_all (items : List Sexpr) : String :=
    match items {
        List.empty => "",
        List.cons first rest => String.concat (Sexpr.to_string first) (space_join rest),
    }

/// Every remaining element preceded by one space.
def space_join (items : List Sexpr) : String :=
    match items {
        List.empty => "",
        List.cons first rest => String.concat " " (String.concat (Sexpr.to_string first) (space_join rest)),
    }

/// Whether an atom must be quoted to survive a round trip: empty, or
/// containing a delimiter.
def atom_needs_quotes (t : String) : Bool :=
    String.is_empty t || atom_has_delim t 0i64

#[terminating]
def atom_has_delim (t : String) (i : I64) : Bool :=
    match String.get t i {
        Option.none => false,
        Option.some b =>
            match is_delim b {
                true => true,
                false => atom_has_delim t (I64.add i 1i64),
            },
    }

/// A byte inside a quoted atom that is not a closing quote.
#[terminating]
def quoted_body_more (t : String) (i : I64) (n : I64) (acc : String) : String :=
    match I64.beq n 92i64 {
        true => quoted_body t (I64.add i 1i64) (String.concat acc (bs 92u8)),
        false => quoted_body_ctrl t i n acc,
    }

/// The control characters, written as escapes. A raw newline inside a quoted
/// atom would split a declaration across two lines, which the one-per-line
/// format cannot survive.
#[terminating]
def quoted_body_ctrl (t : String) (i : I64) (n : I64) (acc : String) : String :=
    match I64.beq n 10i64 {
        true => quoted_body t (I64.add i 1i64) (String.concat acc "\\n"),
        false =>
            match I64.beq n 9i64 {
                true => quoted_body t (I64.add i 1i64) (String.concat acc "\\t"),
                false =>
                    match I64.beq n 13i64 {
                        true => quoted_body t (I64.add i 1i64) (String.concat acc "\\r"),
                        false => quoted_body t (I64.add i 1i64) (String.concat acc (String.slice t i 1i64)),
                    },
            },
    }

/// Quoted form, escaping `"`, `\\` and the control characters.
def quoted (t : String) : String :=
    let q : String := bs 34u8 in
    String.concat q (String.concat (quoted_body t 0i64 "") q)

#[terminating]
def quoted_body (t : String) (i : I64) (acc : String) : String :=
    match String.get t i {
        Option.none => acc,
        Option.some b =>
            let n : I64 := U8.to_i64 b in
            match I64.beq n 34i64 {
                true => quoted_body t (I64.add i 1i64) (String.concat acc "\\\\"),
                false => quoted_body_more t i n acc,
            },
    }
