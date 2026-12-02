/// The wire format's lexical layer: one NDJSON line in, one `Json` value out.
///
/// ## What the arena actually feeds a checker
///
/// `lean4export` output, format 3.1.0: one JSON object per line, the first
/// being a `meta` header to skip. Names, levels and expressions live in three
/// INDEPENDENT interning namespaces (`in` / `il` / `ie`), so a line either
/// DEFINES an entry at an index or REFERENCES indices defined on earlier lines.
/// That schema is `wire/parse.mo`'s job; this module only turns a line into a
/// `Json` and locates fields, so the two concerns can be tested apart.
///
/// ## Why `json` may lex a line here, given the independence rule
///
/// The kernel's value is being an independent second opinion, and `codec/
/// sexpr.mo`'s header makes the right argument for not reusing this repo's
/// parser: a decoder bug shared with the front end would be invisible. That
/// argument is about the SCHEMA, and it still holds -- `wire/parse.mo` decides
/// every key, every index and every kernel value the bytes become.
///
/// It is not an argument for re-deriving UTF-8 escape handling. `motes/json` is
/// a general JSON reader with no `lang` dependency (`init`, `std`, `parsec`,
/// `serde`), and `\uXXXX` decoding is exactly where a hand-rolled reader gets
/// subtly wrong answers rather than failing loudly -- and a wrong STRING is a
/// wrong `Name`, which is a wrong term. So: borrow the lexer, own the schema.
///
/// Depends on `json` and the prelude.
use json::json {
    Json, Json.parse, Json.get_object, Json.object_get
}
use std::map {BTreeMap}

/// Why a line could not be read. Both kinds are the export's fault, not the
/// kernel's, and both must reach the CLI as a DECLINE (exit 2) rather than a
/// crash: the arena scores "other" the way it scores a decline but records the
/// noise, and a malformed line is not evidence about the kernel either way.
pub type WireError {
    /// The line is not a JSON object at all (truncation, an unescaped byte,
    /// the `meta` header arriving where a declaration was expected).
    malformed (detail : String),
    /// The line is JSON but not the shape the format requires: a missing key,
    /// or a value of the wrong kind (`"ie"` where an integer belongs).
    shape (detail : String),
}

/// The message, without the kind. The CLI prefixes the kind, so a decline's
/// one-line report says which of the two happened.
pub def WireError.detail (e : WireError) : String :=
    match e {
        malformed d => d,
        shape d => d,
    }

pub def WireError.to_string (e : WireError) : String :=
    match e {
        malformed d => String.concat "malformed: " d,
        shape d => String.concat "shape: " d,
    }

/// Read one line as a JSON object.
///
/// A blank line is an error rather than a skip: the format is one object per
/// line with no blank separators, so a blank line means the stream is
/// truncated or mis-split, and silently continuing would turn a truncated
/// export into an ACCEPT -- the one direction this program must never fail in.
pub def parse_line (line : String) : Result WireError Json :=
    match Json.parse line {
        Result.err e => Result.err (malformed (Json.ParseError.to_string e)),
        Result.ok j =>
            match Json.get_object j {
                Result.err _ => Result.err (shape "line is not a JSON object"),
                Result.ok o => Result.ok (object o),
            },
    }

/// A line read as an object. `Json.get_object` again, so callers do not have
/// to know that `parse_line` already unwrapped it.
pub def as_object (j : Json) : Result WireError (BTreeMap String Json) :=
    match Json.get_object j {
        Result.err e => Result.err (shape e),
        Result.ok o => Result.ok o,
    }
