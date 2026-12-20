/// The HTML parser: source text to `Html.Node`.
///
/// `plans/library-ideas/xml-html-parser-serializer.md` Phase 4, the HTML half. The grammar is the
/// plan's HTML MVP, and the property worth stating first is what it REFUSES:
///
///   * SUPPORTED -- elements with explicit close tags, the HTML5 void-element list (parsed as void
///     without requiring a trailing `/`), raw-text elements (`script`/`style`, whose content is
///     captured verbatim up to the matching close tag), double/single/unquoted and boolean
///     attributes, case-insensitive tag and attribute names (normalised to lowercase), a leading
///     `<!DOCTYPE ...>` stored verbatim, comments, and the five predefined references.
///   * REFUSED, as a `Result.err` rather than a silent misparse -- implicit tag closing
///     (`<p>a<p>b`), a close tag that does not match the open one, a tag left open at end of input,
///     and character references outside the predefined five.
///
/// ## Why a cursor of its own rather than `parsec`'s `Text`
///
/// This follows the decision `motes/css/src/lex.mo` records: a recursive-descent grammar wants
/// `peek`/`advance`/`starts_with` at a position, and `parsec`'s combinators are
/// continuation-passing, which reads badly for tree construction. `HtmlCursor` WRAPS parsec's
/// `Text` rather than replacing it, so the cheap primitive is still parsec's -- `Text` is a suffix
/// plus an absolute offset, which makes `advance` a pointer move and the offset every error carries
/// a field read -- and `Input HtmlCursor` is delegated, so a combinator can be mixed in later
/// without a second cursor type.
///
/// Walking advances a cursor one byte at a time and never indexes the source: a compiled
/// `String.get s i` for `i != 0` costs a `strlen` (`init/src/string.mo:57`), so an indexed scan is
/// quadratic, while `String.drop 1` on the cursor's suffix is a pointer add.
///
/// ## Why the result is a tree and not an arena
///
/// `Html.Node` is the SHARED type -- `oak` builds it and `markdown` produces it -- so this parser
/// must produce it too. Flattening into an arena is a CONSUMER's concern (understory's `Markup`
/// module does exactly that for the document type its stages walk); doing it here would force every
/// other consumer to un-flatten.
///
/// ## Bounded work
///
/// `default_depth_limit` is threaded and checked on ELEMENT nesting. Past the limit the parse
/// answers `err_unsupported` at the offending `<`, not a stack overflow: `html_element` recurses
/// through its children and cannot be a loop tail call, because the close tag is checked on the way
/// out. It is the same hazard `css/src/parse/rule.mo`'s own `default_depth_limit` records for
/// at-rules.
///
/// ## Names
///
/// `HtmlCursor` and the `html_*` helpers are deliberately not the bare `Cursor`/`skip_space`/
/// `is_space` that `motes/css/src/lex.mo` declares. Both motes are loaded into one program by every
/// consumer of this one (understory imports `css` and `xml_html`), and a second bare `Cursor` in
/// whole-program scope is the documented hazard (`products/understory-architecture.md` S9 gap 9).
use init::string {}
use parsec::input {Input, Text}
use parsec::input {Text.of_string}
use parsec::char_preds {is_space_byte}
use lib::html {Html.Attr, Html.Node, Html.ParseError}

/// How deeply elements may nest before the parse refuses.
///
/// 64, the same default `css` gives at-rule nesting, and for the same reason: element nesting is
/// real recursion, and a generated or hostile document must not be able to exhaust the native
/// stack. Past the limit the answer is `err_unsupported`, which a caller can tell from "this is not
/// HTML at all".
pub def default_depth_limit : I64 := 64i64

// ═══ The cursor ═══

/// A position in the source: parsec's `Text` (a suffix plus its absolute offset), wrapped so this
/// module names its own primitives.
pub struct HtmlCursor {
    inner : Text,
}

pub instance Copy HtmlCursor {
    def copy (c : HtmlCursor) : Pair HtmlCursor HtmlCursor := Pair.pair c c
}

/// `HtmlCursor` satisfies `Input` by DELEGATING to the `Text` inside it.
///
/// Not optional plumbing: `Input`'s methods are CLASS methods, so using one through a type with no
/// instance fails at CODEGEN ("no instance found for `parsec.input::Input.input_scan`") while
/// `monad check` stays clean -- measured in `motes/css/src/lex.mo`, which this mirrors. Each field
/// is one call on `c.inner`, so the delegation costs a field read.
pub instance Input HtmlCursor {
    def input_len (c : HtmlCursor) : I64 := Input.input_len c.inner
    def input_offset (c : HtmlCursor) : I64 := Input.input_offset c.inner
    def input_head (c : HtmlCursor) : Option U8 := Input.input_head c.inner
    def input_byte_at (n : I64) (c : HtmlCursor) : Option U8 := Input.input_byte_at n c.inner
    def input_advance (n : I64) (c : HtmlCursor) : HtmlCursor :=
        let next : HtmlCursor := { inner := Input.input_advance n c.inner } in next
    def input_slice (n : I64) (c : HtmlCursor) : HtmlCursor :=
        let window : HtmlCursor := { inner := Input.input_slice n c.inner } in window
    def input_scan (pred : U8 -> Bool) (c : HtmlCursor) : I64 := Input.input_scan pred c.inner
    def input_text (n : I64) (c : HtmlCursor) : String := Input.input_text n c.inner
    def input_starts_with (lit : String) (c : HtmlCursor) : Bool :=
        Input.input_starts_with lit c.inner
}

/// A cursor over the whole of `source`.
pub def HtmlCursor.of (source : String) : HtmlCursor :=
    let c : HtmlCursor := { inner := Text.of_string source } in c

/// The cursor's absolute byte offset.
pub def HtmlCursor.offset (c : HtmlCursor) : I64 := Input.input_offset c.inner

/// How many bytes are left.
pub def HtmlCursor.remaining (c : HtmlCursor) : I64 := Input.input_len c.inner

/// Whether the cursor is at end of input.
pub def HtmlCursor.at_end (c : HtmlCursor) : Bool := Input.at_end c.inner

/// The next byte, if there is one.
pub def HtmlCursor.peek (c : HtmlCursor) : Option U8 := Input.input_head c.inner

/// `c` moved forward `n` bytes (clamped).
///
/// The record is built in a named, annotated local rather than returned directly: `input_advance`
/// is a CLASS method whose result type is the parameter's, and a bare `Input.input_advance n c.inner`
/// in return position unifies the class variable with `HtmlCursor` instead of `Text`
/// ("type mismatch: expected Text, found HtmlCursor") -- the same shape `css/src/lex.mo`'s own
/// instance uses, for the same reason.
pub def HtmlCursor.advance (c : HtmlCursor) (n : I64) : HtmlCursor :=
    let next : HtmlCursor := { inner := Input.input_advance n c.inner } in next

/// The next `n` bytes as a `String` (clamped).
pub def HtmlCursor.text (c : HtmlCursor) (n : I64) : String := Input.input_text n c.inner

/// Whether the next bytes are exactly `lit`. Allocates nothing.
pub def HtmlCursor.starts_with (lit : String) (c : HtmlCursor) : Bool :=
    Input.input_starts_with lit c.inner

// ═══ Bytes ═══

/// The four HTML whitespace bytes: space, tab, LF, CR.
///
/// `is_space_byte` from parsec rather than a local copy: the same list, and a second definition
/// would be a second thing to keep in step.
def html_is_space (b : U8) : Bool := is_space_byte b

/// `'a'`..`'z'` or `'A'`..`'Z'`.
def html_is_alpha (b : U8) : Bool :=
    if U8.lt b 65u8 then Bool.false
    else if Bool.not (U8.gt b 90u8) then Bool.true
    else if U8.lt b 97u8 then Bool.false
    else Bool.not (U8.gt b 122u8)

/// `'0'`..`'9'`.
def html_is_digit (b : U8) : Bool :=
    if U8.lt b 48u8 then Bool.false
    else Bool.not (U8.gt b 57u8)

/// A tag or attribute-name byte: ASCII alphanumeric, `-`, `_`, `:`.
///
/// `:` is accepted so a namespaced attribute (`xml:lang`, `xlink:href`) parses as an ordinary
/// attribute with an opaque name. That is the plan's "namespaces are out of scope" decision applied
/// to markup: the spelling is preserved, not resolved. `-` and `_` are the two that appear
/// throughout real markup (`data-*`, `aria-*`, `accept-charset`).
def html_is_name_byte (b : U8) : Bool :=
    if html_is_alpha b then Bool.true
    else if html_is_digit b then Bool.true
    else if U8.beq b 45u8 then Bool.true
    else if U8.beq b 95u8 then Bool.true
    else U8.beq b 58u8

// ═══ Scanning primitives ═══

/// Skip HTML whitespace.
#[partial]
pub def html_skip_space (c : HtmlCursor) : HtmlCursor :=
    match HtmlCursor.peek c {
        Option.none => c,
        Option.some b =>
            if html_is_space b then html_skip_space (HtmlCursor.advance c 1i64) else c
    }

/// The leading name bytes of `c`, and the cursor where they stop.
///
/// The walk advances by one and slices ONCE at the end, so a name of any length is one allocation.
#[partial]
def html_name_run (c : HtmlCursor) (n : I64) : Pair String HtmlCursor :=
    match HtmlCursor.peek (HtmlCursor.advance c n) {
        Option.none => html_name_at c n,
        Option.some b => if html_is_name_byte b then html_name_run c (I64.add n 1i64) else html_name_at c n
    }

/// The first `n` bytes of `c` as a string, and `c` advanced past them.
def html_name_at (c : HtmlCursor) (n : I64) : Pair String HtmlCursor :=
    let text : String := HtmlCursor.text c n in
    let stopped : HtmlCursor := HtmlCursor.advance c n in
    Pair.pair text stopped

/// `s` lowercased one ASCII letter at a time.
///
/// `String.to_lowercase` exists but is Unicode-aware, so it decodes the whole argument; a tag or
/// attribute name is ASCII by the grammar above, where a byte walk is exact and allocates only the
/// result.
#[terminating]
pub def html_ascii_lower (s : String) : String :=
    String.concat_list (html_lower_pieces s List.empty)

#[terminating]
def html_lower_pieces (s : String) (acc : List String) : List String :=
    if String.is_empty s then List.reverse acc
    else
        match String.get s 0i64 {
            Option.none => List.reverse acc,
            Option.some b =>
                if Bool.and (Bool.not (U8.lt b 65u8)) (Bool.not (U8.gt b 90u8))
                then
                    let lowered : U8 := U8.add b 32u8 in
                    let one : List U8 := List.cons lowered List.empty in
                    html_lower_pieces (String.drop 1i64 s) (List.cons (String.from_list one) acc)
                else
                    html_lower_pieces (String.drop 1i64 s)
                        (List.cons (String.slice s 0i64 1i64) acc),
        }

/// The bytes of `c` up to (not including) the first `target`, and the cursor just past it.
///
/// One pointer-move walk with a `starts_with` test at each step, so the scan is O(remaining) and
/// allocates nothing until the final slice. `Option.none` when `target` never appears -- the caller
/// turns that into "unclosed <tag>" at the position it started from.
#[partial]
def html_scan_to (c : HtmlCursor) (target : String) (n : I64) : Option (Pair String HtmlCursor) :=
    if HtmlCursor.starts_with target (HtmlCursor.advance c n)
    then html_scan_hit c target n
    else
        match HtmlCursor.peek (HtmlCursor.advance c n) {
            Option.none => Option.none,
            Option.some _ => html_scan_to c target (I64.add n 1i64)

        }
def html_scan_hit (c : HtmlCursor) (target : String) (n : I64)
    : Option (Pair String HtmlCursor) :=
    let body : String := HtmlCursor.text c n in
    let after : HtmlCursor := HtmlCursor.advance c (I64.add n (String.length target)) in
    Option.some (Pair.pair body after)

// ═══ Errors ═══

/// A syntax failure at `c`.
def html_syntax (message : String) (c : HtmlCursor) : Html.ParseError :=
    Html.ParseError.err_syntax message (HtmlCursor.offset c)

/// An unsupported-construct failure at `c`.
def html_unsupported (message : String) (c : HtmlCursor) : Html.ParseError :=
    Html.ParseError.err_unsupported message (HtmlCursor.offset c)

// ═══ Entities ═══

/// The five predefined references, decoded.
def html_entity_body (name : String) : Option String :=
    if String.beq name "amp" then Option.some "&"
    else if String.beq name "lt" then Option.some "<"
    else if String.beq name "gt" then Option.some ">"
    else if String.beq name "quot" then Option.some "\""
    else if String.beq name "apos" then Option.some "'"
    else Option.none

/// `text` with the five predefined references decoded.
///
/// A numeric reference (`&#38;`) or a name outside the five is `err_unsupported` at the byte offset
/// OF THE `&` in `source`, which is why the caller passes where the text began as well as the text
/// itself. A bare `&` that begins no reference (followed by punctuation or whitespace, or at end of
/// text) is passed through verbatim: that is HTML's own recovery, and ordinary prose contains it.
pub def html_decode_entities (source : String) (from : I64) (text : String)
    : Result Html.ParseError String :=
    html_decode_go text 0i64 from List.empty

/// Walk `s` from `at`, resolving references, accumulating pieces (reversed, joined at the end).
///
/// `origin` is `s`'s offset in the source, so a failure names a position in the document rather
/// than in the text run.
#[partial]
def html_decode_go (s : String) (at : I64) (origin : I64) (acc : List String)
    : Result Html.ParseError String :=
    match String.get s at {
        Option.none => Result.ok (String.concat_list (List.reverse acc)),
        Option.some here =>
            if U8.beq here 38u8
            then html_decode_amp s at origin acc
            else
                html_decode_go s (I64.add at 1i64) origin
                    (List.cons (String.slice s at 1i64) acc),
    }

/// An `&` at `at`: resolve the reference, or pass a bare `&` through.
#[partial]
def html_decode_amp (s : String) (at : I64) (origin : I64) (acc : List String)
    : Result Html.ParseError String :=
    match String.get s (I64.add at 1i64) {
        Option.none => html_decode_go s (I64.add at 1i64) origin (List.cons "&" acc),
        Option.some next =>
            if U8.beq next 35u8
            then
                let message : String := "numeric character references are not implemented" in
                Result.err (Html.ParseError.err_unsupported message (I64.add origin at))
            else html_decode_named s at origin acc,
    }

/// A named reference at `at`.
#[partial]
def html_decode_named (s : String) (at : I64) (origin : I64) (acc : List String)
    : Result Html.ParseError String :=
    match html_entity_scan s (I64.add at 1i64) 0i64 {
        Option.none =>
            html_decode_go s (I64.add at 1i64) origin (List.cons "&" acc),
        Option.some found => html_decode_resolve s at origin acc found,
    }

/// A scanned `Pair name after`: decode it, or refuse it as unsupported.
///
/// `#[terminating]`: the checker cannot see that `html_decode_go` is called on `after`, the offset
/// just past the reference, so the mutual recursion reads as unbounded. It is not -- every step
/// consumes at least the `&` it was called at -- and `html_decode_go`'s own walk is bounded by the
/// text length.
#[terminating]
def html_decode_resolve (s : String) (at : I64) (origin : I64) (acc : List String)
    (found : Pair String I64) : Result Html.ParseError String :=
    match found {
        Pair.pair name after =>
            match html_entity_body name {
                Option.some decoded =>
                    html_decode_go s after origin (List.cons decoded acc),
                Option.none =>
                    let message : String :=
                        String.concat "unknown character reference '&"
                            (String.concat name "'; only amp, lt, gt, quot and apos are implemented") in
                    Result.err (Html.ParseError.err_unsupported message (I64.add origin at)),
            },
    }

/// Scan a reference name starting at `from`: the name and the offset just past its `;`.
///
/// A reference is ASCII letters followed by `;`. Anything else answers `Option.none`, which the
/// caller treats as a bare `&`.
#[partial]
def html_entity_scan (s : String) (from : I64) (n : I64) : Option (Pair String I64) :=
    match String.get s (I64.add from n) {
        Option.none => Option.none,
        Option.some b =>
            if U8.beq b 59u8
            then
                let name : String := String.slice s from n in
                Option.some (Pair.pair name (I64.add from (I64.add n 1i64)))
            else if Bool.and (Bool.not (U8.lt b 65u8)) (Bool.not (U8.gt b 122u8))
            then html_entity_scan s from (I64.add n 1i64)
            else Option.none,
    }

// ═══ The void-element list ═══

/// The HTML5 void elements: a start tag with one of these names has no children and no close tag.
///
/// Spelled once, as a name test rather than a `List` search: a `List` would be six `String.beq`
/// walks per element for a decision taken once per tag, and the list is fixed by the standard.
pub def html_is_void (tag : String) : Bool :=
    if String.beq tag "area" then Bool.true
    else if String.beq tag "base" then Bool.true
    else if String.beq tag "br" then Bool.true
    else if String.beq tag "col" then Bool.true
    else if String.beq tag "embed" then Bool.true
    else if String.beq tag "hr" then Bool.true
    else if String.beq tag "img" then Bool.true
    else if String.beq tag "input" then Bool.true
    else if String.beq tag "link" then Bool.true
    else if String.beq tag "meta" then Bool.true
    else if String.beq tag "param" then Bool.true
    else if String.beq tag "source" then Bool.true
    else if String.beq tag "track" then Bool.true
    else if String.beq tag "wbr" then Bool.true
    else Bool.false

/// The declaration text of a `<!DOCTYPE ...>`, without the `<!` and `>` around it.
///
/// `Html.Node.node_doctype` is rendered as `"<!DOCTYPE " ++ declaration ++ ">"`, so the keyword is
/// part of the SERIALIZER, not of the value: storing what the document spelled (`DOCTYPE html`,
/// `doctype html`) and passing it through would render `<!DOCTYPE DOCTYPE html>`. The leading run of
/// letters is therefore dropped here, which reproduces what `oak`'s builder stores
/// (`Html.Node.node_doctype "html"`) and makes the round trip exact.
///
/// `<!html>` -- a declaration that does not begin with `DOCTYPE` -- keeps its whole body, so the
/// text is never silently lost; `Html.to_string` then renders it as `<!DOCTYPE html>`, which is the
/// same document.
pub def html_doctype_declaration (raw : String) : String :=
    let body : String := html_skip_ascii_word raw in
    if String.is_empty body then raw else body

/// `s` with its leading ASCII letters and the whitespace after them dropped.
#[partial]
def html_skip_ascii_word (s : String) : String :=
    let rest : String := html_skip_word_letters s in
    if I64.beq (String.length rest) (String.length s) then rest else html_skip_space_str rest

/// `s` with its leading ASCII letters dropped.
#[partial]
def html_skip_word_letters (s : String) : String :=
    match String.get s 0i64 {
        Option.none => s,
        Option.some b => if html_is_alpha b then html_skip_word_letters (String.drop 1i64 s) else s,
    }

/// `s` with its leading ASCII whitespace dropped.
#[partial]
def html_skip_space_str (s : String) : String :=
    match String.get s 0i64 {
        Option.none => s,
        Option.some b => if html_is_space b then html_skip_space_str (String.drop 1i64 s) else s,
    }

/// The elements whose content HTML does not parse as markup: `script` and `style`.
///
/// Their bodies run to the literal close tag, so `if (a < b)` inside a `script` is text rather than
/// a start tag. `textarea` and `title` are RCDATA in the standard (entities are decoded but markup
/// is not); this parser deliberately handles only the two element-content cases and lets
/// `textarea`/`title` parse as ordinary elements, which is exact for any body without a `<`.
pub def html_is_raw_text (tag : String) : Bool :=
    if String.beq tag "script" then Bool.true
    else String.beq tag "style"

// ═══ Attributes ═══

/// Attributes inside a start tag, up to and including the `>` that ends it, and the cursor past
/// it.
///
/// `acc` is reversed. An attribute name with no `=` is a boolean attribute
/// (`Html.Attr.bool_attr`), which is how `disabled` and `checked` are written; a value may be
/// double-quoted, single-quoted, or unquoted (up to whitespace or `>`), all three spelled by the
/// standard. A repeated name is kept: HTML's own parse keeps the FIRST and discards later ones, but
/// a duplicate in a hand-written document is far more likely a mistake than an intent, and dropping
/// one silently would hide it.
#[partial]
def html_attrs (c : HtmlCursor) (self_close_ok : Bool) (acc : List Html.Attr)
    : Result Html.ParseError (Pair (List Html.Attr) HtmlCursor) :=
    let at : HtmlCursor := html_skip_space c in
    match HtmlCursor.peek at {
        Option.none => html_attrs_unclosed at,
        Option.some b =>
            if U8.beq b 62u8
            then html_attrs_done at acc
            else if U8.beq b 47u8
            then html_attrs_slash at self_close_ok acc
            else html_attr_one at self_close_ok acc,
    }

/// End of input inside a start tag.
def html_attrs_unclosed (at : HtmlCursor)
    : Result Html.ParseError (Pair (List Html.Attr) HtmlCursor) :=
    Result.err (html_syntax "unclosed start tag" at)

/// The `>` that ends a start tag.
def html_attrs_done (at : HtmlCursor) (acc : List Html.Attr)
    : Result Html.ParseError (Pair (List Html.Attr) HtmlCursor) :=
    let after : HtmlCursor := HtmlCursor.advance at 1i64 in
    Result.ok (Pair.pair (List.reverse acc) after)

/// A `/` before the `>`: the XHTML self-closing spelling, `<br />`.
///
/// Refused unless a `>` follows immediately, so `<div/>` -- which HTML5 reads as an unclosed
/// `<div>` -- cannot be silently taken as an empty element. Accepting only the void spelling keeps
/// this parser's promise that what it returns is what it read.
def html_attrs_slash (at : HtmlCursor) (self_close_ok : Bool) (acc : List Html.Attr)
    : Result Html.ParseError (Pair (List Html.Attr) HtmlCursor) :=
    let next : HtmlCursor := HtmlCursor.advance at 1i64 in
    match HtmlCursor.peek next {
        Option.none => html_attrs_unclosed next,
        Option.some b =>
            if Bool.and (U8.beq b 62u8) self_close_ok
            then html_attrs_done next acc
            else if U8.beq b 62u8
            then
                let message : String :=
                    "a self-closing '/>' is only accepted on a void element" in
                Result.err (html_unsupported message at)
            else
                let message : String := "expected '>' after '/'" in
                Result.err (html_syntax message next)
    }

/// One attribute, then the rest.
#[partial]
def html_attr_one (at : HtmlCursor) (self_close_ok : Bool) (acc : List Html.Attr)
    : Result Html.ParseError (Pair (List Html.Attr) HtmlCursor) :=
    match html_name_run at 0i64 {
        Pair.pair raw stopped =>
            if String.is_empty raw
            then
                let message : String := "expected an attribute name" in
                Result.err (html_syntax message at)
            else html_attr_value (html_ascii_lower raw) self_close_ok stopped acc,
    }

/// The optional `= value` after an attribute name, then the rest of the tag.
#[partial]
def html_attr_value (name : String) (self_close_ok : Bool) (stopped : HtmlCursor)
    (acc : List Html.Attr) : Result Html.ParseError (Pair (List Html.Attr) HtmlCursor) :=
    let at : HtmlCursor := html_skip_space stopped in
    match HtmlCursor.peek at {
        Option.none => html_attrs_unclosed at,
        Option.some b =>
            if U8.beq b 61u8
            then
                let value_at : HtmlCursor := html_skip_space (HtmlCursor.advance at 1i64) in
                html_attr_read name self_close_ok value_at acc
            else
                let flag : Html.Attr := Html.Attr.bool_attr name in
                html_attrs at self_close_ok (List.cons flag acc),
    }

/// The value after `=`: quoted, or unquoted.
#[partial]
def html_attr_read (name : String) (self_close_ok : Bool) (at : HtmlCursor)
    (acc : List Html.Attr) : Result Html.ParseError (Pair (List Html.Attr) HtmlCursor) :=
    match HtmlCursor.peek at {
        Option.none => html_attrs_unclosed at,
        Option.some b =>
            if U8.beq b 34u8
            then html_attr_quoted name self_close_ok at 34u8 acc
            else if U8.beq b 39u8
            then html_attr_quoted name self_close_ok at 39u8 acc
            else html_attr_unquoted name self_close_ok at acc,
    }

/// A quoted value: scan to the same byte (double or single quote), then decode it.
#[partial]
def html_attr_quoted (name : String) (self_close_ok : Bool) (at : HtmlCursor) (mark_byte : U8)
    (acc : List Html.Attr) : Result Html.ParseError (Pair (List Html.Attr) HtmlCursor) :=
    let body_at : HtmlCursor := HtmlCursor.advance at 1i64 in
    match html_scan_quote body_at mark_byte 0i64 {
        Option.none =>
            let message : String := String.concat "unclosed value for attribute '" (String.concat name "'") in
            Result.err (html_syntax message at),
        Option.some found => html_attr_quoted_value name self_close_ok body_at mark_byte acc found,
    }

/// The text and end of a quoted value.
///
/// `#[terminating]` for `html_decode_resolve`'s reason: the continuation is `html_attrs` at the
/// cursor just past the value, which the checker cannot prove is a smaller input than this def's.
#[terminating]
def html_attr_quoted_value (name : String) (self_close_ok : Bool) (body_at : HtmlCursor)
    (mark_byte : U8) (acc : List Html.Attr) (found : Pair String HtmlCursor)
    : Result Html.ParseError (Pair (List Html.Attr) HtmlCursor) :=
    match found {
        Pair.pair raw after =>
            let origin : I64 := HtmlCursor.offset body_at in
            match html_decode_entities (HtmlCursor.text body_at (String.length raw)) origin raw {
                Result.err e => Result.err e,
                Result.ok value =>
                    let pair : Html.Attr := Html.Attr.attr name value in
                    html_attrs after self_close_ok (List.cons pair acc),
            },
    }

/// Scan to the closing quote byte, answering the text before it and the cursor past it.
#[partial]
def html_scan_quote (c : HtmlCursor) (mark_byte : U8) (n : I64) : Option (Pair String HtmlCursor) :=
    match HtmlCursor.peek (HtmlCursor.advance c n) {
        Option.none => Option.none,
        Option.some b =>
            if U8.beq b mark_byte
            then
                let body : String := HtmlCursor.text c n in
                let after : HtmlCursor := HtmlCursor.advance c (I64.add n 1i64) in
                Option.some (Pair.pair body after)
            else html_scan_quote c mark_byte (I64.add n 1i64)
    }

/// An unquoted value: runs to whitespace or `>`.
#[partial]
def html_attr_unquoted (name : String) (self_close_ok : Bool) (at : HtmlCursor)
    (acc : List Html.Attr) : Result Html.ParseError (Pair (List Html.Attr) HtmlCursor) :=
    let width : I64 := html_unquoted_run at 0i64 in
    let raw : String := HtmlCursor.text at width in
    if I64.beq width 0i64
    then
        let message : String := String.concat "expected a value for attribute '" (String.concat name "'") in
        Result.err (html_syntax message at)
    else
        let origin : I64 := HtmlCursor.offset at in
        match html_decode_entities (HtmlCursor.text at width) origin raw {
            Result.err e => Result.err e,
            Result.ok value =>
                let pair : Html.Attr := Html.Attr.attr name value in
                html_attrs (HtmlCursor.advance at width) self_close_ok (List.cons pair acc),
        }

/// How many bytes of `c` may be an unquoted value: everything except whitespace and `>`.
#[partial]
def html_unquoted_run (c : HtmlCursor) (n : I64) : I64 :=
    match HtmlCursor.peek (HtmlCursor.advance c n) {
        Option.none => n,
        Option.some b =>
            if html_is_space b then n
            else if U8.beq b 62u8 then n
            else html_unquoted_run c (I64.add n 1i64)
    }

// ═══ Text ═══

/// A text run: everything up to the next `<`, decoded.
///
/// An empty run (the next byte IS `<`) answers `Option.none` so the caller's loop can move on
/// without pushing an empty text node -- `Html.to_string` would render nothing for it, but an empty
/// child would still be a distinct node for any consumer that counts them.
#[partial]
def html_text_run (c : HtmlCursor) : Result Html.ParseError (Option (Pair Html.Node HtmlCursor)) :=
    let width : I64 := html_text_width c 0i64 in
    if I64.beq width 0i64
    then Result.ok Option.none
    else
        let origin : I64 := HtmlCursor.offset c in
        match html_decode_entities (HtmlCursor.text c width) origin (HtmlCursor.text c width) {
            Result.err e => Result.err e,
            Result.ok body =>
                let node : Html.Node := Html.Node.node_text body in
                let after : HtmlCursor := HtmlCursor.advance c width in
                Result.ok (Option.some (Pair.pair node after)),
        }

/// How many bytes of `c` are text: everything up to a `<`, or the whole rest.
#[partial]
def html_text_width (c : HtmlCursor) (n : I64) : I64 :=
    match HtmlCursor.peek (HtmlCursor.advance c n) {
        Option.none => n,
        Option.some b => if U8.beq b 60u8 then n else html_text_width c (I64.add n 1i64)
    }

// ═══ Children ═══

/// The children of the element `open_tag`, up to and including its close tag.
///
/// `acc` is reversed. Each step is decided at the child's FIRST byte: `<` a tag, comment or
/// doctype, anything else a text run. A close tag is matched against `open_tag` here, on the way
/// out, which is what makes an unclosed or misnested element an error at the close tag's own
/// position rather than a surprise later.
#[partial]
def html_children (open_tag : String) (c : HtmlCursor) (depth : I64) (acc : List Html.Node)
    : Result Html.ParseError (Pair (List Html.Node) HtmlCursor) :=
    match HtmlCursor.peek c {
        Option.none =>
            let message : String := String.concat "unclosed element <" (String.concat open_tag ">") in
            Result.err (html_syntax message c),
        Option.some b =>
            if U8.beq b 60u8
            then html_child_tag open_tag c depth acc
            else html_child_text open_tag c depth acc,
    }

/// A text run among the children, then the rest.
#[partial]
def html_child_text (open_tag : String) (c : HtmlCursor) (depth : I64) (acc : List Html.Node)
    : Result Html.ParseError (Pair (List Html.Node) HtmlCursor) :=
    match html_text_run c {
        Result.err e => Result.err e,
        Result.ok run =>
            match run {
                Option.none =>
                    let message : String := "text run made no progress" in
                    Result.err (html_syntax message c),
                Option.some found =>
                    match found {
                        Pair.pair node after => html_children open_tag after depth (List.cons node acc),
                    },
            },
    }

/// A `<` among the children: a close tag, a comment, a doctype, or a child element.
#[partial]
def html_child_tag (open_tag : String) (c : HtmlCursor) (depth : I64) (acc : List Html.Node)
    : Result Html.ParseError (Pair (List Html.Node) HtmlCursor) :=
    let after_lt : HtmlCursor := HtmlCursor.advance c 1i64 in
    if HtmlCursor.starts_with "!--" after_lt
    then html_child_comment open_tag c depth acc
    else if HtmlCursor.starts_with "!" after_lt
    then html_child_doctype open_tag c depth acc
    else if HtmlCursor.starts_with "/" after_lt
    then html_child_close open_tag c depth acc
    else html_child_element open_tag c depth acc

/// A comment among the children.
#[partial]
def html_child_comment (open_tag : String) (c : HtmlCursor) (depth : I64) (acc : List Html.Node)
    : Result Html.ParseError (Pair (List Html.Node) HtmlCursor) :=
    let body_at : HtmlCursor := HtmlCursor.advance c 4i64 in
    match html_scan_to body_at "-->" 0i64 {
        Option.none =>
            let message : String := "unclosed comment" in
            Result.err (html_syntax message c),
        Option.some found =>
            match found {
                Pair.pair body after =>
                    let node : Html.Node := Html.Node.node_comment body in
                    html_children open_tag after depth (List.cons node acc),
            },
    }

/// A `<!DOCTYPE ...>` among the children.
///
/// Accepted (and stored verbatim) rather than refused, because a document whose doctype follows a
/// wrapper element is malformed in a way a reader should SEE, and dropping it would hide that.
/// The declaration is the text between `<!` and `>`, so `to_string` reproduces `<!DOCTYPE html>`
/// byte for byte.
#[partial]
def html_child_doctype (open_tag : String) (c : HtmlCursor) (depth : I64) (acc : List Html.Node)
    : Result Html.ParseError (Pair (List Html.Node) HtmlCursor) :=
    let body_at : HtmlCursor := HtmlCursor.advance c 2i64 in
    match html_scan_to body_at ">" 0i64 {
        Option.none =>
            let message : String := "unclosed '<!' declaration" in
            Result.err (html_syntax message c),
        Option.some found =>
            match found {
                Pair.pair raw after =>
                    let node : Html.Node := Html.Node.node_doctype (html_doctype_declaration raw) in
                    html_children open_tag after depth (List.cons node acc),
            },
    }

/// A close tag among the children: it must name `open_tag` exactly.
#[partial]
def html_child_close (open_tag : String) (c : HtmlCursor) (depth : I64) (acc : List Html.Node)
    : Result Html.ParseError (Pair (List Html.Node) HtmlCursor) :=
    let name_at : HtmlCursor := html_skip_space (HtmlCursor.advance c 2i64) in
    match html_name_run name_at 0i64 {
        Pair.pair raw after_name =>
            if String.is_empty raw
            then
                let message : String := "expected a name after '</'" in
                Result.err (html_syntax message c)
            else html_close_match open_tag raw c after_name depth acc,
    }

/// Compare a close tag's name with the open element's, then finish the element.
def html_close_match (open_tag : String) (raw : String) (open_at : HtmlCursor)
    (after_name : HtmlCursor) (depth : I64) (acc : List Html.Node)
    : Result Html.ParseError (Pair (List Html.Node) HtmlCursor) :=
    let name : String := html_ascii_lower raw in
    if String.beq name open_tag
    then
        let at : HtmlCursor := html_skip_space after_name in
        match HtmlCursor.peek at {
            Option.none => html_close_eof name at acc,
            Option.some b =>
                if U8.beq b 62u8
                then Result.ok (Pair.pair (List.reverse acc) (HtmlCursor.advance at 1i64))
                else
                    let message : String :=
                        String.concat "expected '>' to end '</" (String.concat name ">'") in
                    Result.err (html_syntax message at)
        }
    else
        let message : String :=
            String.concat "close tag </" (String.concat name
                (String.concat "> does not match open element <" (String.concat open_tag ">"))) in
        Result.err (html_syntax message open_at)

/// End of input right after a matching close tag's name.
def html_close_eof (name : String) (at : HtmlCursor) (acc : List Html.Node)
    : Result Html.ParseError (Pair (List Html.Node) HtmlCursor) :=
    let message : String :=
        String.concat "expected '>' to end '</" (String.concat name ">'") in
    Result.err (html_syntax message at)

/// A child element, then the rest of the children.
#[partial]
def html_child_element (open_tag : String) (c : HtmlCursor) (depth : I64) (acc : List Html.Node)
    : Result Html.ParseError (Pair (List Html.Node) HtmlCursor) :=
    match html_element c depth {
        Result.err e => Result.err e,
        Result.ok parsed =>
            match parsed {
                Pair.pair node after =>
                    html_children open_tag after depth (List.cons node acc),
            },
    }

// ═══ Elements ═══

/// An element or void element at `c` (which must be a `<`), and the cursor past it.
///
/// `depth` counts the elements still allowed to open; 0 is `err_unsupported` at this `<`.
#[partial]
pub def html_element (c : HtmlCursor) (depth : I64) : Result Html.ParseError (Pair Html.Node HtmlCursor) :=
    if I64.lt depth 1i64
    then
        let message : String :=
            String.concat "elements nested more than "
                (String.concat (I64.to_string default_depth_limit) " deep are not supported") in
        Result.err (html_unsupported message c)
    else html_element_open c depth

/// The start tag of a non-void element: name, attributes, then children.
#[partial]
def html_element_open (c : HtmlCursor) (depth : I64)
    : Result Html.ParseError (Pair Html.Node HtmlCursor) :=
    let name_at : HtmlCursor := HtmlCursor.advance c 1i64 in
    match html_name_run name_at 0i64 {
        Pair.pair raw after_name =>
            if String.is_empty raw
            then
                let message : String := "expected a tag name after '<'" in
                Result.err (html_syntax message name_at)
            else
                let tag : String := html_ascii_lower raw in
                match html_attrs after_name (html_is_void tag) List.empty {
                    Result.err e => Result.err e,
                    Result.ok tag_end => html_element_body tag name_at depth tag_end,
                },
    }

/// The children of a start tag: void, raw text, or ordinary.
def html_element_body (tag : String) (name_at : HtmlCursor) (depth : I64)
    (tag_end : Pair (List Html.Attr) HtmlCursor)
    : Result Html.ParseError (Pair Html.Node HtmlCursor) :=
    match tag_end {
        Pair.pair attrs after =>
            if html_is_void tag
            then
                let node : Html.Node := Html.Node.node_void tag attrs in
                Result.ok (Pair.pair node after)
            else if html_is_raw_text tag
            then html_raw_text tag attrs name_at depth after
            else
                let remaining : I64 := I64.sub depth 1i64 in
                match html_children tag after remaining List.empty {
                    Result.err e => Result.err e,
                    Result.ok found =>
                        match found {
                            Pair.pair children after_close =>
                                let node : Html.Node := Html.Node.node_element tag attrs children in
                                Result.ok (Pair.pair node after_close),
                        },
                },
    }

/// A `script` or `style` body: everything up to the literal close tag, captured verbatim.
///
/// Entities are NOT decoded here (unlike text and attribute values): the standard's raw-text state
/// passes `&` through untouched, so `if (a && b)` in a script survives byte for byte. Scanning for
/// `</tag` rather than `</tag>` is what makes `</script >` -- legal HTML -- find its close tag; the
/// name is then checked for the `>` or whitespace that ends it.
#[partial]
def html_raw_text (tag : String) (attrs : List Html.Attr) (name_at : HtmlCursor) (depth : I64)
    (body_at : HtmlCursor) : Result Html.ParseError (Pair Html.Node HtmlCursor) :=
    let closer : String := String.concat "</" tag in
    match html_scan_to body_at closer 0i64 {
        Option.none =>
            let message : String := String.concat "unclosed element <" (String.concat tag ">") in
            Result.err (html_syntax message name_at),
        Option.some found => html_raw_text_end tag attrs found,
    }

/// The content and close tag of a raw-text element.
def html_raw_text_end (tag : String) (attrs : List Html.Attr) (found : Pair String HtmlCursor)
    : Result Html.ParseError (Pair Html.Node HtmlCursor) :=
    match found {
        Pair.pair body after_closer =>
            let after_space : HtmlCursor := html_skip_space after_closer in
            match HtmlCursor.peek after_space {
                Option.none =>
                    let message : String :=
                        String.concat "unclosed element <" (String.concat tag ">") in
                    Result.err (html_syntax message after_closer),
                Option.some b =>
                    if U8.beq b 62u8
                    then
                        let node : Html.Node := Html.Node.node_raw_text tag attrs body in
                        Result.ok (Pair.pair node (HtmlCursor.advance after_space 1i64))
                    else
                        let message : String :=
                            String.concat "expected '>' to end '</" (String.concat tag ">'") in
                        Result.err (html_syntax message after_space)
            },
    }

// ═══ The document ═══

/// Parse `source` as an HTML fragment: a sequence of top-level nodes.
///
/// The result wraps them in `Html.Node.node_fragment`, which `Html.to_string` renders as its
/// children and which makes the empty input a legitimate `node_fragment []` rather than an error.
/// A leading `<!DOCTYPE ...>` is kept (as a sibling at this level, which is where a real document
/// puts it), so a document round-trips.
///
/// Whitespace between top-level elements is preserved as text, as HTML itself preserves it. A
/// caller that wants only elements filters the children.
with Html {
    /// Parse `source` as an HTML fragment: a sequence of top-level nodes.
    ///
    /// The result wraps them in `Html.Node.node_fragment`, which `Html.to_string` renders as its
    /// children and which makes the empty input a legitimate `node_fragment []` rather than an
    /// error. A leading `<!DOCTYPE ...>` is kept as a sibling at this level, which is where a real
    /// document puts it, so a whole document round-trips.
    ///
    /// Whitespace between top-level elements is preserved as text, as HTML itself preserves it; a
    /// caller that wants only elements filters the children.
    ///
    /// The name is `with Html`-scoped rather than a bare `pub def parse` because a dotted
    /// declaration in a submodule (`pub def parse` here, read as `xml_html::html::parse::parse`)
    /// does not become `Html.parse` for an importer: the `with` block is what puts the name in
    /// `Html`'s namespace across modules, the same way `html.mo` spells `to_string`.
    pub def parse (source : String) : Result Html.ParseError Html.Node :=
        match html_top (HtmlCursor.of source) List.empty {
            Result.err e => Result.err e,
            Result.ok found =>
                match found {
                    Pair.pair nodes _ =>
                        let fragment : Html.Node := Html.Node.node_fragment (List.reverse nodes) in
                        Result.ok fragment,
                },
        }
}

/// The top-level loop: nodes until end of input, accumulated reversed.
#[partial]
def html_top (c : HtmlCursor) (acc : List Html.Node)
    : Result Html.ParseError (Pair (List Html.Node) HtmlCursor) :=
    match HtmlCursor.peek c {
        Option.none => Result.ok (Pair.pair acc c),
        Option.some b =>
            if U8.beq b 60u8
            then html_top_tag c acc
            else html_top_text c acc
    }

/// A text run at the top level.
#[partial]
def html_top_text (c : HtmlCursor) (acc : List Html.Node)
    : Result Html.ParseError (Pair (List Html.Node) HtmlCursor) :=
    match html_text_run c {
        Result.err e => Result.err e,
        Result.ok run =>
            match run {
                Option.none =>
                    let message : String := "text run made no progress" in
                    Result.err (html_syntax message c),
                Option.some found =>
                    match found {
                        Pair.pair node after => html_top after (List.cons node acc),
                    },
            },
    }

/// A `<` at the top level: a comment, a doctype, an element, or a stray close tag.
#[partial]
def html_top_tag (c : HtmlCursor) (acc : List Html.Node)
    : Result Html.ParseError (Pair (List Html.Node) HtmlCursor) :=
    let after_lt : HtmlCursor := HtmlCursor.advance c 1i64 in
    if HtmlCursor.starts_with "!--" after_lt
    then html_top_comment c acc
    else if HtmlCursor.starts_with "!" after_lt
    then html_top_doctype c acc
    else if HtmlCursor.starts_with "/" after_lt
    then
        let message : String := "close tag with no open element" in
        Result.err (html_syntax message c)
    else html_top_element c acc

/// A comment at the top level.
#[partial]
def html_top_comment (c : HtmlCursor) (acc : List Html.Node)
    : Result Html.ParseError (Pair (List Html.Node) HtmlCursor) :=
    let body_at : HtmlCursor := HtmlCursor.advance c 4i64 in
    match html_scan_to body_at "-->" 0i64 {
        Option.none =>
            let message : String := "unclosed comment" in
            Result.err (html_syntax message c),
        Option.some found =>
            match found {
                Pair.pair body after =>
                    let node : Html.Node := Html.Node.node_comment body in
                    html_top after (List.cons node acc),
            },
    }

/// A `<!DOCTYPE ...>` at the top level.
#[partial]
def html_top_doctype (c : HtmlCursor) (acc : List Html.Node)
    : Result Html.ParseError (Pair (List Html.Node) HtmlCursor) :=
    let body_at : HtmlCursor := HtmlCursor.advance c 2i64 in
    match html_scan_to body_at ">" 0i64 {
        Option.none =>
            let message : String := "unclosed '<!' declaration" in
            Result.err (html_syntax message c),
        Option.some found =>
            match found {
                Pair.pair raw after =>
                    let node : Html.Node := Html.Node.node_doctype (html_doctype_declaration raw) in
                    html_top after (List.cons node acc),
            },
    }

/// An element at the top level.
#[partial]
def html_top_element (c : HtmlCursor) (acc : List Html.Node)
    : Result Html.ParseError (Pair (List Html.Node) HtmlCursor) :=
    match html_element c default_depth_limit {
        Result.err e => Result.err e,
        Result.ok parsed =>
            match parsed {
                Pair.pair node after => html_top after (List.cons node acc),
            },
    }
