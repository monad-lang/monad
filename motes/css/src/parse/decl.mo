/// The declaration grammar: `property : value [!important] [;]`.
///
/// `plans/library-ideas/css.md` Phase 1. The result type is `Result CssError (Pair CssDecl
/// Cursor)` -- no new type is introduced, because `CssError` already carries the byte
/// offset the gate asks for and `Pair` already threads the cursor out. A bespoke
/// `CssParse` wrapper would have been a third name for two things that exist.
///
/// ## Where the offsets come from
///
/// The Phase 1 gate is exact: `color red;` must report `err_syntax` at the byte of `red`
/// (offset 6) so that `CssError.position` renders `1:7`. Every error below is built at a
/// cursor the parser is HOLDING at the moment it decides something is wrong, never at the
/// declaration's start and never at end-of-input -- so the diagnostic names the byte the
/// reader could not account for, which is what makes it worth printing.
///
/// ## Why the value scan is total but the declaration is not
///
/// `lex.read_components` never fails: a component it cannot read stops the list and hands
/// the cursor back. That is deliberate, and it is why the failure below is *"expected `:`"*
/// rather than *"bad value"* -- the leftover bytes are the DECLARATION grammar's problem,
/// and the declaration grammar is the level that knows what it wanted. `color red;` is
/// exactly the case: the value reader never runs, because `red` is where the colon should
/// have been.
use std::list {}
use lib::error {CssError}
use lib::value {Component, CssDecl}
use lib::lex {
    Cursor, at_unterminated_comment, read_components, skip_trivia, token_ident,
}

// ═══ Property ═══

/// A property name: a plain ident (`color`) or a custom property (`--oak-space`).
///
/// Both scan as one ident run because `lex.is_ident_start` accepts `-`, so this is the same
/// reader twice -- the difference is only in what a caller does with the name, and that is
/// not this level's business.
pub def property_name (c : Cursor) : Option (Pair String Cursor) :=
    let name : String := token_ident c in
    if String.is_empty name then Option.none
    else
        Option.some (Pair.pair name (Cursor.advance c (String.length name)))

// ═══ Declaration ═══

/// One declaration, and the cursor just past it.
///
/// The cursor is positioned AFTER the `;` when there is one and after the value when the
/// declaration closes a block (`}` or end-of-input), which is the CSS rule: the last
/// declaration of a rule body needs no semicolon.
pub def parse_declaration (c : Cursor) : Result CssError (Pair CssDecl Cursor) :=
    let at : Cursor := skip_trivia c in
    if at_unterminated_comment at then unterminated at else declaration_after_trivia at

/// The declaration proper, with leading trivia already skipped.
pub def declaration_after_trivia (at : Cursor) : Result CssError (Pair CssDecl Cursor) :=
    match Cursor.peek at {
        Option.none =>
            Result.err (CssError.err_syntax "expected a declaration, found end of input" (Cursor.offset at)),
        Option.some _ =>
            match property_name at {
                Option.none =>
                    // No ident: the byte here cannot start a property. Report THAT byte.
                    Result.err (CssError.err_syntax "expected a property name" (Cursor.offset at)),
                Option.some pair => property_parsed pair,
            },
    }

/// The property is known; the next thing must be a `:`.
pub def property_parsed (pair : Pair String Cursor) : Result CssError (Pair CssDecl Cursor) :=
    match pair {
        Pair.pair prop after_name => expect_colon prop after_name,
    }

/// `:` (after optional trivia), else an error AT the byte that was there instead.
///
/// This is the arm the Phase 1 gate pins: for `color red;` the cursor sits on `r` of `red`
/// at offset 6, and the error it builds renders `1:7`.
pub def expect_colon (prop : String) (after_name : Cursor) : Result CssError (Pair CssDecl Cursor) :=
    let at : Cursor := skip_trivia after_name in
    if at_unterminated_comment at then unterminated at
    else
        match Cursor.peek at {
            Option.none =>
                Result.err (CssError.err_syntax "expected ':' after the property name" (Cursor.offset at)),
            Option.some b =>
                if U8.beq b 58u8
                then value_after_colon prop (Cursor.advance at 1i64)
                else Result.err (CssError.err_syntax "expected ':' after the property name" (Cursor.offset at)),
        }

/// The value, then `!important`, then the terminator.
pub def value_after_colon (prop : String) (after_colon : Cursor) : Result CssError (Pair CssDecl Cursor) :=
    let scanned : Pair (List Component) Cursor := read_components after_colon List.empty in
    match scanned {
        Pair.pair value at_end => after_value prop value at_end,
    }

/// The value is read; try `!important`, then the terminator.
///
/// The non-empty check DESTRUCTURES and rebuilds (`List.cons head tail`) rather than testing
/// with a separate predicate: `value` is affine, so a `Bool`-returning `is_empty` followed by
/// the arm's use would be two reads of one binder. A one-`cons` rebuild is the cheaper repair,
/// and the same shape `render.mo`'s `render_at_rule` uses for `prelude`/`body`.
pub def after_value (prop : String) (value : List Component) (at : Cursor) : Result CssError (Pair CssDecl Cursor) :=
    match value {
        List.empty => Result.err (CssError.err_syntax "expected a value" (Cursor.offset at)),
        List.cons head tail => after_value_nonempty prop (List.cons head tail) at,
    }

/// The non-empty arm of `after_value`.
///
/// A separate def, not a nested `if`: `value` is passed ONCE more here, to a parameter
/// declared `(value : List Component)`, and that is the single read the affine walk allows.
/// Threading it through one more frame is also what makes the `!important` arm share the
/// same `finish_declaration`.
pub def after_value_nonempty
    (prop : String) (value : List Component) (at : Cursor)
    : Result CssError (Pair CssDecl Cursor) :=
    match Cursor.peek at {
        Option.none => finish_declaration prop value Bool.false at,
        Option.some b =>
            if U8.beq b 33u8 then important_after_bang prop value (Cursor.advance at 1i64)
            else finish_declaration prop value Bool.false at,
    }

/// After the `!`: `important` must follow (trivia allowed), else a syntax error at the word
/// actually found.
///
/// TRIVIA IS SKIPPED AGAIN AFTER the word, and that is a fix rather than tidiness: `display:
/// none !important }` -- the last declaration of a block, written with a space before the `}`
/// and no `;` -- left the cursor on that space, and `finish_declaration`'s `ends_declaration`
/// test only accepts `;`, `}` or end-of-input, so the whole sheet failed to parse with
/// "expected ';' after the declaration" at the offset of the space. The no-space spelling
/// worked, which is why the corpus (whose every `!important` is followed directly by `}` or
/// `;`) never showed it.
pub def important_after_bang
    (prop : String) (value : List Component) (after_bang : Cursor)
    : Result CssError (Pair CssDecl Cursor) :=
    let at : Cursor := skip_trivia after_bang in
    let word : String := Cursor.text at 9i64 in
    if String.beq (String.to_lowercase word) "important"
    then finish_declaration prop value Bool.true (skip_trivia (Cursor.advance at 9i64))
    else Result.err (CssError.err_syntax "expected 'important' after '!'" (Cursor.offset at))

/// Build the declaration and consume its `;`, if there is one.
///
/// A missing `;` is NOT an error when the declaration ends at `}` or at end-of-input (the last
/// declaration of a block, which every stylesheet in the tree relies on). The returned cursor is
/// past the `;` when one was there and ON the `}` when the block closes, so the caller can tell
/// the two apart -- which is what lets Phase 2's rule body own `}` without re-reading anything.
pub def finish_declaration
    (prop : String) (value : List Component) (important : Bool) (at : Cursor)
    : Result CssError (Pair CssDecl Cursor) :=
    if ends_declaration at
    then consume_semi (CssDecl.of prop value important) at
    else Result.err (CssError.err_syntax "expected ';' after the declaration" (Cursor.offset at))

/// The declaration plus the cursor past the `;` that closed it.
pub def consume_semi (decl : CssDecl) (at : Cursor) : Result CssError (Pair CssDecl Cursor) :=
    match Cursor.peek at {
        Option.none => Result.ok (Pair.pair decl at),
        Option.some b =>
            if U8.beq b 59u8
            then Result.ok (Pair.pair decl (Cursor.advance at 1i64))
            else Result.ok (Pair.pair decl at),
    }

/// Whether the declaration is already closed here: `;`, `}` or end of input.
pub def ends_declaration (at : Cursor) : Bool :=
    match Cursor.peek at {
        Option.none => true,
        Option.some b => is_terminator_byte b,
    }

/// Whether the terminator byte closes a declaration: `;` or `}`.
pub def is_terminator_byte (b : U8) : Bool :=
    if U8.beq b 59u8 then true else U8.beq b 125u8

/// An unterminated `/* … */`, reported at its own offset.
pub def unterminated (at : Cursor) : Result CssError (Pair CssDecl Cursor) :=
    Result.err (CssError.err_syntax "unterminated comment" (Cursor.offset at))
