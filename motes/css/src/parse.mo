/// The parse entry points: a declaration today, a whole sheet at Phase 2.
///
/// `plans/library-ideas/css.md`'s layout has `src/parse.mo` as the module a caller names
/// (`Css.parse`). Phase 1 lands the declaration half; the sheet walk (`parse/rule.mo`, the
/// selector-text capture, at-rule bodies) is Phase 2, and it will add its entry points HERE
/// rather than change the shape of the ones below.
///
/// The two functions a caller needs today are `parse_declaration` (one declaration, cursor in
/// and out) and `parse_declaration_text` (one declaration, a `String` in and a `Result` out).
/// The second exists because it is what a test can assert on and what a formatter will call;
/// it is not a convenience wrapper over a hidden stateful parser.
use lib::error {CssError}
use std::list {}
use lib::value {CssDecl, Item, Sheet}
use lib::lex {Cursor, skip_trivia}
use lib::parse::decl {parse_declaration}
use lib::parse::rule {parse_sheet, walk_items, sheet_from}

// ═══ Sheets (Phase 2) ═══

/// A whole stylesheet. The entry point `plans/library-ideas/css.md` calls `Css.parse`.
///
/// Returns a `Result` and never throws or loops: every loop in the walk decreases on a byte
/// offset, and the one place the walk recurses through an at-rule body is bounded by
/// `default_depth_limit`.
pub def Css.parse (source : String) : Result CssError Sheet :=
    parse_sheet source

/// A sheet, with the at-rule nesting limit the caller chooses.
///
/// The plan's `parse_with`. Threading the limit rather than fixing it is what lets a caller
/// refuse deep nesting sooner (an LSP validating an untrusted paste) or allow more (a generator
/// emitting a fixed, known-deep prelude).
pub def Css.parse_with (depth_limit : I64) (source : String) : Result CssError Sheet :=
    match walk_items (Cursor.of source) depth_limit List.empty {
        Result.err e => Result.err e,
        Result.ok pair => sheet_from pair,
    }

// ═══ Declarations (Phase 1) ═══

/// One declaration, and the cursor just past its `;`.
pub def Css.parse_declaration (c : Cursor) : Result CssError (Pair CssDecl Cursor) :=
    parse_declaration c

/// One declaration from a whole `String`, requiring that nothing but trivia follows it.
///
/// Trailing trivia is ALLOWED and trailing text is not: `"color: red;"` and `"color: red;  \n"`
/// both parse, `"color: red; background: blue;"` does not. That is the contract a
/// `parse_declaration`-shaped caller wants -- "read this one declaration" -- and it is what lets
/// the round-trip tests state their property without a sheet grammar existing yet.
pub def Css.parse_declaration_text (source : String) : Result CssError CssDecl :=
    match parse_declaration (Cursor.of source) {
        Result.err e => Result.err e,
        Result.ok pair => check_declaration_end pair,
    }

/// The remainder of `parse_declaration_text`: only trivia may follow.
pub def check_declaration_end (pair : Pair CssDecl Cursor) : Result CssError CssDecl :=
    match pair {
        Pair.pair decl after => declaration_end_is_trivia decl after,
    }

/// The remainder of `parse_declaration_text`: only trivia may follow, and `after` is the
/// cursor the declaration parser consumed (one declaration exactly).
///
/// `parse_declaration` already consumed a `;` if there was one, leaving the cursor at `}`,
/// at end-of-input, or at a byte it could not account for. Skipping trivia and demanding the
/// end is therefore the whole test -- the `ends_declaration` arm is what makes `"color: red;}"`
/// parse (the `}` is the rule body's, and a Phase 2 caller passes a cursor instead of a
/// whole string).
pub def declaration_end_is_trivia (decl : CssDecl) (after : Cursor) : Result CssError CssDecl :=
    let rest : Cursor := skip_trivia after in
    if Cursor.at_end rest then Result.ok decl
    else trailing_text decl rest

/// The non-empty remainder: a `}` closes the enclosing block and is legal, anything else is
/// trailing text at a known offset.
pub def trailing_text (decl : CssDecl) (rest : Cursor) : Result CssError CssDecl :=
    match Cursor.peek rest {
        Option.none => Result.ok decl,
        Option.some b =>
            if is_close_brace b then Result.ok decl
            else
                Result.err
                    (CssError.err_syntax "trailing text after the declaration" (Cursor.offset rest)),
    }

/// Whether `b` is `}`.
pub def is_close_brace (b : U8) : Bool := U8.beq b 125u8
