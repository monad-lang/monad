/// The sheet walk: selector text capture, rule bodies, at-rule bodies.
///
/// `plans/library-ideas/css.md` Phase 2. The shape is one self-tail-recursive loop per level
/// (`walk_items` for a sheet and for an at-rule body -- the same loop, because a nested at-rule's
/// body IS a sheet), with the selector text captured as one verbatim `String` and the
/// declarations handed to Phase 1's grammar.
///
/// ## Selector text is captured, not parsed
///
/// A selector is read as the verbatim characters between the previous `}`/`{` and the next `{`,
/// with each run of trivia reduced to one space and `, ` after a comma. That is what `Rule.selectors`
/// stores, and Phase 3 replaces the *reader* rather than the type -- so a selector this phase does
/// not understand is still reproduced exactly, and `to_string` never has to invent one.
///
/// The capture has one rule that is not obvious: `,` splits the selector text into a LIST. Phase 3
/// wants `List String` (`Rule.selectors` already is one), and splitting at the walk costs one pass
/// while splitting later would cost a re-parse. The split respects nesting only in the trivial
/// sense that no selector can contain a comma inside brackets in this corpus; a Phase 3 grammar
/// revisits the split along with the rest.
///
/// ## Bounded work
///
/// `depth_limit` is threaded and checked on AT-RULE nesting only, which is the only form that can
/// nest in CSS. Past the limit the walk answers `err_unsupported` at the at-rule's `@`, not a stack
/// overflow -- the plan's "deep nesting is a `CssError` past a limit" property.
use std::list {}
use lib::error {CssError}
use lib::value {CssDecl, Item, Rule, Sheet}
use lib::lex {
    Cursor, at_unterminated_comment, read_components, skip_trivia, token_ident,
}
use lib::parse::decl {parse_declaration}

/// How deeply at-rules may nest before the walk refuses.
///
/// 64 is the plan's default. It exists so that a hostile or generated sheet cannot exhaust the
/// native stack: `walk_items` -> `at_rule_body` -> `walk_items` is real recursion through an
/// at-rule's body (it cannot be a loop tail call, because the closing `}` has to be checked on the
/// way out).
pub def default_depth_limit : I64 := 64i64

// ═══ The sheet ═══

/// Every item in a sheet, and the cursor where the walk stopped.
pub def parse_items (c : Cursor) : Result CssError (Pair (List Item) Cursor) :=
    walk_items c default_depth_limit List.empty

/// A whole stylesheet from source text: no trailing content beyond trivia is allowed.
pub def parse_sheet (source : String) : Result CssError Sheet :=
    match parse_items (Cursor.of source) {
        Result.err e => Result.err e,
        Result.ok pair => sheet_from pair,
    }

/// The walk's result as a `Sheet`, demanding only trivia remain.
pub def sheet_from (pair : Pair (List Item) Cursor) : Result CssError Sheet :=
    match pair {
        Pair.pair items at => finish_sheet items (skip_trivia at),
    }

/// Build the sheet, refusing leftover text.
pub def finish_sheet (items : List Item) (at : Cursor) : Result CssError Sheet :=
    if Cursor.at_end at
    then Result.ok (Sheet.of items)
    else Result.err (CssError.err_syntax "expected a rule, an at-rule, or end of input" (Cursor.offset at))

/// The item loop: skip trivia, then a rule, an at-rule, or the `}` that closes this body.
///
/// `acc` is reversed and reversed once at the end. `remaining` counts the at-rule nesting still
/// allowed; every at-rule body takes one, and 0 is `err_unsupported` rather than a stack overflow.
#[terminating]
pub def walk_items (c : Cursor) (remaining : I64) (acc : List Item) : Result CssError (Pair (List Item) Cursor) :=
    let at : Cursor := skip_trivia c in
    if at_unterminated_comment at then unterminated at
    else
        match Cursor.peek at {
            Option.none => Result.ok (Pair.pair (List.reverse acc) at),
            Option.some b => walk_item at b remaining acc,
        }

/// One item, chosen by its lead byte: `@` an at-rule, `}` the end of a body, anything else a rule.
///
/// A separate def from `walk_items` because the `Option.some b` binder is typed by the payload
/// variable; a `(b : U8)` parameter is `Copy`, which is what lets the byte be tested more than
/// once without an affine warning (the `number_body_out` shape `lex.mo` uses).
#[terminating]
pub def walk_item
    (at : Cursor) (b : U8) (remaining : I64) (acc : List Item)
    : Result CssError (Pair (List Item) Cursor) :=
    if U8.beq b 64u8 then at_rule at remaining acc
    else if U8.beq b 125u8 then close_body at acc
    else rule at remaining acc

/// `}`: this body ends here. The caller decides whether that is legal (a top-level `}` is not).
pub def close_body (at : Cursor) (acc : List Item) : Result CssError (Pair (List Item) Cursor) :=
    Result.ok (Pair.pair (List.reverse acc) at)

// ═══ Rules ═══

/// A rule: selector text up to `{`, then the declaration body up to `}`.
#[terminating]
pub def rule (at : Cursor) (remaining : I64) (acc : List Item) : Result CssError (Pair (List Item) Cursor) :=
    match selector_text at {
        Result.err e => Result.err e,
        Result.ok pair => rule_after_selector pair remaining acc,
    }

/// The selector is captured; its `{` is already consumed by `selector_text`.
pub def rule_after_selector
    (pair : Pair (List String) Cursor) (remaining : I64) (acc : List Item)
    : Result CssError (Pair (List Item) Cursor) :=
    match pair {
        Pair.pair selectors after_brace => rule_body selectors after_brace remaining acc,
    }

/// `selectors { decls }`, and continue the enclosing loop.
#[terminating]
pub def rule_body
    (selectors : List String) (body_at : Cursor) (remaining : I64) (acc : List Item)
    : Result CssError (Pair (List Item) Cursor) :=
    match declarations body_at List.empty {
        Result.err e => Result.err e,
        Result.ok pair => continue_after_rule selectors pair remaining acc,
    }

/// The declaration list is read, its `}` consumed; wrap it in a `Rule` and carry on.
#[terminating]
pub def continue_after_rule
    (selectors : List String) (pair : Pair (List CssDecl) Cursor) (remaining : I64) (acc : List Item)
    : Result CssError (Pair (List Item) Cursor) :=
    match pair {
        Pair.pair decls after_brace =>
            let item : Item := Item.item_rule (Rule.of selectors decls) in
            walk_items after_brace remaining (List.cons item acc),
    }

/// Every declaration up to the `}`, and the cursor past it.
///
/// The `;`-less last declaration is handled by Phase 1's grammar (`ends_declaration` accepts `}`),
/// so this loop is uniform: parse one, continue, stop at `}`.
#[terminating]
pub def declarations (c : Cursor) (acc : List CssDecl) : Result CssError (Pair (List CssDecl) Cursor) :=
    let at : Cursor := skip_trivia c in
    match Cursor.peek at {
        Option.none =>
            Result.err (CssError.err_syntax "unterminated rule body: expected '}'" (Cursor.offset at)),
        Option.some b => declaration_step at b acc,
    }

/// One declaration, or the `}` that ends the body.
#[terminating]
pub def declaration_step (at : Cursor) (b : U8) (acc : List CssDecl) : Result CssError (Pair (List CssDecl) Cursor) :=
    if U8.beq b 125u8
    then Result.ok (Pair.pair (List.reverse acc) (Cursor.advance at 1i64))
    else declaration_next at acc

/// A declaration, then the loop again.
#[terminating]
pub def declaration_next (at : Cursor) (acc : List CssDecl) : Result CssError (Pair (List CssDecl) Cursor) :=
    match parse_declaration at {
        Result.err e => Result.err e,
        Result.ok pair => declaration_landed pair acc,
    }

/// The parsed declaration pushed onto the accumulator, then the loop continues.
#[terminating]
pub def declaration_landed
    (pair : Pair CssDecl Cursor) (acc : List CssDecl)
    : Result CssError (Pair (List CssDecl) Cursor) :=
    match pair {
        Pair.pair decl after => declarations after (List.cons decl acc),
    }

// ═══ Selector text ═══

/// The selector list as source spellings, and the cursor just past its `{`.
///
/// Total over the bytes (it stops at `{`, `}` or end of input); an empty selector list is an error
/// at the `{`, because `{ color: red }` has no subject and would print back as a rule with no
/// selector. `,` splits, and each side is trimmed -- which is the normalisation the printer's
/// `", "` join expects.
pub def selector_text (c : Cursor) : Result CssError (Pair (List String) Cursor) :=
    selector_bytes c List.empty List.empty

/// The raw capture, reversed-accumulated as a `List String` of pieces.
#[terminating]
pub def selector_bytes
    (c : Cursor) (pieces : List String) (parts : List String)
    : Result CssError (Pair (List String) Cursor) :=
    match Cursor.peek c {
        Option.none =>
            Result.err (CssError.err_syntax "expected '{' after the selector" (Cursor.offset c)),
        Option.some b => selector_byte c b pieces parts,
    }

/// One byte of selector text.
#[terminating]
pub def selector_byte
    (c : Cursor) (b : U8) (pieces : List String) (parts : List String)
    : Result CssError (Pair (List String) Cursor) :=
    if U8.beq b 123u8 then selector_close c pieces parts
    else if U8.beq b 125u8
    then Result.err (CssError.err_syntax "unexpected '}' in a selector" (Cursor.offset c))
    else if U8.beq b 47u8 then selector_slash c pieces parts
    else if is_selector_space b then selector_space c pieces parts
    else selector_piece c b pieces parts

/// A `{`: close the last selector part and finish.
#[terminating]
pub def selector_close
    (c : Cursor) (pieces : List String) (parts : List String)
    : Result CssError (Pair (List String) Cursor) :=
    let last : String := tidy (String.concat_all (List.reverse pieces)) in
    let after : Cursor := Cursor.advance c 1i64 in
    if String.is_empty last
    then
        // An empty part at the end means the `{` followed a comma or nothing at all.
        selector_close_empty after parts
    else Result.ok (Pair.pair (List.reverse (List.cons last parts)) after)

/// The `{` with no trailing part: legal only when earlier parts exist (`a, {` is not).
pub def selector_close_empty
    (after : Cursor) (parts : List String)
    : Result CssError (Pair (List String) Cursor) :=
    match parts {
        List.empty =>
            Result.err (CssError.err_syntax "expected a selector before '{'" (Cursor.offset after)),
        List.cons head tail => Result.ok (Pair.pair (List.reverse (List.cons head tail)) after),
    }

/// A `,`: close this part and start the next.
#[terminating]
pub def selector_comma
    (c : Cursor) (pieces : List String) (parts : List String)
    : Result CssError (Pair (List String) Cursor) :=
    let part : String := tidy (String.concat_all (List.reverse pieces)) in
    if String.is_empty part
    then Result.err (CssError.err_syntax "empty selector before ','" (Cursor.offset c))
    else selector_bytes (Cursor.advance c 1i64) List.empty (List.cons part parts)

/// A `/`: a comment starts, or the byte is part of the selector.
#[terminating]
pub def selector_slash
    (c : Cursor) (pieces : List String) (parts : List String)
    : Result CssError (Pair (List String) Cursor) :=
    let after : Cursor := skip_trivia c in
    if I64.beq (Cursor.offset after) (Cursor.offset c)
    then selector_piece c 47u8 pieces parts
    else selector_bytes after pieces parts

/// A whitespace run collapses to one space (the printer's own normalisation).
#[terminating]
pub def selector_space
    (c : Cursor) (pieces : List String) (parts : List String)
    : Result CssError (Pair (List String) Cursor) :=
    let after : Cursor := skip_trivia c in
    selector_bytes after (List.cons " " pieces) parts

/// An ordinary byte of selector text.
#[terminating]
pub def selector_piece
    (c : Cursor) (b : U8) (pieces : List String) (parts : List String)
    : Result CssError (Pair (List String) Cursor) :=
    if U8.beq b 44u8 then selector_comma c pieces parts
    else selector_bytes (Cursor.advance c 1i64) (List.cons (Cursor.text c 1i64) pieces) parts

/// Whether a piece list is empty.
pub def is_empty_pieces (ps : List String) : Bool :=
    match ps {
        List.empty => true,
        List.cons _ _ => false,
    }

/// Whether a selector-part list is empty.
pub def is_empty_parts (ps : List String) : Bool :=
    match ps {
        List.empty => true,
        List.cons _ _ => false,
    }

/// Whether `b` is selector whitespace. CSS's four, the same set `lex.is_css_space` accepts.
pub def is_selector_space (b : U8) : Bool :=
    let n : I64 := U8.to_i64 b in
    if I64.beq n 32i64 then true
    else if I64.beq n 9i64 then true
    else if I64.beq n 10i64 then true
    else I64.beq n 13i64

/// `s` with its ends trimmed.
///
/// NOT an interior collapse. Interior runs are already one space each -- `selector_space` and
/// `prelude_space` push exactly ONE space per trivia run -- so a collapse here would be dead work.
/// It would also be WRONG for a selector: `String.trim` is safe, but a general collapse would
/// rewrite the interior of an attribute value (`[title="a  b"]`) which the capture keeps verbatim
/// on purpose.
pub def tidy (s : String) : String :=
    String.trim s

// ═══ At-rules ═══

/// `@name prelude` followed by `;` (block-less) or `{ body }`.
#[terminating]
pub def at_rule (at : Cursor) (remaining : I64) (acc : List Item) : Result CssError (Pair (List Item) Cursor) :=
    if I64.lt remaining 1i64
    then Result.err (CssError.err_unsupported "at-rules nested too deeply" (Cursor.offset at))
    else at_rule_named at remaining acc

/// The `@` is consumed; read the name.
#[terminating]
pub def at_rule_named (at : Cursor) (remaining : I64) (acc : List Item) : Result CssError (Pair (List Item) Cursor) :=
    let after_at : Cursor := Cursor.advance at 1i64 in
    let name : String := token_ident after_at in
    if String.is_empty name
    then Result.err (CssError.err_syntax "expected an at-rule name after '@'" (Cursor.offset after_at))
    else
        at_rule_prelude name (Cursor.advance after_at (String.length name)) remaining acc

/// The prelude runs verbatim up to `;` or `{`.
#[terminating]
pub def at_rule_prelude
    (name : String) (c : Cursor) (remaining : I64) (acc : List Item)
    : Result CssError (Pair (List Item) Cursor) :=
    match prelude_text c List.empty {
        Result.err e => Result.err e,
        Result.ok pair => at_rule_after_prelude name pair remaining acc,
    }

/// The prelude is captured; a `;` makes a block-less at-rule and `{` a nested one.
pub def at_rule_after_prelude
    (name : String) (pair : Pair String Cursor) (remaining : I64) (acc : List Item)
    : Result CssError (Pair (List Item) Cursor) :=
    match pair {
        Pair.pair prelude after => at_rule_shape name prelude after remaining acc,
    }

/// Which form the at-rule takes, from the byte after its prelude.
#[terminating]
pub def at_rule_shape
    (name : String) (prelude : String) (after : Cursor) (remaining : I64) (acc : List Item)
    : Result CssError (Pair (List Item) Cursor) :=
    match Cursor.peek after {
        Option.none =>
            // A block-less at-rule at end of input: `@import url(x)` with no `;`.
            let item : Item := Item.item_at_rule name prelude List.empty in
            Result.ok (Pair.pair (List.reverse (List.cons item acc)) after),
        Option.some b => at_rule_form name prelude after b remaining acc,
    }

/// The at-rule's form, from its terminator byte -- a TYPED `(b : U8)` because this tests it twice.
#[terminating]
pub def at_rule_form
    (name : String) (prelude : String) (after : Cursor) (b : U8) (remaining : I64) (acc : List Item)
    : Result CssError (Pair (List Item) Cursor) :=
    if U8.beq b 59u8
    then
        let item : Item := Item.item_at_rule name prelude List.empty in
        walk_items (Cursor.advance after 1i64) remaining (List.cons item acc)
    else if U8.beq b 123u8
    then at_rule_body name prelude (Cursor.advance after 1i64) remaining acc
    else
        Result.err
            (CssError.err_syntax "expected ';' or '{' after an at-rule prelude" (Cursor.offset after))

/// The body of a nested at-rule: a sheet, then its `}`.
///
/// THE recursion the depth limit exists for: `at_rule_body` -> `walk_items` -> `walk_item` ->
/// `at_rule` -> here, and the closing `}` has to be checked on the way out, so it cannot be a loop.
#[terminating]
pub def at_rule_body
    (name : String) (prelude : String) (body_at : Cursor) (remaining : I64) (acc : List Item)
    : Result CssError (Pair (List Item) Cursor) :=
    match walk_items body_at (I64.sub remaining 1i64) List.empty {
        Result.err e => Result.err e,
        Result.ok pair => at_rule_closed name prelude pair remaining acc,
    }

/// The body items are read; consume its `}` and continue the enclosing loop.
pub def at_rule_closed
    (name : String) (prelude : String) (pair : Pair (List Item) Cursor) (remaining : I64) (acc : List Item)
    : Result CssError (Pair (List Item) Cursor) :=
    match pair {
        Pair.pair body after => at_rule_brace name prelude body after remaining acc,
    }

/// The `}` that closes the at-rule's body must be there.
#[terminating]
pub def at_rule_brace
    (name : String) (prelude : String) (body : List Item) (after : Cursor) (remaining : I64) (acc : List Item)
    : Result CssError (Pair (List Item) Cursor) :=
    match Cursor.peek after {
        Option.none =>
            Result.err
                (CssError.err_syntax "unterminated at-rule body: expected '}'" (Cursor.offset after)),
        Option.some b =>
            if U8.beq b 125u8
            then
                let item : Item := Item.item_at_rule name prelude body in
                walk_items (Cursor.advance after 1i64) remaining (List.cons item acc)
            else
                Result.err (CssError.err_syntax "expected '}' closing the at-rule" (Cursor.offset after)),
    }

/// The prelude's source text, ends trimmed, together with the cursor at its terminator (`;` or `{`).
///
/// Trivia is skipped as it goes, so a prelude that is only whitespace comes back `""` -- which is
/// what `@media` written with a block of rules and no condition needs.
#[terminating]
pub def prelude_text (c : Cursor) (pieces : List String) : Result CssError (Pair String Cursor) :=
    match Cursor.peek c {
        Option.none =>
            Result.err (CssError.err_syntax "expected ';' or '{' after an at-rule" (Cursor.offset c)),
        Option.some b => prelude_byte c b pieces,
    }

/// One byte of a prelude.
#[terminating]
pub def prelude_byte (c : Cursor) (b : U8) (pieces : List String) : Result CssError (Pair String Cursor) :=
    if U8.beq b 59u8 then prelude_done c pieces
    else if U8.beq b 123u8 then prelude_done c pieces
    else if U8.beq b 47u8 then prelude_slash c pieces
    else if is_selector_space b then prelude_space c pieces
    else prelude_text (Cursor.advance c 1i64) (List.cons (Cursor.text c 1i64) pieces)

/// A `/`: a comment (skipped) or a literal slash.
#[terminating]
pub def prelude_slash (c : Cursor) (pieces : List String) : Result CssError (Pair String Cursor) :=
    let after : Cursor := skip_trivia c in
    if I64.beq (Cursor.offset after) (Cursor.offset c)
    then prelude_text (Cursor.advance c 1i64) (List.cons "/" pieces)
    else prelude_text after pieces

/// A whitespace run: one space, unless the prelude is still empty (leading trivia).
#[terminating]
pub def prelude_space (c : Cursor) (pieces : List String) : Result CssError (Pair String Cursor) :=
    let after : Cursor := skip_trivia c in
    match pieces {
        List.empty => prelude_text after List.empty,
        List.cons head tail => prelude_text after (List.cons " " (List.cons head tail)),
    }

/// The finished prelude and the cursor at its terminator.
#[terminating]
pub def prelude_done (c : Cursor) (pieces : List String) : Result CssError (Pair String Cursor) :=
    Result.ok (Pair.pair (tidy (String.concat_all (List.reverse pieces))) c)

/// An unterminated `/* … */`, reported at its own offset.
pub def unterminated (at : Cursor) : Result CssError (Pair (List Item) Cursor) :=
    Result.err (CssError.err_syntax "unterminated comment" (Cursor.offset at))
