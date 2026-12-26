/// The user-agent stylesheet: what a browser gives a page that no author styled.
///
/// `plans/products/understory-architecture.md` S12 group B's first item. Without it the
/// engine's initial value for `display` is `block` and there is no second opinion, so an
/// unstyled `span`, `a`, `code`, `em` or `strong` is a BLOCK -- every inline element a page
/// forgot to style stacks on its own line -- and `head`, `title` and `style` render as visible
/// text (`<title>` is the first thing on the page).
///
/// ## Where these rules sit in the cascade, and why it is not "prepended to the list"
///
/// `motes/css` already ranks by ORIGIN (`cascade.mo`'s `origin_rank`: user-agent < user <
/// author for a normal declaration, and the direction FLIPS for `!important`). So the UA
/// sheet must arrive as a `Sheet` ranked at `Origin.origin_user_agent`, not as a sheet a
/// caller appends to the author's list -- appending would make it an AUTHOR sheet, and
/// `p { display: block }` from here would then beat an author's `p { display: inline }`
/// on source order alone. `style.mo` carries the origin alongside each parsed sheet for
/// exactly this reason.
///
/// ## Why a DATA structure and not a string
///
/// The alternative spelling is `ua_css : String` run through `Css.parse` once per frame. That
/// costs a parse per frame for rules that never change, and it makes the UA sheet's CONTENT
/// unreviewable (`Css.parse` cannot fail here, so a typo becomes a silently missing rule).
/// Built as values, every rule below is a line of code a test can point at, and
/// `ua_sheet_tests.mo` asserts the ones a page is unreadable without.
///
/// The declarations are also the engine's answer to "what is `display` when nothing says":
/// `computed.mo`'s `ComputedStyle.initial` stays `display_block` because that IS CSS's initial
/// value, and the UA sheet is what makes `span` `inline`. Setting the initial value to
/// `inline` would make every unknown element inline, which is not what a browser does either.
use css::lib {CssDecl, Component, Item, Rule, Sheet}
use css::lib {CssDecl.plain, Component.ident, Component.number, Item.rule, Rule.of, Sheet.of}

// The declarations are built from `Component.ident`/`Component.number` rather than by parsing
// a CSS string, so each rule below reads as its own CSS and a typo is a compile error rather
// than a rule that quietly does not exist.

/// `display: <keyword>`.
def display (word : String) : List CssDecl :=
    List.cons (CssDecl.plain "display" (List.cons (Component.ident word) List.empty)) List.empty

/// `margin: 0` -- HTML's default MARGIN is why an unstyled page has space around its body and
/// between its paragraphs, and it is also the reason a page that sets `margin: 0` on `body`
/// looks the way its author expected.
def zero_margin : List CssDecl :=
    List.cons (CssDecl.plain "margin" (List.cons (Component.number "0") List.empty)) List.empty

/// `font-size: <n>em` at the UA sheet's own scale.
///
/// `em` here resolves against the element's INHERITED size (`computed.mo`'s `font_size_of`),
/// which is exactly how `h1 { font-size: 2em }` means "twice the parent" in a browser. Writing
/// `32px` instead would be a different rule: it would not scale under a page that sets a root
/// font size.
def em (n : String) : List CssDecl :=
    List.cons
        (CssDecl.plain "font-size" (List.cons (Component.number (String.concat n "em")) List.empty))
        List.empty

/// `line-height: <n>` -- a unitless multiplier, which is CSS's own form and the one that
/// inherits as a RATIO rather than as a fixed height.
def line_height (n : String) : List CssDecl :=
    List.cons
        (CssDecl.plain "line-height" (List.cons (Component.number n) List.empty))
        List.empty

/// A heading's two declarations: its `em` scale and its `line-height` ratio.
def heading (scale : F64) (ratio : F64) : List CssDecl :=
    List.append (em (f64_text scale)) (line_height (f64_text ratio))

/// A `F64` as decimal text, with no trailing zero: `2.0` is `"2"`, `1.5` is `"1.5"`, `1.17` is
/// `"1.17"`.
///
/// Written rather than formatted: the values are the UA sheet's own few constants (2, 1.5, 1.17,
/// 1.2, 1.25, 1.3, 1.35, 1.4, 1.0, 0.83, 0.67) and all are exact at two decimal places, so
/// multiplying by 100 and dividing integers reproduces them exactly. `std::fmt`'s `show` would
/// work too but a UA sheet has no business depending on the formatter for six constants.
///
/// The two-digit case is `frac >= 10`; the one-digit case needs `frac` a multiple of ten, and
/// `1.50` (which `String.concat` of `1` + `.` + `50` would produce) is not what a stylesheet
/// means by 1.5 -- a UA rule that wrote `1.50em` would round-trip differently from a hand-written
/// `1.5em`.
pub def f64_text (v : F64) : String :=
    let hundredths : I64 := F64.to_i64 (v * 100.0) in
    let whole : I64 := I64.div hundredths 100i64 in
    let frac : I64 := I64.sub hundredths (I64.mul whole 100i64) in
    if I64.beq frac 0i64 then I64.to_string whole
    else if I64.lt frac 10i64
    then String.concat (I64.to_string whole)
        (String.concat ".0" (I64.to_string frac))
    else if I64.beq (I64.mul (I64.div frac 10i64) 10i64) frac
    then String.concat (I64.to_string whole)
        (String.concat "." (I64.to_string (I64.div frac 10i64)))
    else String.concat (I64.to_string whole)
        (String.concat "." (I64.to_string frac))

/// `margin: a b` (vertical, then horizontal).
def margins (vertical : String) (horizontal : String) : List CssDecl :=
    List.cons
        (CssDecl.plain "margin"
            (List.cons (Component.number vertical) (List.cons (Component.number horizontal) List.empty)))
        List.empty

/// A rule with one selector.
def rule (selector : String) (decls : List CssDecl) : Item :=
    Item.rule (Rule.of (List.cons selector List.empty) decls)

/// A rule whose selector list is given, so the block-element groups below read as one line
/// each rather than as one rule per tag.
def rule_of (selectors : List String) (decls : List CssDecl) : Item :=
    Item.rule (Rule.of selectors decls)

/// The selectors of HTML's block-level elements.
///
/// Written as list literals rather than as nested `List.cons`: the nesting runs thirty levels
/// deep, and a miscounted parenthesis there is a compile error at the END of the list whose
/// message names nothing useful (the first version of this file reported `unknown declaration`
/// at a column past the last `)`).
///
/// Deliberately the SHORT list of elements a page actually uses rather than the full HTML
/// block list: every entry is a rule someone must keep right, and an element this list misses
/// is `display: block` already (`computed.mo`'s initial value), so the omission is the
/// conservative direction. The INLINE list is the load-bearing one; getting an element wrong
/// there makes it a block and every line of prose that contains it breaks.
def block_selectors : List String :=
    ["html", "body", "div", "p", "blockquote", "figure", "figcaption",
        "ul", "ol", "li", "dl", "dt", "dd", "pre", "table", "thead", "tbody",
        "tr", "td", "th", "section", "article", "nav", "aside", "header",
        "footer", "main", "address", "form", "fieldset", "hr", "details",
        "summary"]

/// The selectors of HTML's inline elements: the elements whose being a BLOCK is the bug this
/// module exists to fix.
///
/// `br` is here and it is nearly meaningless in v1: an element box for a line break would be
/// the right answer, but the engine has no `br` rule anywhere (`layout.mo` has no notion of
/// it), so this only stops it pushing a block band. Making `br` break a line is a layout
/// change, not a UA one, and it is recorded as an open item rather than pretended here.
def inline_selectors : List String :=
    ["span", "a", "em", "strong", "b", "i", "u", "s", "small", "big", "code",
        "kbd", "samp", "var", "abbr", "cite", "q", "sub", "sup", "time", "label",
        "button", "select", "textarea", "img", "br"]

/// The heading elements, which are blocks at a size larger than body text.
def heading_selectors : List String :=
    ["h1", "h2", "h3", "h4", "h5", "h6"]

/// The document's metadata: never rendered.
///
/// `head`, `title`, `style`, `script`, `link`, `meta` and `base` hold data ABOUT the document
/// and HTML's UA sheet gives every one of them `display: none`. Without this, `<title>T</title>`
/// puts "T" at the top of the page -- which is what the engine did before this module existed,
/// and it is the single most visible consequence of having no UA sheet.
///
/// A `script` element reaches the arena as a childless element (`markup.mo` drops its body),
/// so hiding it draws nothing either way; it is listed because its absence from the list is
/// the kind of omission a later body-preserving parse would turn into a visible script.
def metadata_selectors : List String :=
    ["head", "title", "style", "script", "link", "meta", "base", "template"]

/// The rules, in one item list.
///
/// The ORDER here is irrelevant to the cascade (every rule is `origin_user_agent` and
/// specificity decides), which is why it is written as the reading order of a UA sheet rather
/// than as a ranking.
///
/// The margins are the ones a browser actually applies, restricted to the properties
/// `computed.mo` resolves AND a stage consumes (`margin`, `font-size`, `line-height`): HTML's
/// default `body` margin, the `1em` vertical rhythm between paragraphs and lists, and the heading
/// scale. `font-weight`, `text-align` and the list markers are NOT here: `font-weight` needs a
/// measurer that knows about faces and `text-align` needs paint to know a line's leftover width
/// (§12 group B's third item), and a declaration no stage reads would make the sheet look more
/// complete than the engine is.
def items : List Item :=
    [rule_of metadata_selectors (display "none"),
        rule_of inline_selectors (display "inline"),
        rule_of block_selectors (display "block"),
        rule_of heading_selectors (display "block"),
        rule "body" (margins "8px" "8px"),
        rule "p" (margins "1em" "0"),
        // The headings get their scale AND the tighter line box HTML gives them: a 32 px heading
        // on a 26.4 px body line-height would sit in a 2-line-tall box otherwise.
        rule "h1" (heading 2.0 1.2),
        rule "h2" (heading 1.5 1.25),
        rule "h3" (heading 1.17 1.3),
        rule "h4" (heading 1.0 1.35),
        rule "h5" (heading 0.83 1.4),
        rule "h6" (heading 0.67 1.4),
        rule "ul" (margins "1em" "0"),
        rule "ol" (margins "1em" "0"),
        rule "pre" (margins "1em" "0"),
        rule "blockquote" (margins "1em" "40px"),
        rule "hr" zero_margin]

/// The user-agent sheet.
///
/// `Sheet.of items`: a `Sheet`, not a string, so a caller hands it to `style_cascade` beside
/// the author's sheets and `style.mo` ranks it as `origin_user_agent`. It is a pure VALUE --
/// built once here, duplicated per frame by reference -- so a frame pays nothing for it beyond
/// the cascade's `x rules` term, which `bench/src/style_bench.mo` measures as linear.
pub def ua_sheet : Sheet :=
    Sheet.of items

/// The user-agent sheet as a one-element list, for a caller that wants to CONCATENATE rather
/// than to pass it separately.
///
/// `style_cascade` takes the UA sheet as its own first argument (`style_with_ua`), because that
/// is where the origin is decided; this list form exists for a caller composing a stylesheet
/// SET (`Stage.real`'s `sheets`, a test's fixture) where every sheet is a `Sheet` and the
/// distinction lives in the argument, not in the value.
pub def ua_sheets : List Sheet :=
    List.cons ua_sheet List.empty
