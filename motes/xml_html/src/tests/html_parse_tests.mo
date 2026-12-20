// Parser tests for `Html.parse`.
//
// Two families, matching the parser's promise (see `src/html/parse.mo`):
//
//   * ACCEPTANCE -- one test per supported construct, plus a ROUND TRIP: for
//     every document that parses, `Html.to_string (parse s) == s` byte for
//     byte. The round trip is the strong property, because it pins the
//     constructor choice (a `<script>` that parsed as an element would
//     re-render with its body escaped, and a `br` that parsed as an element
//     would gain a `</br>`), and it is what makes "this parser reproduces what
//     it read" checkable rather than asserted.
//   * REFUSALS -- one test per construct the parser declines. Each asserts a
//     `Result.err` AND, where it matters, which KIND of error: a caller that
//     wants to tolerate unsupported-but-valid HTML filters on
//     `Html.ParseError.is_unsupported`, so `err_unsupported` versus
//     `err_syntax` is part of the contract, not a detail.
//
// `parses` and `refuses` take a `String` and answer a `Bool`, so a failing test
// names the document in its own source rather than a number.
use lib::html {
    Html.Attr, Html.Node, Html.ParseError, Html.beq, Html.to_string,
}
use lib::html::parse {Html.parse}

// ─── Helpers ───

/// Whether `source` parses to exactly the ONE node `want`.
///
/// `Html.parse` answers a `node_fragment` holding the top-level nodes, so a single-element document
/// arrives as `node_fragment [want]`. Comparing that way keeps these tests about the TREE (the
/// constructor each construct parses to) while the `round_trips` family checks the envelope.
def parses_to (source : String) (want : Html.Node) : Bool :=
    let expected : Html.Node := Html.Node.node_fragment (List.cons want List.empty) in
    match Html.parse source {
        Result.err _ => false,
        Result.ok got => Html.beq got expected
    }

/// Whether `source` parses to exactly `want` with NO fragment wrapper.
def parses_root (source : String) (want : Html.Node) : Bool :=
    match Html.parse source {
        Result.err _ => false,
        Result.ok got => Html.beq got want
    }

/// Whether `source` parses and re-renders to itself.
def round_trips (source : String) : Bool :=
    match Html.parse source {
        Result.err _ => false,
        Result.ok got => String.beq (Html.to_string got) source
    }

/// Whether `source` fails to parse.
def refuses (source : String) : Bool :=
    match Html.parse source {
        Result.err _ => true,
        Result.ok _ => false
    }

/// Whether `source` fails as UNSUPPORTED (valid HTML this parser declines).
def refuses_unsupported (source : String) : Bool :=
    match Html.parse source {
        Result.err e => Html.ParseError.is_unsupported e,
        Result.ok _ => false
    }

/// Whether `source` fails as a SYNTAX error (not well-formed HTML).
def refuses_syntax (source : String) : Bool :=
    match Html.parse source {
        Result.err e => Bool.not (Html.ParseError.is_unsupported e),
        Result.ok _ => false
    }

#[test]
def test_refuses_a_syntax_error_as_syntax : Bool :=
    refuses_syntax "<div>x</span>"

/// The error from `source`, or an error-kind placeholder when it parsed.
def parse_error (source : String) : Option Html.ParseError :=
    match Html.parse source {
        Result.err e => Option.some e,
        Result.ok _ => Option.none
    }

// ─── Text and structure ───

#[test]
def test_empty_document : Bool :=
    parses_root "" (Html.Node.node_fragment List.empty)

#[test]
def test_empty_document_round_trips : Bool :=
    round_trips ""

#[test]
def test_text_only : Bool :=
    round_trips "hello"

#[test]
def test_whitespace_between_elements : Bool :=
    round_trips "<div>a</div> <div>b</div>"

#[test]
def test_nested_elements : Bool :=
    round_trips "<div><span><b>x</b></span></div>"

#[test]
def test_empty_element : Bool :=
    round_trips "<div></div>"

#[test]
def test_multiple_roots : Bool :=
    round_trips "<h1>t</h1><p>b</p>"

// ─── Tag and attribute names ───

#[test]
def test_tag_names_are_lowercased : Bool :=
    parses_to "<DIV>x</DIV>" (Html.Node.node_element "div" List.empty [Html.Node.node_text "x"])

#[test]
def test_attribute_names_are_lowercased : Bool :=
    parses_to
        "<a HREF=\"/x\">t</a>"
        (Html.Node.node_element "a"
            (List.cons (Html.Attr.attr "href" "/x") List.empty)
            (List.cons (Html.Node.node_text "t") List.empty))

#[test]
def test_double_quoted_attribute : Bool :=
    round_trips "<a href=\"/x\">t</a>"

#[test]
def test_single_quoted_attribute : Bool :=
    parses_to
        "<a href='/x'>t</a>"
        (Html.Node.node_element "a"
            (List.cons (Html.Attr.attr "href" "/x") List.empty)
            (List.cons (Html.Node.node_text "t") List.empty))

#[test]
def test_unquoted_attribute : Bool :=
    parses_to
        "<div cls=box>x</div>"
        (Html.Node.node_element "div"
            (List.cons (Html.Attr.attr "cls" "box") List.empty)
            (List.cons (Html.Node.node_text "x") List.empty))

#[test]
def test_boolean_attribute : Bool :=
    parses_to
        "<input disabled>"
        (Html.Node.node_void "input" (List.cons (Html.Attr.bool_attr "disabled") List.empty))

#[test]
def test_multiple_attributes : Bool :=
    round_trips "<img src=\"/a.png\" alt=\"a b\">"

#[test]
def test_namespaced_attribute : Bool :=
    round_trips "<div xml:lang=\"en\">x</div>"

#[test]
def test_data_attribute : Bool :=
    round_trips "<div data-idx=\"3\">x</div>"

// ─── Void elements ───

#[test]
def test_void_br : Bool :=
    parses_to "<br>" (Html.Node.node_void "br" List.empty)

#[test]
def test_void_hr_with_attr : Bool :=
    round_trips "<hr cls=\"r\">"

#[test]
def test_void_needs_no_close_tag : Bool :=
    round_trips "<img src=\"x\"><br>"

#[test]
def test_void_self_closing_spelling : Bool :=
    parses_to "<br />" (Html.Node.node_void "br" List.empty)

#[test]
def test_void_self_closing_without_space : Bool :=
    parses_to "<br/>" (Html.Node.node_void "br" List.empty)

#[test]
def test_void_is_inside_a_block : Bool :=
    round_trips "<p>a<br>b</p>"

// ─── Raw text ───

#[test]
def test_script_body_is_verbatim : Bool :=
    parses_to
        "<script>if (a < b) {}</script>"
        (Html.Node.node_raw_text "script" List.empty "if (a < b) {}")

#[test]
def test_script_body_keeps_ampersand : Bool :=
    round_trips "<script>if (a && b) {}</script>"

#[test]
def test_style_body_is_verbatim : Bool :=
    round_trips "<style>a > b { color: red }</style>"

#[test]
def test_script_with_attributes : Bool :=
    round_trips "<script type=\"module\" src=\"/app.js\"></script>"

#[test]
def test_script_close_tag_with_space : Bool :=
    parses_to
        "<script>x</script >"
        (Html.Node.node_raw_text "script" List.empty "x")

// ─── Comments and doctype ───

#[test]
def test_comment : Bool :=
    parses_to "<!-- hi -->" (Html.Node.node_comment " hi ")

#[test]
def test_comment_inside_element : Bool :=
    round_trips "<div><!-- c --></div>"

/// The stored declaration is the part AFTER the keyword: `Html.to_string` renders
/// `"<!DOCTYPE " ++ declaration ++ ">"`, so the keyword belongs to the serializer (that is also what
/// `oak`'s document builder stores). "DOCTYPE html" round-trips as `<!DOCTYPE DOCTYPE html>`
/// otherwise.
#[test]
def test_doctype : Bool :=
    parses_to "<!DOCTYPE html>" (Html.Node.node_doctype "html")

#[test]
def test_doctype_keyword_is_case_insensitive : Bool :=
    parses_to "<!doctype html>" (Html.Node.node_doctype "html")

#[test]
def test_doctype_then_document : Bool :=
    round_trips "<!DOCTYPE html><html><body>x</body></html>"

/// A whole document, spelled once so the round-trip test reads as one line.
def full_document : String := String.concat_list [
    "<!DOCTYPE html><html><head><meta charset=\"utf-8\"><title>t</title></head>",
    "<body><h1>Hi</h1><p>a &amp; b<br>c</p></body></html>",
]

#[test]
def test_full_document_round_trips : Bool :=
    round_trips full_document

// ─── Entities ───

#[test]
def test_entity_amp : Bool :=
    parses_to "a &amp; b" (Html.Node.node_text "a & b")

#[test]
def test_entity_lt_gt : Bool :=
    parses_to "&lt;x&gt;" (Html.Node.node_text "<x>")

#[test]
def test_entity_in_attribute : Bool :=
    round_trips "<a title=\"a &amp; b\">t</a>"

#[test]
def test_entity_quot : Bool :=
    parses_to
        "<a title=\"&quot;\">t</a>"
        (Html.Node.node_element "a"
            (List.cons (Html.Attr.attr "title" "\"") List.empty)
            (List.cons (Html.Node.node_text "t") List.empty))

#[test]
def test_bare_ampersand_passes_through : Bool :=
    parses_to "a & b" (Html.Node.node_text "a & b")

// ─── Refusals: syntax ───

#[test]
def test_refuses_unclosed_element : Bool :=
    refuses "<div>x"

#[test]
def test_refuses_mismatched_close : Bool :=
    refuses "<div>x</span>"

#[test]
def test_refuses_close_with_no_open : Bool :=
    refuses "</div>"

#[test]
def test_refuses_unclosed_comment : Bool :=
    refuses "<!-- x"

#[test]
def test_refuses_unclosed_attribute_value : Bool :=
    refuses "<a href=\"x>t</a>"

#[test]
def test_refuses_empty_tag_name : Bool :=
    refuses "<>"

#[test]
def test_refuses_unclosed_start_tag : Bool :=
    refuses "<div"

#[test]
def test_unclosed_element_names_the_tag : Bool :=
    match parse_error "<div>x" {
        Option.none => false,
        Option.some e =>
            String.beq (Html.ParseError.message e) "unclosed element <div>"
    }

/// The offset is the `<` of the offending close tag, not its name: that is the byte a reader has
/// to look at, and it is the position the element walk was standing on.
#[test]
def test_error_offset_points_at_the_failure : Bool :=
    match parse_error "<div>x</span>" {
        Option.none => false,
        Option.some e => I64.beq (Html.ParseError.offset e) 6i64
    }

// ─── Refusals: unsupported (valid HTML this parser declines) ───

#[test]
def test_refuses_numeric_reference : Bool :=
    refuses_unsupported "&#38;"

#[test]
def test_refuses_unknown_named_reference : Bool :=
    refuses_unsupported "&nbsp;"

#[test]
def test_refuses_implicit_tag_closing : Bool :=
    refuses "<p>a<p>b"

#[test]
def test_refuses_non_void_self_closing : Bool :=
    refuses_unsupported "<div/>"

/// `n` nested `<div>`s around an `x`, so the depth-limit test states its own depth.
#[terminating]
def nested (n : I64) (acc : String) : String :=
    if I64.lt n 1i64 then acc else nested (I64.sub n 1i64) (String.concat "<div>" acc)

/// `n` closing tags.
#[terminating]
def closes (n : I64) (acc : String) : String :=
    if I64.lt n 1i64 then acc else closes (I64.sub n 1i64) (String.concat acc "</div>")

/// `default_depth_limit` nesting is refused; one less is accepted.
#[test]
def test_refuses_past_the_depth_limit : Bool :=
    refuses_unsupported (String.concat (nested 65i64 "x") (closes 65i64 ""))

#[test]
def test_accepts_nesting_at_the_depth_limit : Bool :=
    round_trips (String.concat (nested 64i64 "x") (closes 64i64 ""))

// ─── Error positions ───

#[test]
def test_position_of_a_first_line_error : Bool :=
    match parse_error "</div>" {
        Option.none => false,
        Option.some e => String.beq (Html.ParseError.position e "</div>") "1:1"
    }

#[test]
def test_position_after_a_newline : Bool :=
    match parse_error "<div>\n</span>" {
        Option.none => false,
        Option.some e => String.beq (Html.ParseError.position e "<div>\n</span>") "2:1"
    }

#[test]
def test_render_includes_position_and_message : Bool :=
    match parse_error "</div>" {
        Option.none => false,
        Option.some e =>
            String.beq (Html.ParseError.render e "</div>")
                "1:1: close tag with no open element"
    }
