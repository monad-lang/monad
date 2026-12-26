/// The pages, as strings. No `oak` in W1 on purpose: the web plan puts the
/// typed Oak views in W2, and a read-only board does not need a component
/// system to emit five hundred table rows. Every value that comes from a plan
/// file is either escaped by `xml_html`'s serializer (text and attribute
/// nodes) or rendered through `Markdown.to_html`, whose DEFAULT options are
/// `allow_raw_html := false` and `safe_urls := true`
/// (`motes/markdown/src/options.mo:42-44`) -- so a plan body cannot inject
/// markup or a `javascript:` link. That matters because a plans repo is a
/// clone of someone else's repository, and its plans are text this app never
/// authored.
///
/// This module is PURE (strings in, strings out), which is what lets
/// `tests/board_tests.mo` pin the rendering without a socket.
use init::string {}
use init::list {}
use std::list {List.filter, List.intercalate}
use xml_html::html {Html.Node, Html.Attr, Html.to_string}
use markdown::parse {Markdown.parse}
use markdown::html {Markdown.to_html}
use json::json {Json, Json.make_str}
use weaver_web::board {BoardPage, BoardParts, WebBoardRow}

// ── small constructors ──────────────────────────────────────────────────

def txt (s : String) : Html.Node :=
    Html.Node.node_text s

/// `tag [attrs] [children]`.
def el (tag : String) (attrs : List Html.Attr) (children : List Html.Node) : Html.Node :=
    Html.Node.node_element tag attrs children

def attr (name : String) (value : String) : Html.Attr :=
    Html.Attr.attr name value

/// `<tag>s</tag>` with no attributes.
def text_el (tag : String) (s : String) : Html.Node :=
    el tag List.empty [txt s]

/// `<a href="href">label</a>`.
def link (href : String) (label : String) : Html.Node :=
    el "a" [attr "href" href] [txt label]

/// A `<meta>` in the head, spelled as the void form `xml_html` has for it.
def meta (name : String) (content : String) : Html.Node :=
    Html.Node.node_void "meta" [attr "name" name, attr "content" content]

/// A Markdown plan body as HTML, through the SAFE default options.
///
/// `Markdown.parse` (not `parse_with`) uses `Markdown.default_options`, which
/// keeps GFM tables/lists on and frontmatter OFF -- the last one matters here:
/// a plan body that opens with `---` must render as a rule and text, not be
/// swallowed as metadata the board has already shown separately.
def markdown_html (body : String) : Html.Node :=
    Markdown.to_html (Markdown.parse body)

/// The document frame every page shares.
///
/// `<html>` is written with a `lang` attribute and `charset` as a real meta
/// child, because `Html.RenderOpts.charset` is consulted by `oak`'s document
/// builder and not by `Html.to_string` -- spelling it here keeps the page
/// self-describing without depending on that option.
def document (title : String) (body_children : List Html.Node) : String :=
    let head : Html.Node :=
        el "head" List.empty
            [Html.Node.node_void "meta" [attr "charset" "utf-8"],
                meta "viewport" "width=device-width,initial-scale=1",
                text_el "title" title,
                el "style" List.empty [txt page_css]] in
    let body : Html.Node := el "body" List.empty body_children in
    String.concat "<!DOCTYPE html>\n"
        (Html.to_string (el "html" [attr "lang" "en"] [head, body]))

/// One stylesheet, inline: the board is a local tool, and a second request
/// for a `.css` file is a second surface to authenticate and serve.
def page_css : String :=
    String.concat_list [
        "body{font:14px/1.5 system-ui,sans-serif;margin:2rem auto;max-width:70rem;padding:0 1rem;color:#1a1a1a}",
        "h1{font-size:1.5rem;margin:0 0 .25rem}",
        "h2{font-size:1.15rem;margin:2rem 0 .5rem}",
        ".meta{color:#666;margin:0 0 1.5rem}",
        "table{border-collapse:collapse;width:100%}",
        "th,td{text-align:left;padding:.3rem .5rem;border-bottom:1px solid #e5e5e5;vertical-align:top}",
        "th{font-weight:600;background:#fafafa;position:sticky;top:0}",
        "td.key{font-family:ui-monospace,monospace;font-size:.85em;white-space:nowrap}",
        "code,pre{font-family:ui-monospace,monospace;background:#f5f5f5}",
        "pre{padding:.75rem;overflow:auto}",
        "blockquote{border-left:3px solid #ddd;margin:0;padding-left:1rem;color:#555}",
        "a{color:#0b5fff}",
    ]

// ── the index page ──────────────────────────────────────────────────────

/// One row: the key (linked), its title, status, completion and updated.
def row_node (r : WebBoardRow) : Html.Node :=
    el "tr" List.empty
        [el "td" [attr "class" "key"] [link (String.concat "/plans/" r.key) r.key],
            el "td" List.empty [txt r.title],
            el "td" List.empty [txt r.status],
            el "td" List.empty [txt r.completion],
            el "td" List.empty [txt r.updated]]

#[partial]
def rows_nodes_go (rows : List WebBoardRow) (acc : List Html.Node) : List Html.Node :=
    match rows {
        List.empty => List.reverse acc,
        List.cons r rest => rows_nodes_go rest (List.cons (row_node r) acc),
    }

def rows_nodes (rows : List WebBoardRow) : List Html.Node :=
    rows_nodes_go rows List.empty

def table_node (rows : List WebBoardRow) : Html.Node :=
    let head : Html.Node :=
        el "thead" List.empty
            [el "tr" List.empty
                [text_el "th" "plan", text_el "th" "title", text_el "th" "status",
                    text_el "th" "%", text_el "th" "updated"]] in
    el "table" List.empty [head, el "tbody" List.empty (rows_nodes rows)]

/// The board: every plan in the repo, or the empty-repo sentence.
///
/// `repo` is the resolved root so the page can say WHICH repo it is showing --
/// a bare list with no path is the kind of page that makes someone wonder
/// whether they are looking at the right checkout.
pub def index_page (repo : String) (rows : List WebBoardRow) : String :=
    // The row list is read twice (its length, then the table). A BARE ALIAS
    // carries both reads (`view-migration-state.md` rule 3), so no `Shared`
    // handle and no `Copy Html.Node` is involved.
    let rs := rows in
    let n : I64 := List.length rs in
    let count : String := String.concat (I64.to_string n) " plans" in
    let subtitle : Html.Node :=
        el "p" [attr "class" "meta"] [txt (String.concat repo (String.concat " -- " count))] in
    let content : List Html.Node :=
        if I64.beq n 0
        then [text_el "p" "No plans in this repo yet."]
        else [table_node rs] in
    document "weaver plans" (List.append [text_el "h1" "Plans", subtitle] content)

// ── one plan ────────────────────────────────────────────────────────────

def meta_line (status : String) (completion : String) (updated : String) : Html.Node :=
    let line : String :=
        String.concat status (String.concat " · " (String.concat completion (String.concat "% · updated " updated))) in
    el "p" [attr "class" "meta"] [txt line]

/// One plan: its frontmatter as a line, its next action, its body, and its
/// changelog. Every Markdown part goes through `markdown_html`, so the body
/// and the changelog are rendered by the same rules the plan was written in.
pub def plan_page (p : BoardPage) : String :=
    let crumb : Html.Node := el "p" [attr "class" "meta"] [link "/" "← all plans"] in
    let next : List Html.Node :=
        if String.is_empty p.next_action
        then List.empty
        else [el "p" List.empty [el "strong" List.empty [txt "Next: "], txt p.next_action]] in
    let body : List Html.Node := [markdown_html p.parts.body] in
    let log : List Html.Node :=
        if String.is_empty (String.trim p.parts.changelog)
        then List.empty
        else [text_el "h2" "Changelog", markdown_html p.parts.changelog] in
    let head : List Html.Node :=
        [crumb, text_el "h1" p.title, text_el "p" p.key,
            meta_line p.status p.completion p.updated] in
    document p.title (List.append (List.append head next) (List.append body log))

// ── the plan's machine-readable form ────────────────────────────────────

/// The index as JSON: `{"repo": ..., "plans": [{key, title, status, ...}]}`.
/// The same `WebBoardRow` the table shows, so a script and a browser agree.
///
/// Every value goes through `Json.to_string (Json.make_str ...)`, NOT
/// `Json.make_str` directly: the latter builds a `Json` VALUE, and
/// `String.concat_list` on it would concatenate an unrelated rendering --
/// every field came out empty before this was noticed by
/// `test_rows_json_carries_the_repo_and_every_field`.
def row_json (r : WebBoardRow) : String :=
    match r {
        { key, title, status, completion, updated, next_action } =>
            String.concat_list ["{\"key\":", json_str key,
                ",\"title\":", json_str title,
                ",\"status\":", json_str status,
                ",\"completion\":", json_str completion,
                ",\"updated\":", json_str updated,
                ",\"next_action\":", json_str next_action, "}"],
    }

/// A `String` as JSON: quoted and escaped, which `Json.make_str` alone is
/// not (it builds the value; the serializer spells it).
def json_str (s : String) : String :=
    Json.to_string (Json.make_str s)

pub def rows_json (repo : String) (rows : List WebBoardRow) : String :=
    String.concat_list ["{\"repo\":", json_str repo,
        ",\"plans\":[", List.intercalate "," (List.map row_json rows), "]}"]

// ── failures ────────────────────────────────────────────────────────────

/// The 404 page: one sentence and a link back, so a mistyped key is not a
/// dead end.
pub def not_found_page (what : String) : String :=
    document "not found"
        [text_el "h1" "Not found",
            el "p" List.empty [txt what],
            el "p" [attr "class" "meta"] [link "/" "← all plans"]]
