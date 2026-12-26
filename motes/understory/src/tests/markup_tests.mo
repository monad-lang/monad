// `Markup.parse` tests: HTML source to the engine's arena document.
//
// The property this file pins is the SHAPE of the conversion, not the HTML grammar (that is
// `motes/xml_html`'s `html_parse_tests.mo`). Four things can go wrong in a tree-to-arena
// conversion and each gets its own family here:
//
//   * NUMBERING -- depth-first pre-order, parent before child, so an index walk sees a parent
//     before its children (S4.3's "one array, index walks").
//   * PARENT LINKS -- every element and text run names its real parent, `none` only at the top.
//   * ROOTS -- the top-level nodes of the fragment, in source order, with no synthetic wrapper.
//   * DROPS -- the constructs the arena does not carry (comments, doctypes, script bodies) leave
//     the numbering and the roots untouched.
use std::list {}
use understory::types {Document, Node, NodeKey}
use understory::markup {Markup.parse, Markup.ParseError}

// ─── Helpers ───

/// The parsed document for `source`, or an empty one when it did not parse.
///
/// A test that expects a parse to SUCCEED and gets a `Document.empty` fails on its own assertion,
/// which is a clearer failure than an `Option` unwrap in every test.
def doc_of (source : String) : Document :=
    match Markup.parse source 0i64 {
        Result.err _ => Document.empty,
        Result.ok d => d
    }

/// Whether `source` parses at all.
def parses (source : String) : Bool :=
    match Markup.parse source 0i64 {
        Result.err _ => false,
        Result.ok _ => true
    }

/// How many arena slots `source` converts to.
def node_count (source : String) : I64 :=
    List.length (Document.nodes (doc_of source))

/// How many roots `source` converts to.
def root_count (source : String) : I64 :=
    List.length (Document.roots (doc_of source))

/// The slot at `index`, or a detached root when out of range.
///
/// `Document.index_of` answers "is this key in this document" and the index IS the slot, so a
/// direct list walk is simpler than a second lookup: `Document.nodes` is the arena, in key order.
def slot_at (source : String) (index : I64) : Node :=
    match Document.index_of (doc_of source) (NodeKey.of 0i64 index) {
        Option.none => Node.node_is_root List.empty,
        Option.some _ => nth_node (Document.nodes (doc_of source)) index
    }

/// The `index`-th node of `nodes`, or a detached root past the end.
#[terminating]
def nth_node (nodes : List Node) (index : I64) : Node :=
    if I64.lt index 0i64
    then Node.node_is_root List.empty
    else
        match nodes {
            List.empty => Node.node_is_root List.empty,
            List.cons head rest => if I64.beq index 0i64 then head else nth_node rest (I64.sub index 1i64),
        }

/// The tag of the element at `index`, or "" for a text run.
def tag_at (source : String) (index : I64) : String :=
    match slot_at source index {
        Node.node_is_element { tag, .. } => tag,
        Node.node_is_text { .. } => "",
        Node.node_is_root { .. } => ""
    }

/// The text of the text run at `index`, or "" for an element.
def text_at (source : String) (index : I64) : String :=
    match slot_at source index {
        Node.node_is_element { .. } => "",
        Node.node_is_text text _ => text,
        Node.node_is_root { .. } => ""
    }

/// The parent index at `index`, or -1 when it has no parent.
def parent_at (source : String) (index : I64) : I64 :=
    match Node.parent_of (slot_at source index) {
        Option.none => I64.neg 1i64,
        Option.some k => NodeKey.index k
    }

/// The child indices of the element at `index`.
def children_at (source : String) (index : I64) : List NodeKey :=
    match slot_at source index {
        Node.node_is_element { children, .. } => children,
        Node.node_is_text { .. } => List.empty,
        Node.node_is_root { .. } => List.empty
    }

/// The root indices, in source order.
def root_indices (source : String) : List NodeKey := Document.roots (doc_of source)

// ─── Numbering: depth-first pre-order ───

#[test]
def test_single_element_is_one_slot : Bool :=
    I64.beq (node_count "<div></div>") 1i64

#[test]
def test_element_with_text_is_two_slots : Bool :=
    I64.beq (node_count "<div>hi</div>") 2i64

#[test]
def test_parent_is_numbered_before_its_child : Bool :=
    Bool.and
        (String.beq (tag_at "<div>hi</div>" 0i64) "div")
        (String.beq (text_at "<div>hi</div>" 1i64) "hi")

#[test]
def test_nested_elements_are_depth_first : Bool :=
    // <a><b>x</b></a>  ->  a=0, b=1, text=2
    Bool.and
        (String.beq (tag_at "<a><b>x</b></a>" 1i64) "b")
        (String.beq (text_at "<a><b>x</b></a>" 2i64) "x")

#[test]
def test_siblings_are_numbered_in_source_order : Bool :=
    // <a>1</a><b>2</b>  ->  a=0, "1"=1, b=2, "2"=3
    Bool.and
        (String.beq (text_at "<a>1</a><b>2</b>" 1i64) "1")
        (Bool.and
            (String.beq (tag_at "<a>1</a><b>2</b>" 2i64) "b")
            (String.beq (text_at "<a>1</a><b>2</b>" 3i64) "2"))

#[test]
def test_a_sibling_subtree_does_not_interleave : Bool :=
    // <a><b>x</b></a><c>y</c>  ->  a=0 b=1 x=2 c=3 y=4
    Bool.and
        (String.beq (tag_at "<a><b>x</b></a><c>y</c>" 3i64) "c")
        (String.beq (text_at "<a><b>x</b></a><c>y</c>" 4i64) "y")

// ─── Parent links ───

#[test]
def test_root_has_no_parent : Bool :=
    I64.beq (parent_at "<div>x</div>" 0i64) (I64.neg 1i64)

#[test]
def test_child_parent_is_the_element : Bool :=
    // <div>x</div>  ->  x's parent is 0
    I64.beq (parent_at "<div>x</div>" 1i64) 0i64

#[test]
def test_grandchild_parent_is_the_middle_element : Bool :=
    // <a><b>x</b></a>  ->  x's parent is b, which is index 1
    I64.beq (parent_at "<a><b>x</b></a>" 2i64) 1i64

#[test]
def test_a_text_run_and_an_element_can_share_a_parent : Bool :=
    // <a>1<b>2</b></a>  ->  a=0, "1"=1, b=2, "2"=3. The text run "1" is a's child, and "2" is
    // b's.
    Bool.and
        (I64.beq (parent_at "<a>1<b>2</b></a>" 1i64) 0i64)
        (I64.beq (parent_at "<a>1<b>2</b></a>" 3i64) 2i64)

#[test]
def test_every_nested_parent_index_is_lower : Bool :=
    // The pre-order property, stated directly: a parent is always numbered before its child.
    I64.beq
        (parent_at "<a><b><c>x</c></b></a>" 3i64)
        2i64

// ─── Children ───

#[test]
def test_children_are_listed_on_the_parent : Bool :=
    List.length (children_at "<div><a></a><b></b></div>" 0i64) == 2i64

#[test]
def test_child_keys_are_in_source_order : Bool :=
    match children_at "<div><a></a><b></b></div>" 0i64 {
        List.empty => false,
        List.cons first rest =>
            Bool.and
                (I64.beq first.index 1i64)
                (match rest {
                    List.empty => false,
                    List.cons second _ => I64.beq second.index 2i64
                })
    }

#[test]
def test_empty_element_has_no_children : Bool :=
    List.length (children_at "<div></div>" 0i64) == 0i64

// ─── Roots ───

#[test]
def test_one_root_for_one_element : Bool :=
    I64.beq (root_count "<div>x</div>") 1i64

#[test]
def test_two_roots_for_two_top_level_elements : Bool :=
    I64.beq (root_count "<h1>a</h1><p>b</p>") 2i64

#[test]
def test_no_synthetic_wrapper : Bool :=
    // The first slot is the `h1` itself, not a container the source never had.
    String.beq (tag_at "<h1>a</h1><p>b</p>" 0i64) "h1"

#[test]
def test_root_indices_are_in_source_order : Bool :=
    match root_indices "<a></a><b></b>" {
        List.empty => false,
        List.cons first rest =>
            Bool.and
                (I64.beq first.index 0i64)
                (match rest {
                    List.empty => false,
                    List.cons second _ => I64.beq second.index 1i64
                })
    }

#[test]
def test_empty_document_has_no_nodes : Bool :=
    I64.beq (node_count "") 0i64

#[test]
def test_text_only_document_is_one_root : Bool :=
    Bool.and
        (I64.beq (root_count "hello") 1i64)
        (String.beq (text_at "hello" 0i64) "hello")

#[test]
def test_whitespace_between_roots_is_dropped : Bool :=
    // REVERSED 2026-12-26 (A2). This used to assert three roots, on the reasoning that HTML
    // preserves the space in `<a></a> <b></b>`. It does not: whitespace COLLAPSES, and a
    // whitespace-only run at the root is not drawn. Keeping it as a node cost every real page a
    // blank line per inter-element run, because layout charges each text run a full line.
    //
    // The space is still in the SOURCE and still round-trips through `Html.to_string`; what
    // changed is that the arena does not carry it.
    I64.beq (root_count "<a></a> <b></b>") 2i64

#[test]
def test_whitespace_inside_an_element_leaves_one_child : Bool :=
    // The shape every pretty-printed document has, and the one the bug was about: `div`, `p`
    // and the text `a` are three nodes, and the two whitespace runs between them are not.
    I64.beq (node_count "<div>\n  <p>a</p>\n</div>") 3i64

#[test]
def test_pre_preserves_its_whitespace : Bool :=
    // `pre` is HTML's whitespace-preserving element, so the same run IS a node inside one.
    I64.beq (node_count "<pre>  </pre>") 2i64

#[test]
def test_a_blank_run_with_interior_text_is_kept : Bool :=
    // Collapsing is about a run that is ENTIRELY whitespace. A run with any non-whitespace byte
    // survives, spaces and all: how much width those spaces take is the measurer's question, not
    // the tree's.
    I64.beq (node_count "<div>  a  </div>") 2i64

// ─── Attributes ───

#[test]
def test_attribute_value_is_some : Bool :=
    match slot_at "<a href=\"/x\">t</a>" 0i64 {
        Node.node_is_element { attrs, .. } =>
            match attrs {
                List.empty => false,
                List.cons a _ => a.value == Option.some "/x"
            },
        Node.node_is_text { .. } => false,
        Node.node_is_root { .. } => false
    }

#[test]
def test_boolean_attribute_value_is_none : Bool :=
    match slot_at "<input disabled>" 0i64 {
        Node.node_is_element { attrs, .. } =>
            match attrs {
                List.empty => false,
                List.cons a _ => a.value == Option.none
            },
        Node.node_is_text { .. } => false,
        Node.node_is_root { .. } => false
    }

#[test]
def test_void_element_is_a_childless_element : Bool :=
    Bool.and
        (String.beq (tag_at "<img src=\"x\">" 0i64) "img")
        (List.length (children_at "<img src=\"x\">" 0i64) == 0i64)

// ─── Drops ───

#[test]
def test_comment_leaves_no_slot : Bool :=
    I64.beq (node_count "<div><!-- c --></div>") 1i64

#[test]
def test_comment_between_roots_leaves_no_slot : Bool :=
    I64.beq (node_count "<a></a><!-- c --><b></b>") 2i64

#[test]
def test_doctype_leaves_no_slot : Bool :=
    I64.beq (node_count "<!DOCTYPE html><html><body>x</body></html>") 3i64

#[test]
def test_script_body_is_dropped_but_the_element_stays : Bool :=
    I64.beq (node_count "<script>var x = 1;</script>") 1i64

#[test]
def test_script_element_keeps_its_tag : Bool :=
    String.beq (tag_at "<script>var x = 1;</script>" 0i64) "script"

#[test]
def test_script_element_keeps_its_attributes : Bool :=
    match slot_at "<script src=\"/a.js\"></script>" 0i64 {
        Node.node_is_element { attrs, .. } => List.length attrs == 1i64,
        Node.node_is_text { .. } => false,
        Node.node_is_root { .. } => false
    }

// ─── Tag names ───

#[test]
def test_tag_names_are_lowercase : Bool :=
    String.beq (tag_at "<DIV>x</DIV>" 0i64) "div"

// ─── Failures ───

#[test]
def test_refuses_unclosed_element : Bool :=
    Bool.not (parses "<div>x")

#[test]
def test_refuses_a_stray_close_tag : Bool :=
    Bool.not (parses "</div>")

#[test]
def test_refuses_numeric_reference : Bool :=
    Bool.not (parses "&#38;")

#[test]
def test_error_carries_a_position : Bool :=
    match Markup.parse "</div>" 0i64 {
        Result.err e => String.beq (Markup.ParseError.position e "</div>") "1:1",
        Result.ok _ => false
    }

#[test]
def test_error_render_names_the_message : Bool :=
    match Markup.parse "</div>" 0i64 {
        Result.err e =>
            String.beq (Markup.ParseError.render e "</div>")
                "1:1: close tag with no open element",
        Result.ok _ => false
    }

#[test]
def test_error_unsupported_is_distinguished : Bool :=
    match Markup.parse "&#38;" 0i64 {
        Result.err e => Markup.ParseError.is_unsupported e,
        Result.ok _ => false
    }

#[test]
def test_error_offset_is_a_byte_offset : Bool :=
    match Markup.parse "<div>x</span>" 0i64 {
        Result.err e => I64.beq (Markup.ParseError.offset e) 6i64,
        Result.ok _ => false
    }

// ─── Generation ───

#[test]
def test_generation_is_carried_through : Bool :=
    match Markup.parse "<div>x</div>" 7i64 {
        Result.err _ => false,
        Result.ok d => I64.beq (Document.generation d) 7i64
    }

#[test]
def test_a_realistic_page_converts : Bool :=
    let page : String :=
        "<!DOCTYPE html><html><head><title>T</title></head><body><h1>Hi</h1><p>a</p><p>b</p></body></html>" in
    // html, head, title, "T", body, h1, "Hi", p, "a", p, "b"  ->  11 slots
    Bool.and
        (I64.beq (node_count page) 11i64)
        (Bool.and
            (String.beq (tag_at page 0i64) "html")
            (I64.beq (root_count page) 1i64))
