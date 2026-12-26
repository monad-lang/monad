/// The real parse stage: HTML source to the engine's arena document.
///
/// `plans/products/understory-architecture.md` S8 M1. The HTML grammar itself is not here -- it is
/// `motes/xml_html`'s `Html.parse`, which produces the shared `Html.Node` tree. This module is the
/// CONVERSION: a tree in, a `Document` out, which is the seam the architecture asks for ("`parse` is
/// the only stage that knows what the source format is; the engine never sees HTML").
///
/// ## Arena numbering is depth-first, parents before children
///
/// A `NodeKey` is `{ arena, index }` where the index is a slot in one flat list, so the conversion
/// has to choose an order. Depth-first pre-order is the choice, and it is not cosmetic: the layout
/// and paint stages walk a `StyledTree` built from this document by ARRAY INDEX (S4.3's "one array,
/// index walks"), so a document whose children are numbered after their parent makes that walk a
/// single forward pass. Any other order would be correct and slower.
///
/// Every parent link is REAL -- the key of the enclosing element, or `none` at the top level --
/// because `script.mo`'s mutation primitives (`Document.push_child`, `Document.remove_at`) resolve
/// parents by walking these links, and a placeholder would make them wrong rather than absent.
///
/// ## What is not in the arena, and why
///
///   * `node_void` -- a childless element, converted to `Node.node_is_element tag attrs [] parent`.
///     HTML's void elements are an authoring convenience; there is nothing to represent.
///   * `node_comment` -- a comment is not rendered and not styleable. Dropping it is the engine's
///     documented behaviour rather than an oversight: a document walk that had to skip
///     `node_comment` at every step would pay for a node it can never draw.
///   * `node_doctype` -- likewise, and the engine's `Node` has no constructor for it.
///   * `node_raw_text` -- a `script`/`style` BODY. The engine does not execute scripts or apply
///     document-level CSS (`Stylesheet` values are passed separately, S6), so the body is dead
///     weight; the ELEMENT still becomes a node, so a `style` element keeps its place in the tree
///     and could be read by a later stage.
///   * `node_raw_html` -- a literal from a serializer (`markdown` emits these). It is markup the
///     document did not parse, so converting it would mean re-entering the parser; the node is
///     skipped and the skip is recorded here rather than silently invented.
///
/// `node_fragment` is NOT dropped: it is a transparent container, so its children are spliced into
/// the parent's child list (that is what makes `Html.parse`'s result convert).
///
/// ## Failures
///
/// The conversion itself cannot fail -- every `Html.Node` maps to a node or to nothing. So
/// `Markup.parse`'s only error is `Html.parse`'s, and `Markup.ParseError` is that type under this
/// module's name. Naming it here keeps `stage.mo` from depending on the HTML mote's module path,
/// which is the same reason `stage.mo` names `Document` and not `Html.Node`.
use std::list {}
use understory::types {
    Attr, Document, Node, NodeKey,
}
use xml_html::html {
    Html.Attr, Html.Node, Html.ParseError,
}
use xml_html::html::parse {Html.parse}

/// Why a source document could not be parsed: the HTML parser's error, under this stage's name.
pub struct Markup.ParseError {
    inner : Html.ParseError
}

pub instance Copy Markup.ParseError {
    def copy (e : Markup.ParseError) : Pair Markup.ParseError Markup.ParseError := Pair.pair e e
}

/// The underlying HTML error, so a caller can render it against the source it holds.
pub def Markup.ParseError.inner (e : Markup.ParseError) : Html.ParseError :=
    match e {
        { inner } => inner
    }

/// The error's byte offset.
///
/// Each accessor below matches the HTML error's two constructors HERE rather than calling
/// `Html.ParseError.offset`: a dotted def name used as a CALLEE emits an invalid LLVM symbol
/// (`call i64 @Html.ParseError.offset`), which is the understory plan's S9 gap 16. Two arms per
/// accessor is the price of a call that compiles.
pub def Markup.ParseError.offset (e : Markup.ParseError) : I64 :=
    match e {
        { inner } => html_error_offset inner
    }

/// The message, with no position.
pub def Markup.ParseError.message (e : Markup.ParseError) : String :=
    match e {
        { inner } => html_error_message inner
    }

/// Whether the source was valid HTML this parser declines to implement, as opposed to text that is
/// not HTML. A caller that wants to fall back on the former and refuse loudly on the latter has
/// exactly this predicate.
pub def Markup.ParseError.is_unsupported (e : Markup.ParseError) : Bool :=
    match e {
        { inner } => html_error_unsupported inner
    }

/// The `line:col` of the error in `source`, both 1-based.
pub def Markup.ParseError.position (e : Markup.ParseError) (source : String) : String :=
    match e {
        { inner } => html_error_position inner source
    }

/// `line:col: message`.
pub def Markup.ParseError.render (e : Markup.ParseError) (source : String) : String :=
    match e {
        { inner } => html_error_render inner source
    }

def html_error_offset (e : Html.ParseError) : I64 :=
    match e {
        Html.ParseError.err_syntax _ at => at,
        Html.ParseError.err_unsupported _ at => at
    }

def html_error_message (e : Html.ParseError) : String :=
    match e {
        Html.ParseError.err_syntax message _ => message,
        Html.ParseError.err_unsupported message _ => message
    }

def html_error_unsupported (e : Html.ParseError) : Bool :=
    match e {
        Html.ParseError.err_syntax _ _ => Bool.false,
        Html.ParseError.err_unsupported _ _ => Bool.true
    }

/// `line:col` of `at` in `source`, both 1-based.
///
/// Walks the prefix once and drops the front rather than indexing it: a compiled `String.get s i`
/// for `i != 0` costs a `strlen` (`init/src/string.mo:57`), so an indexed scan is quadratic.
def html_error_position (e : Html.ParseError) (source : String) : String :=
    let at : I64 := html_error_offset e in
    let width : I64 := String.length source in
    let capped : I64 := if I64.lt width at then width else at in
    let prefix : String := String.slice source 0i64 capped in
    let line : I64 := I64.add (count_newlines prefix) 1i64 in
    let col : I64 := I64.add (I64.sub capped (last_line_start prefix)) 1i64 in
    String.concat_list [I64.to_string line, ":", I64.to_string col]

/// `line:col: message`.
def html_error_render (e : Html.ParseError) (source : String) : String :=
    let at : String := html_error_position e source in
    let message : String := html_error_message e in
    String.concat_list [at, ": ", message]

/// How many newlines `s` holds.
#[terminating]
def count_newlines (s : String) : I64 :=
    if String.is_empty s then 0i64
    else
        match String.get s 0i64 {
            Option.none => 0i64,
            Option.some here =>
                if U8.beq here 10u8
                then I64.add (count_newlines (String.drop 1i64 s)) 1i64
                else count_newlines (String.drop 1i64 s),
        }

/// The byte offset where the LAST line of `s` starts: 0 when there is no newline.
#[terminating]
def last_line_start (s : String) : I64 := last_line_start_go s 0i64 0i64

#[terminating]
def last_line_start_go (s : String) (i : I64) (last : I64) : I64 :=
    if String.is_empty s then last
    else
        match String.get s 0i64 {
            Option.none => last,
            Option.some here =>
                if U8.beq here 10u8
                then last_line_start_go (String.drop 1i64 s) (I64.add i 1i64) (I64.add i 1i64)
                else last_line_start_go (String.drop 1i64 s) (I64.add i 1i64) last,
        }
// ═══ The conversion ═══
//
// The walk is written so that every affine value is named ONCE per path. That is why the parent
// link travels as a `Link` (an `I64` slot index, `-1` for "no parent") rather than as an
// `Option NodeKey`: an `Option` is affine, and a function that both builds a node with its parent
// and recurses under it would use it twice. `Link` is `Copy`, so a link can be spent on the node AND
// on the recursion -- which is exactly the two uses a tree walk needs.

/// A parent link while the arena is being built: the slot index, or `-1` for a root.
///
/// `Copy` because a tree walk spends its parent link twice by construction (once on the node it is
/// creating, once on the children it descends into). `-1` rather than an `Option` because
/// `Option NodeKey` is affine, and threading one through both uses is the affine error
/// `convert_element` used to report.
pub struct Link {
    at : I64,
    /// The parent element's tag, lowercased, or `""` for the root.
    ///
    /// Carried because whether an all-whitespace text node is PRESERVED depends on it:
    /// `pre`/`textarea` keep their whitespace, every other element collapses it away
    /// (`preserves_whitespace`). Reading the tag back out of the arena would mean a `List.get`
    /// per text node over a list that is still being built, so it travels with the link.
    tag : String
}

pub instance Copy Link {
    def copy (l : Link) : Pair Link Link := Pair.pair l l
}

/// The root link: no parent, and no parent tag.
pub def Link.root : Link := { at := I64.neg 1i64, tag := "" }

/// A link to slot `index`, whose element's tag is `tag`.
pub def Link.of (index : I64) (tag : String) : Link := { at := index, tag := tag }

/// The link under `key`, whose element is `tag`.
pub def Link.under (key : NodeKey) (tag : String) : Link := { at := key.index, tag := tag }

/// `l` as the node field wants it.
pub def Link.parent (l : Link) : Option NodeKey :=
    if I64.lt l.at 0i64 then Option.none else Option.some (NodeKey.of 0i64 l.at)

/// The accumulator while the tree is walked.
///
/// `pending` is the arena being built, newest first -- a reversed list, so appending is `List.cons`
/// and the whole conversion is linear in the node count. It is reversed once at the end.
///
/// `next` is the index the next node will take. It is carried rather than recomputed as
/// `List.length pending` because the walk needs a node's OWN key before its children's, and because
/// a `List.length` per node would make the conversion quadratic.
///
/// An element's child list is only known after its children are numbered, so the slot is written
/// twice: once empty (to reserve its index, which is what makes the numbering pre-order) and once
/// finished by `Build.replace`.
pub struct Build {
    pending : List Node,
    next : I64
}

pub instance Copy Build {
    def copy (b : Build) : Pair Build Build := Pair.pair b b
}

/// An empty build.
pub def Build.empty : Build := { pending := List.empty, next := 0i64 }

/// The converted arena, in depth-first order.
pub def Build.nodes (b : Build) : List Node := List.reverse b.pending

/// The key the next appended node will receive.
pub def Build.next_key (b : Build) : NodeKey := NodeKey.of 0i64 b.next

/// How many slots have been reserved so far: the next free index.
pub def Build.count (b : Build) : I64 := b.next

/// Append one node and advance the counter.
pub def Build.push (b : Build) (n : Node) : Build :=
    { pending := List.cons n b.pending, next := I64.add b.next 1i64 }

/// Rewrite the node at `index`, counting from the FIRST slot (0-based, matching `NodeKey.index`).
///
/// `pending` is newest-first, so index `i` sits `count - 1 - i` from the front. Used once per
/// element, to fill in the child list that was unknown when the slot was reserved.
pub def Build.replace (b : Build) (index : I64) (n : Node) : Build :=
    let at : I64 := I64.sub (I64.sub b.next 1i64) index in
    let rows : List Node := replace_at b.pending at n in
    let after : Build := { pending := rows, next := b.next } in after

/// `list` with its element at `at` (0-based from the front) replaced by `n`. Out of range answers
/// `list` unchanged, which cannot happen for a caller that reserved the index.
#[terminating]
def replace_at (list : List Node) (at : I64) (n : Node) : List Node :=
    if I64.lt at 0i64
    then list
    else
        match list {
            List.empty => List.empty,
            List.cons head rest =>
                if I64.beq at 0i64
                then List.cons n rest
                else List.cons head (replace_at rest (I64.sub at 1i64) n),
        }

/// Parse `source` as HTML and convert it to an engine document.
///
/// The document's roots are the keys of the top-level nodes: every element and text run directly in
/// the parsed fragment, in source order. That is what makes `<h1>t</h1><p>b</p>` two roots rather
/// than a synthetic wrapper the source never had.
///
/// `generation` is passed through (S8's incremental cache compares it); a caller parsing a fresh
/// document passes `0i64`, and a re-parse of the same document passes the next number.
pub def Markup.parse (source : String) (generation : I64)
    : Result Markup.ParseError Document :=
    match Html.parse source {
        Result.err inner =>
            let wrapped : Markup.ParseError := { inner := inner } in
            Result.err wrapped,
        Result.ok tree => convert_root tree generation,
    }

/// Convert a parsed fragment into a document.
///
/// A `node_fragment` at the top is SPLICED (it is the container `Html.parse` returns); any other
/// root is a single entry. `convert_one` decides which, so this only has to hand it the tree and
/// keep the keys in the order `convert_children` produced -- which is already source order.
def convert_root (tree : Html.Node) (generation : I64) : Result Markup.ParseError Document :=
    match convert_one tree Link.root Build.empty {
        Option.none =>
            // Nothing convertible at the top (an empty fragment, or only a comment).
            Result.ok (Document.of_roots List.empty List.empty generation),
        Option.some step =>
            match step {
                Pair.pair roots built =>
                    Result.ok (Document.of_roots (Build.nodes built) roots generation),
            },
    }

/// Convert the children of `n` under `link`, answering the child keys (reversed) and the grown
/// build -- or `none` when `n` contributes no node at all.
///
/// A `node_fragment` is TRANSPARENT: it has no slot of its own, so its children are converted in its
/// place. Every other construct is a single entry, and the constructs the arena does not carry
/// (comments, doctypes, serializer literals) answer `none` -- which is why this returns an `Option`
/// rather than an empty list: "this contributed no node" and "this contributed no children" are
/// different answers, and the caller of a TOP-level conversion needs the first.
def convert_one (n : Html.Node) (link : Link) (built : Build)
    : Option (Pair (List NodeKey) Build) :=
    match n {
        Html.Node.node_element tag attrs kids => convert_element tag attrs kids link built,
        Html.Node.node_void tag attrs => convert_void tag attrs link built,
        Html.Node.node_text content =>
            convert_text content link built,
        // A `script`/`style` body: the ELEMENT is kept, its content is not (module note).
        Html.Node.node_raw_text tag attrs _body => convert_void tag attrs link built,
        // A nested fragment is spliced in place: same parent, no slot of its own.
        Html.Node.node_fragment kids => convert_children kids link built,
        // Comments, doctypes and serializer literals: not in the arena (module note).
        Html.Node.node_comment _ => Option.none,
        Html.Node.node_doctype _ => Option.none,
        Html.Node.node_raw_html _ => Option.none,
    }

/// A text node, converted -- or dropped when it is pure inter-element whitespace.
///
/// ## Why an all-whitespace text node is not a node
///
/// HTML's own rule is that whitespace COLLAPSES: `<div>\n  <p>a</p>\n</div>` has no visible
/// whitespace between the div's edges and the paragraph. A pretty-printed document is full of
/// such runs, and giving each one an arena slot is not merely wasteful -- layout charges every
/// text run a full line (`layout.mo`'s `box_height_of`), so a real page acquired a blank line
/// between every pair of block siblings.
///
/// The collapse happens HERE, at the conversion, rather than in layout, for one reason: a text
/// node that survives to the arena is a node some later stage must reason about, and "whitespace
/// that is not drawn" has no business being one. What this does NOT do is collapse INTERIOR runs
/// (`a   b` keeps its three spaces); that is a measurement concern and belongs with the
/// measurer, not with the tree.
///
/// `pre` and `textarea` PRESERVE their whitespace, so a whitespace-only run inside one is a real
/// node and is kept (`preserves_whitespace`). v1 has no `white-space` property, so the parent's
/// TAG is the whole of the rule -- which is why `Link` carries it.
///
/// A whitespace-only run at the ROOT is kept: it has no parent tag to consult, and dropping a
/// top-level run would change `root_count` for a document that is nothing but spaces.
def convert_text (content : String) (link : Link) (built : Build)
    : Option (Pair (List NodeKey) Build) :=
    if Bool.and (is_blank content) (Bool.not (preserves_whitespace link.tag))
    then Option.none
    else convert_leaf (Node.node_is_text content (Link.parent link)) built

/// Whether `s` is empty or entirely HTML whitespace (space, tab, LF, CR).
///
/// HTML's four whitespace bytes and no others: a form feed or a vertical tab is not one, and
/// treating it as one would silently drop a character the author wrote.
#[partial]
def is_blank (s : String) : Bool :=
    is_blank_at s 0i64

#[partial]
def is_blank_at (s : String) (i : I64) : Bool :=
    match String.get s i {
        Option.none => Bool.true,
        Option.some b =>
            if is_html_space b then is_blank_at s (I64.add i 1i64) else Bool.false,
    }

/// One HTML whitespace byte.
def is_html_space (b : U8) : Bool :=
    Bool.or (U8.beq b 32u8) (Bool.or (U8.beq b 9u8) (Bool.or (U8.beq b 10u8) (U8.beq b 13u8)))

/// Whether an element with this tag keeps its whitespace.
///
/// `pre` and `textarea` are HTML's two whitespace-preserving elements. `script` and `style` are
/// not here because their BODIES never become text nodes at all (`node_raw_text`).
def preserves_whitespace (tag : String) : Bool :=
    Bool.or (String.beq tag "pre") (String.beq tag "textarea")

/// A childless element (a void element, or a raw-text element whose body is dropped).
def convert_void (tag : String) (attrs : List Html.Attr) (link : Link) (built : Build)
    : Option (Pair (List NodeKey) Build) :=
    let slot : Node := Node.node_is_element tag (convert_attrs attrs) List.empty (Link.parent link) in
    convert_leaf slot built

/// A node with no children: reserve one slot, whose key is `built`'s next index.
def convert_leaf (n : Node) (built : Build) : Option (Pair (List NodeKey) Build) :=
    let key : NodeKey := Build.next_key built in
    let keys : List NodeKey := List.cons key List.empty in
    Option.some (Pair.pair keys (Build.push built n))

/// An element: reserve its slot, convert its children under it, then write the child list back.
///
/// The slot is written twice because its child list is not known until its children are numbered,
/// and the two writes are two different `Node` values. To keep every affine binding single-use,
/// the FIRST write is a bare placeholder (no attributes, no children) whose only job is to reserve
/// the index -- which is what makes the numbering pre-order -- and the SECOND write, in
/// `convert_element_finish`, supplies both. `own` (the converted attributes) and `attrs` (the HTML
/// ones) are therefore each named exactly once.
def convert_element (tag : String) (attrs : List Html.Attr) (kids : List Html.Node)
    (link : Link) (built : Build) : Option (Pair (List NodeKey) Build) :=
    let key : NodeKey := Build.next_key built in
    let own : List Attr := convert_attrs attrs in
    let reserved : Node := Node.node_is_element tag List.empty List.empty (Link.parent link) in
    let keys : List NodeKey := List.cons key List.empty in
    let grown : Build := Build.push built reserved in
    match convert_children kids (Link.under key tag) grown {
        Option.none =>
            // Unreachable: `convert_children` answers `some` for any list of children. Kept total
            // anyway, and it degrades to "the element with no children" rather than losing a slot.
            Option.some (Pair.pair keys grown),
        Option.some inner =>
            match inner {
                Pair.pair child_keys after =>
                    Option.some (Pair.pair keys
                        (convert_element_finish tag own child_keys key link after)),
            },
    }

/// The real write of an element slot: attributes and children together, over the placeholder that
/// `convert_element` reserved. `own` is the already-converted attribute list, spent here and
/// nowhere else.
def convert_element_finish (tag : String) (own : List Attr) (child_keys : List NodeKey)
    (key : NodeKey) (link : Link) (after : Build) : Build :=
    let finished : Node := Node.node_is_element tag own child_keys (Link.parent link) in
    Build.replace after key.index finished

/// Convert a list of sibling trees under `link`, answering the child keys (reversed) and the grown
/// build.
///
/// Self-tail-recursive over the siblings: each step converts ONE subtree and continues with the
/// rest, so a document of ten thousand siblings is a loop, while the nesting inside
/// `convert_element` is the real recursion (bounded at parse time by `Html.parse`'s depth limit).
#[terminating]
def convert_children (kids : List Html.Node) (link : Link) (built : Build)
    : Option (Pair (List NodeKey) Build) :=
    match kids {
        List.empty => Option.some (Pair.pair List.empty built),
        List.cons child rest => convert_step child rest link built,
    }

/// One sibling, then the rest.
///
/// A sibling the arena drops (a comment) contributes no key and no slot, and the rest continue in
/// the SAME build -- which is why the `none` arm does not have to thread a "nothing happened" build.
#[terminating]
def convert_step (child : Html.Node) (rest : List Html.Node) (link : Link) (built : Build)
    : Option (Pair (List NodeKey) Build) :=
    match convert_one child link built {
        Option.none => convert_children rest link built,
        Option.some step =>
            match step {
                Pair.pair keys after =>
                    match convert_children rest link after {
                        Option.none => Option.none,
                        Option.some tail =>
                            match tail {
                                Pair.pair more final =>
                                    Option.some (Pair.pair (append_keys keys more) final),
                            },
                    },
            },
    }

/// `first` then `second`, preserving order.
#[terminating]
def append_keys (first : List NodeKey) (second : List NodeKey) : List NodeKey :=
    match first {
        List.empty => second,
        List.cons head rest => List.cons head (append_keys rest second),
    }

/// An HTML attribute list as the arena's: a `String` value becomes `some`, a boolean attribute
/// `none`.
///
/// That distinction is the reason `Attr.value` is an `Option`: `disabled` and `disabled=""` are
/// different documents, and the CSS matcher sees the difference (`[disabled]` matches both,
/// `[disabled=""]` only the second).
#[terminating]
def convert_attrs (attrs : List Html.Attr) : List Attr :=
    List.reverse (convert_attrs_go attrs List.empty)

#[terminating]
def convert_attrs_go (attrs : List Html.Attr) (acc : List Attr) : List Attr :=
    match attrs {
        List.empty => acc,
        List.cons a rest => convert_attrs_go rest (List.cons (convert_attr a) acc),
    }

/// One attribute.
def convert_attr (a : Html.Attr) : Attr :=
    match a {
        Html.Attr.attr name value => Attr.of_value name (Option.some value),
        Html.Attr.bool_attr name => Attr.of_value name Option.none
    }
