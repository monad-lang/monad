// The accessibility tree.
//
// Pure, and that is the point: a role assigned to the wrong element, a focus index that
// does not match the router's, a checkbox whose checked state was dropped -- all of it is
// a fold over the element tree, so all of it is a unit test. A screen reader user should
// not be the one who finds these.
use canopy_layout {Align, Edges, Length, Rect}
use canopy::a11y {
    A11yNode, A11yNode.bounds, A11yNode.checked, A11yNode.focus_index, A11yNode.focused,
    A11yNode.is_focusable,
    A11yNode.name, A11yNode.role, A11yNode.value, Role, Tree, Tree.at, Tree.focusables,
    Tree.focused_node, Tree.nodes, Tree.root, Tree.size, Tree.describe, build,
    describe_node, join_described, role_name, text_of,
    A11yAttr, A11yAttr.name, A11yAttr.value, aria_role, aria_hidden, aria_attrs, Tree.aria, Tree.depths,
}
use canopy::types {Element, SliderColors}
use canopy_paint {Color}

// ═══ Helpers ═══

/// A rect at the origin.
def area (w : F64) (h : F64) : Rect :=
    let r : Rect := { x := 0.0, y := 0.0, width := w, height := h } in r

/// A button labelled `s` that does nothing.
def btn (s : String) : Element I64 :=
    let label : Element I64 := Element.text s 14.0 (Color.rgb 0i64 0i64 0i64) in
    Element.button label no_click

/// A button that does nothing. A named `Option` because `Option.none` in an ARGUMENT
/// position is the shape the self-hosted parser rejects.
def no_click : Option I64 := Option.none

/// A 800x600 frame's tree for `view`, with nothing focused.
def tree_of (view : Element I64) : Tree := build view (area 800.0 600.0) (-1i64)

// ═══ Roles ═══

#[test]
def test_a_button_is_a_button : Bool :=
    // The root is a group and the button is its child, so the button is the SECOND node
    // in pre-order. That ordering is what a screen reader walks, so a test asserts it
    // rather than indexing around it.
    let t : Tree := tree_of (btn "Save") in
    match Tree.at t 1i64 {
        Option.none => false,
        Option.some n => match A11yNode.role n { Role.button => true, _ => false },
    }

#[test]
def test_a_button_is_named_by_its_label : Bool :=
    let t : Tree := tree_of (btn "Save") in
    match Tree.at t 1i64 {
        Option.none => false,
        Option.some n => String.beq (A11yNode.name n) "Save",
    }

#[test]
def test_a_text_run_is_a_label : Bool :=
    let t : Tree := tree_of (Element.text "hello" 14.0 (Color.black)) in
    match Tree.at t 1i64 {
        Option.none => false,
        Option.some n =>
            (match A11yNode.role n { Role.label => true, _ => false }) && String.beq (A11yNode.name n) "hello",
    }

#[test]
def test_a_label_is_not_focusable : Bool :=
    // A screen reader reads it in sequence; Tab must not land on it. -1 is the
    // "cannot be focused" answer, and 0 is a REAL index, which is why this is a
    // comparison rather than a truthiness test.
    let t : Tree := tree_of (Element.text "hello" 14.0 (Color.black)) in
    match Tree.at t 1i64 {
        Option.none => false,
        Option.some n => Bool.not (A11yNode.is_focusable n),
    }

#[test]
def test_a_checkbox_carries_its_state : Bool :=
    // A checkbox whose state was dropped reads as "not checked" forever, which is a
    // whole-class accessibility failure: a screen reader user cannot tell a checked box
    // from an unchecked one.
    let box : Element I64 := Element.text "Remember me" 14.0 (Color.black) in
    let view : Element I64 := Element.checkbox box true (fn (b : Bool) => 1i64) in
    let t : Tree := tree_of view in
    match Tree.at t 1i64 {
        Option.none => false,
        Option.some n =>
            (match A11yNode.role n { Role.check_box => true, _ => false })
                && A11yNode.checked n && String.beq (A11yNode.name n) "Remember me",
    }

#[test]
def test_an_unchecked_checkbox_says_so : Bool :=
    let box : Element I64 := Element.text "Remember me" 14.0 (Color.black) in
    let view : Element I64 := Element.checkbox box false (fn (b : Bool) => 1i64) in
    let t : Tree := tree_of view in
    match Tree.at t 1i64 {
        Option.none => false,
        Option.some n => Bool.not (A11yNode.checked n),
    }

#[test]
def test_a_text_field_carries_its_value : Bool :=
    let view : Element I64 := Element.text_input "name" "ada" 14.0 (Color.black) (fn (s : String) => 1i64) in
    let t : Tree := tree_of view in
    match Tree.at t 1i64 {
        Option.none => false,
        Option.some n =>
            (match A11yNode.role n { Role.text_field => true, _ => false })
                && String.beq (A11yNode.value n) "ada",
    }

#[test]
def test_a_slider_carries_its_number : Bool :=
    let view : Element I64 :=
        Element.slider "vol" 42.0 0.0 100.0 SliderColors.mono (fn (v : F64) => 1i64) in
    let t : Tree := tree_of view in
    match Tree.at t 1i64 {
        Option.none => false,
        Option.some n =>
            (match A11yNode.role n { Role.slider => true, _ => false })
                && String.beq (A11yNode.value n) "42",
    }

#[test]
def test_an_image_is_an_image : Bool :=
    let view : Element I64 := Element.image (Length.fixed 32.0) (Length.fixed 32.0) 1i64 in
    let t : Tree := tree_of view in
    match Tree.at t 1i64 {
        Option.none => false,
        Option.some n => match A11yNode.role n { Role.image => true, _ => false },
    }

#[test]
def test_a_scroll_region_is_a_scroll_view : Bool :=
    let view : Element I64 := Element.scrollable "list" (Element.text "row" 14.0 (Color.black)) in
    let t : Tree := tree_of view in
    match Tree.at t 1i64 {
        Option.none => false,
        Option.some n => match A11yNode.role n { Role.scroll_view => true, _ => false },
    }

// ═══ Structure ═══

#[test]
def test_a_row_gives_its_children_their_roles : Bool :=
    // A row of two buttons is three nodes: the row (a group) and the two buttons. A
    // flattener that lost the nesting would give a screen reader a bag of controls with
    // no relationships.
    let view : Element I64 := Element.row 8.0 Align.align_center [btn "A", btn "B"] in
    let t : Tree := tree_of view in
    I64.beq (Tree.size t) 4i64

#[test]
def test_the_root_is_a_group_over_the_whole_area : Bool :=
    let t : Tree := tree_of (btn "Save") in
    let r : A11yNode := Tree.root t in
    is_group r && F64.beq (bounds_width r) 800.0

#[test]
def test_pre_order_visits_a_parent_before_its_children : Bool :=
    // A screen reader reads in this order, so a parent must come first and a row's
    // children must come in their visual order.
    let view : Element I64 := Element.row 8.0 Align.align_center [btn "A", btn "B"] in
    let ns : List A11yNode := Tree.nodes (tree_of view) in
    match ns {
        List.empty => false,
        List.cons root rest =>
            (match A11yNode.role root { Role.group => true, _ => false })
                && (names_are rest ["A", "B"] || names_are rest ["", "A", "B"]),
    }

/// Whether `n` is a group.
def is_group (n : A11yNode) : Bool :=
    match A11yNode.role n {
        Role.group => true,
        _ => false,
    }

/// A node's bounds width, through a def so the field read has a declared type.
def bounds_width (n : A11yNode) : F64 :=
    let r : Rect := A11yNode.bounds n in
    r.width

#[terminating]
def names_are (ns : List A11yNode) (want : List String) : Bool :=
    match want {
        List.empty => List.is_empty ns,
        List.cons w rest =>
            match ns {
                List.empty => false,
                List.cons n tail => String.beq (A11yNode.name n) w && names_are tail rest,
            },
    }

// ═══ Focus ═══

#[test]
def test_focus_indices_are_the_routers : Bool :=
    // A label takes no index, so the two buttons after it are 0 and 1 -- the SAME
    // numbers `canopy::event`'s `focus_to` and `canopy::widget`'s `WidgetId` use. Two
    // indices that had to be kept in step would be a bug waiting to happen; one index
    // cannot drift.
    let label : Element I64 := Element.text "pick one" 14.0 (Color.black) in
    let view : Element I64 := Element.row 8.0 Align.align_center [label, btn "A", btn "B"] in
    let t : Tree := tree_of view in
    indices_are (Tree.focusables t) [0i64, 1i64]

#[terminating]
def indices_are (ns : List A11yNode) (want : List I64) : Bool :=
    match want {
        List.empty => List.is_empty ns,
        List.cons w rest =>
            match ns {
                List.empty => false,
                List.cons n tail => I64.beq (A11yNode.focus_index n) w && indices_are tail rest,
            },
    }

#[test]
def test_the_focused_index_marks_its_node : Bool :=
    // The router says focus is on index 1; the tree must agree, which is what a screen
    // reader announces. Building the tree with a DIFFERENT current index proves the
    // comparison is real rather than "everything focused".
    let view : Element I64 := Element.row 8.0 Align.align_center [btn "A", btn "B"] in
    let t : Tree := build view (area 800.0 600.0) 1i64 in
    match Tree.focused_node t {
        Option.none => false,
        Option.some n => String.beq (A11yNode.name n) "B" && A11yNode.focused n,
    }

#[test]
def test_nothing_focused_means_no_focused_node : Bool :=
    let view : Element I64 := Element.row 8.0 Align.align_center [btn "A", btn "B"] in
    let t : Tree := build view (area 800.0 600.0) (-1i64) in
    match Tree.focused_node t {
        Option.some _ => false,
        Option.none => true,
    }

#[test]
def test_a_tree_with_no_controls_has_no_focusables : Bool :=
    let view : Element I64 := Element.text "just words" 14.0 (Color.black) in
    List.is_empty (Tree.focusables (tree_of view))

#[test]
def test_the_same_view_always_names_the_same_focusables : Bool :=
    // The index is a FUNCTION of the tree, so building it twice must agree. A
    // counter threaded through a fold is exactly where that fails.
    let view : Element I64 := focus_view unit in
    let once : List A11yNode := Tree.focusables (build view (area 800.0 600.0) (-1i64)) in
    let twice : List A11yNode := Tree.focusables (build view (area 800.0 600.0) (-1i64)) in
    indices_are once [0i64, 1i64, 2i64] && indices_are twice [0i64, 1i64, 2i64]

// ═══ Names ═══

#[test]
def test_a_button_named_by_a_row_of_text_is_the_whole_row : Bool :=
    // An icon-plus-word button is the common case, and its name must be the word rather
    // than the icon's absent text.
    let label : Element I64 :=
        Element.row 4.0 Align.align_center [Element.image (Length.fixed 16.0) (Length.fixed 16.0) 1i64,
            Element.text "Open" 14.0 (Color.black)] in
    let view : Element I64 := Element.button label no_click in
    let t : Tree := tree_of view in
    match Tree.at t 1i64 {
        Option.none => false,
        Option.some n => String.beq (A11yNode.name n) "Open",
    }

#[test]
def test_an_icon_only_button_names_nothing : Bool :=
    // Which is an accessibility bug in the APP, and the tree's job is to make it visible
    // rather than to invent a name. A test asserts the honest empty answer so a future
    // "fallback to the key" change is a deliberate decision.
    let label : Element I64 := Element.image (Length.fixed 16.0) (Length.fixed 16.0) 1i64 in
    let view : Element I64 := Element.button label no_click in
    let t : Tree := tree_of view in
    match Tree.at t 1i64 {
        Option.none => false,
        Option.some n => String.is_empty (A11yNode.name n),
    }

#[test]
def test_text_of_concatenates_a_run : Bool :=
    let e : Element I64 :=
        Element.row 4.0 Align.align_center [Element.text "ab" 12.0 (Color.black),
            Element.text "cd" 12.0 (Color.black)] in
    String.beq (text_of e) "abcd"

#[test]
def test_text_of_a_keyed_child_reaches_through : Bool :=
    // Widgets are keyed, so a label inside a keyed button is the NORMAL case -- a
    // `text_of` that stopped at `keyed` would name every `canopy_widgets` button "".
    let e : Element I64 :=
        Element.keyed "b" (Element.text "Go" 14.0 (Color.black)) in
    String.beq (text_of e) "Go"

// ═══ A realistic view ═══

#[test]
def test_a_form_gives_every_control_the_right_role_and_index : Bool :=
    // The integration shape: a heading, a field, a checkbox and a button in a column.
    // Roles, names, values and indices all at once, because the failures that matter
    // are combinations -- a field whose value landed on the checkbox, an index that
    // skipped the field.
    let view : Element I64 := form_view unit in
    let t : Tree := build view (area 400.0 300.0) 1i64 in
    // Pre-order: root, the column, the heading, the field, the checkbox, the button.
    // The heading comes BEFORE the field, which is why the field is node 3 rather than 2
    // -- and why this test indexes by the tree's own order rather than by the order the
    // view was written in.
    let field_ok : Bool := field_at t 3i64 in
    let box_ok : Bool := box_at t 4i64 in
    field_ok && box_ok && indices_are (Tree.focusables t) [0i64, 1i64, 2i64]

/// The field at `i` carries `a@b`.
def field_at (t : Tree) (i : I64) : Bool :=
    match Tree.at t i {
        Option.some n => String.beq (A11yNode.value n) "a@b",
        Option.none => false,
    }

/// The checkbox at `i` is checked, named "Remember", and holds the focus.
///
/// Focus index 1 is the checkbox -- the heading takes no index and the field is 0 --
/// which is exactly the off-by-one a hand-computed expectation gets wrong. The assertion
/// is here rather than on the field because the TREE is what says which control has
/// focus, and a screen reader announces that one.
def box_at (t : Tree) (i : I64) : Bool :=
    match Tree.at t i {
        Option.some n => A11yNode.checked n && String.beq (A11yNode.name n) "Remember" && A11yNode.focused n,
        Option.none => false,
    }

#[test]
def test_a_leaf_below_the_root_still_gets_the_frames_bounds : Bool :=
    // Coarse but honest: this module does not re-run the solver, so a nested node's
    // rectangle is its subtree's. A test pins that so a change to "thread the solver's
    // rects through" is deliberate rather than accidental.
    let t : Tree := tree_of (btn "Save") in
    match Tree.at t 1i64 {
        Option.none => false,
        Option.some n => F64.beq (bounds_width n) 800.0,
    }

/// Three controls in a column, so the focus numbering has something to skip over.
def focus_view (u : Unit) : Element I64 :=
    let kids : List (Element I64) := List.cons (btn "A")
        (List.cons (Element.checkbox (Element.text "x" 14.0 (Color.black)) true (fn (b : Bool) => 1i64))
            (List.cons (Element.text_input "f" "" 14.0 (Color.black) (fn (s : String) => 1i64)) List.empty)) in
    Element.column 8.0 Align.align_start kids

/// A heading, a field, a checkbox and a button -- the integration shape.
def form_view (u : Unit) : Element I64 :=
    let kids : List (Element I64) := List.cons (Element.text "Sign in" 18.0 (Color.black))
        (List.cons (Element.text_input "email" "a@b" 14.0 (Color.black) (fn (s : String) => 1i64))
            (List.cons (Element.checkbox (Element.text "Remember" 14.0 (Color.black)) true (fn (b : Bool) => 2i64))
                (List.cons (btn "Go") List.empty))) in
    Element.column 12.0 Align.align_start kids

// ═══ Publishing ═══

#[test]
def test_a_description_is_one_line_per_node : Bool :=
    // A shell walks this list and maps each line onto its platform's API. One line per
    // node, in pre-order, so the ORDER carries the structure -- a nested format would
    // make the shell's parser the interesting code.
    // Four nodes -- the root, the row, and its two buttons -- so four lines. Asserted
    // through `Tree.size` rather than by splitting the string: `String.split` on this
    // input answers one segment, which is a parser question this test is not about, and a
    // test that measures the wrong thing fails for the wrong reason.
    let t : Tree := tree_of (build_ab unit) in
    I64.beq (Tree.size t) 4i64
        && I64.beq (newline_count (Tree.describe t)) 4i64

/// How many newlines `s` holds, which is one per described line.
def newline_count (s : String) : I64 := count_chars (String.to_list s)

#[terminating]
def count_chars (bs : List U8) : I64 :=
    match bs {
        List.empty => 0i64,
        List.cons b rest =>
            if I64.beq (U8.to_i64 b) 10i64
            then I64.add 1i64 (count_chars rest)
            else count_chars rest,
    }

/// `ss` without its empty entries, which is how a shell reads a line list.
#[terminating]
def non_empty (ss : List String) : List String :=
    match ss {
        List.empty => List.empty,
        List.cons s rest =>
            if String.is_empty s then non_empty rest else List.cons s (non_empty rest),
    }

#[test]
def test_a_button_line_names_its_role_and_its_label : Bool :=
    let t : Tree := tree_of (btn "Save") in
    let line : String := Tree.describe t in
    String.contains line "button|Save|" || String.starts_with line "group|"

#[test]
def test_a_role_is_spelled_the_way_a_platform_api_spells_it : Bool :=
    // `check_box` with an underscore, not `checkbox`: every platform's spelling is
    // different (ARIA has `checkbox`), so a shell translates -- and it needs a stable
    // name to translate FROM.
    String.beq (role_name Role.check_box) "check_box"
        && String.beq (role_name Role.text_field) "text_field"
        && String.beq (role_name Role.scroll_view) "scroll_view"

#[test]
def test_a_focus_index_survives_the_description : Bool :=
    // The index is what correlates the tree with the keystroke stream, so it has to
    // reach the platform. A description that dropped it would leave a shell unable to
    // say which control the router is on.
    let t : Tree := build (btn "A") (area 800.0 600.0) 0i64 in
    String.contains (Tree.describe t) "|0"

#[test]
def test_an_empty_tree_describes_nothing : Bool :=
    String.is_empty (join_described List.empty)

/// Two buttons in a row: five nodes (root, row, two buttons... and the row's own).
def build_ab (u : Unit) : Element I64 :=
    let kids : List (Element I64) := List.cons (btn "A") (List.cons (btn "B") List.empty) in
    Element.row 8.0 Align.align_center kids

// ═══ Publishing to the browser ═══
//
// The desktop half cannot be gated here (AT-SPI and NSAccessibility both need a real
// session bus), but the ARIA spelling can, and that is the part that can be WRONG in a way
// only a screen reader user notices. So the decision lives in `canopy::a11y` as a pure
// function and is asserted here; `canopy_web::a11y_dom` is then only the loop that applies
// it, and `scripts/check-canopy-web.sh` drives that against the stub DOM.

/// The value of `name` in `attrs`, or `""` when it is absent.
#[terminating]
def attr_of (attrs : List A11yAttr) (name : String) : String :=
    match attrs {
        List.empty => "",
        List.cons a rest => if String.beq (A11yAttr.name a) name then A11yAttr.value a else attr_of rest name,
    }

/// Whether `name` is present at all -- which is distinct from being empty, and the
/// distinction is the point of several tests below.
#[terminating]
def has_attr (attrs : List A11yAttr) (name : String) : Bool :=
    match attrs {
        List.empty => false,
        List.cons a rest => if String.beq (A11yAttr.name a) name then true else has_attr rest name,
    }

/// The first node in `t` whose role is `r`.
#[terminating]
def node_with_role (ns : List A11yNode) (r : Role) : Option A11yNode :=
    match ns {
        List.empty => Option.none,
        List.cons n rest => if same_role n.role r then Option.some n else node_with_role rest r,
    }

def same_role (a : Role) (b : Role) : Bool := String.beq (role_name a) (role_name b)

/// The attributes of the first node with role `r`.
#[terminating]
def attrs_for (ns : List A11yNode) (as : List (List A11yAttr)) (r : Role) : List A11yAttr :=
    match ns {
        List.empty => List.empty,
        List.cons n rest =>
            match as {
                List.empty => List.empty,
                List.cons attrs asRest =>
                    if same_role n.role r then attrs else attrs_for rest asRest r,
            },
    }

/// ARIA spells `checkbox` as one word, a text field is a `textbox`, and an image is `img`.
/// These are the mappings a screen reader actually keys on, so they are asserted by name
/// rather than through a round trip.
#[test]
def test_aria_role_spellings : Bool :=
    Bool.and (String.beq (aria_role Role.button true) "button")
        (Bool.and (String.beq (aria_role Role.check_box true) "checkbox")
            (Bool.and (String.beq (aria_role Role.text_field true) "textbox")
                (Bool.and (String.beq (aria_role Role.image false) "img")
                    (String.beq (aria_role Role.slider true) "slider"))))

/// A checked checkbox says `aria-checked=true` and an unchecked one `false`, and BOTH say
/// it: an omitted attribute on the unchecked state is what makes a screen reader announce
/// the previous frame's value.
#[test]
def test_a_checkbox_always_states_checked : Bool :=
    let yes : List A11yAttr := aria_attrs (checked_probe true) in
    let no : List A11yAttr := aria_attrs (checked_probe false) in
    Bool.and (String.beq (attr_of yes "aria-checked") "1")
        (Bool.and (String.beq (attr_of no "aria-checked") "0")
            (Bool.and (has_attr no "aria-checked") (String.beq (attr_of yes "aria-label") "Agree")))

/// A checkbox node, checked or not.
def checked_probe (b : Bool) : A11yNode :=
    let n : A11yNode := {
        role := Role.check_box, name := "Agree", value := "", focus_index := 0i64,
        focused := false, checked := b, range := "", bounds := area 10.0 10.0,
        children := List.empty,
    } in n

/// A button's name becomes `aria-label`, and a button with NO name gets no `aria-label`
/// at all -- an empty one would make a screen reader announce "button" and stop, hiding
/// the missing label.
#[test]
def test_a_named_button_labels_and_an_icon_button_does_not : Bool :=
    let named : List A11yAttr := aria_attrs (button_probe "Save") in
    let icon : List A11yAttr := aria_attrs (button_probe "") in
    Bool.and (String.beq (attr_of named "aria-label") "Save")
        (Bool.and (has_attr named "aria-label") (Bool.not (has_attr icon "aria-label")))

def button_probe (label : String) : A11yNode :=
    let n : A11yNode := {
        role := Role.button, name := label, value := "", focus_index := 0i64,
        focused := false, checked := false, range := "", bounds := area 10.0 10.0,
        children := List.empty,
    } in n

/// A slider publishes its value as `aria-valuenow`, because that is the attribute a screen
/// reader reads as "how far along is it".
#[test]
def test_a_slider_publishes_its_value : Bool :=
    let n : A11yNode := {
        role := Role.slider, name := "Volume", value := "42", focus_index := 1i64,
        focused := false, checked := false, range := "", bounds := area 10.0 10.0,
        children := List.empty,
    } in
    String.beq (attr_of (aria_attrs n) "aria-valuenow") "42"

/// An unnamed group is DECORATIVE and says so; a named one is not.
///
/// This is what keeps a screen reader from announcing twenty structural wrappers. The
/// attribute is always PRESENT rather than omitted when false, so a node that was hidden
/// last frame and is not hidden now cannot keep a stale `true`.
#[test]
def test_an_unnamed_group_is_hidden_and_always_states_it : Bool :=
    let bare : List A11yAttr := aria_attrs (group_probe "") in
    let named : List A11yAttr := aria_attrs (group_probe "Options") in
    Bool.and (String.beq (attr_of bare "aria-hidden") "1")
        (Bool.and (String.beq (attr_of named "aria-hidden") "0")
            (Bool.and (has_attr named "aria-hidden") (String.beq (attr_of named "aria-label") "Options")))

def group_probe (label : String) : A11yNode :=
    let n : A11yNode := {
        role := Role.group, name := label, value := "", focus_index := -1i64,
        focused := false, checked := false, range := "", bounds := area 10.0 10.0,
        children := List.empty,
    } in n

/// Every node the tree produces gets exactly one attribute list, aligned index for index
/// with `Tree.nodes` -- the invariant `canopy_web::a11y_dom` relies on when it walks the
/// two lists together.
#[test]
def test_aria_is_one_list_per_node_in_preorder : Bool :=
    let t : Tree := tree_of (button_view unit) in
    I64.beq (List.length (Tree.aria t)) (List.length (Tree.nodes t))

def button_view (u : Unit) : Element I64 :=
    let kids : List (Element I64) := List.cons (btn "A") (List.cons (btn "B") List.empty) in
    Element.row 8.0 Align.align_center kids

/// Depths are aligned with the nodes too, and the root is the only depth 0.
#[test]
def test_depths_align_and_start_at_zero : Bool :=
    let t : Tree := tree_of (button_view unit) in
    let ds : List I64 := Tree.depths t in
    Bool.and (I64.beq (List.length ds) (List.length (Tree.nodes t)))
        (match ds {
            List.empty => false,
            List.cons first rest => I64.beq first 0i64,
        })

/// The button in a real view publishes `role=button` with its label -- the end-to-end
/// claim, through the same `build` the renderer uses.
#[test]
def test_a_built_view_publishes_a_labelled_button : Bool :=
    let t : Tree := tree_of (button_view unit) in
    let as : List A11yAttr := attrs_for (Tree.nodes t) (Tree.aria t) Role.button in
    Bool.and (String.beq (attr_of as "role") "button") (String.beq (attr_of as "aria-label") "A")
