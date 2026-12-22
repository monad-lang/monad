/// Publish the accessibility tree to the DOM: a mirrored `div` per accessibility node,
/// carrying the ARIA attributes `canopy::a11y` decided on.
///
/// ## Why a mirror rather than attributes on the canvas
///
/// A Canopy view is drawn into ONE `<canvas>`. There is no DOM element per button, because
/// that is the whole reason the framework exists (a widget is a value, not a tag).
/// Assistive technology cannot see pixels, so the accessible structure has to be a SECOND
/// tree beside the canvas: real DOM nodes, each carrying its role, name and state, with the
/// canvas itself hidden from the a11y tree.
///
/// The mirror is clipped rather than `display: none`d -- see `mirror_style` -- and every
/// node is `pointer-events: none`, so a screen reader reads it while the mouse and the
/// keyboard keep going through the canvas, where the router already is. Publishing
/// therefore cannot change what a click does.
///
/// ## Why this module decides nothing
///
/// A wrong `aria-checked` is a bug a screen reader user discovers, so the decision has to
/// be testable without a browser. `canopy::a11y::aria_attrs` owns it as a pure function of
/// a node, with unit tests. This file is the platform half only: create an element per
/// node, write the attribute list onto it, nest them by depth.
///
/// ## Why it never names an accessibility node
///
/// `canopy::a11y`'s `Node` and `web_wasm`'s DOM `Node` are different types with the same
/// name, and `use ... as` renaming does not resolve a type's DOTTED accessors (it parses
/// and then fails at the accessor -- found while writing this). So this module imports
/// only the DOM `Node`, and reaches the tree through the two FLAT lists
/// `canopy::a11y` produces beside `Tree.nodes`: the attributes per node, and the depth
/// per node. Pre-order plus depth is enough to rebuild the nesting (a node's parent is
/// the nearest earlier node one level shallower), which is why the flat form loses
/// nothing here.
use canopy::a11y {A11yAttr, A11yAttr.name, A11yAttr.value, Tree, build, Tree.aria, Tree.depths}
use canopy::types {Element, Element.map}
use canopy_layout {Rect}
use web_wasm {Node, Dom.append, Dom.create, Dom.set_attr}

/// `Msg` dropped: the accessibility tree carries no message, so every message becomes the
/// same placeholder and `Element.map` erases the parameter.
def ignore_msg {A : Type} (m : A) : I64 :=
    let _ : A := m in
    0i64

/// The container the mirrored tree lives in, under `parent`.
///
/// `role="presentation"` keeps the CONTAINER out of the accessibility tree as a node of
/// its own: a screen reader should announce the controls, not a group wrapped around all
/// of them. The nodes appended under it are its children in the DOM and separate nodes in
/// the a11y tree, which is exactly the relationship wanted.
pub def mirror_of (parent : Node) : IO Node := do {
    let root <- Dom.create "div";
    Dom.set_attr root "id" "canopy-a11y";
    Dom.set_attr root "role" "presentation";
    Dom.set_attr root "style" mirror_style;
    Dom.append parent root;
    IO.pure root
}

/// Where the mirror sits: over the canvas, invisible, and out of the pointer's way.
///
/// `clip-path: inset(50%)` rather than `display: none` or `visibility: hidden`, because
/// both of those REMOVE the subtree from the accessibility tree -- a hidden node is not a
/// node a screen reader can find, which is the opposite of what this is for.
/// `pointer-events: none` is what stops a click on the mirror reaching a node nothing is
/// listening to.
def mirror_style : String := String.concat
    "position:absolute;left:0;top:0;width:1px;height:1px;overflow:hidden;"
    "clip-path:inset(50%);white-space:nowrap;pointer-events:none;"

/// Publish `view`, laid out in `area` with the router's focus at `focused`, into `mirror`.
///
/// Answers the node count published, which is what a caller reports and a test asserts on.
///
/// `Msg` is ERASED to `I64` before the tree is built, because `canopy::a11y::build` is
/// monomorphic at `Element I64` -- an accessibility node has no message in it (a role, a
/// name, a value and a rectangle are all `Msg`-free), so the parameter is noise to this
/// module and `Element.map` with a constant drops it. Making `build` polymorphic instead
/// was tried and is NOT viable on this compiler: `Element Msg` forces a generic
/// instantiation whose elaboration fails with `Node` unresolvable inside `a11y` itself
/// ("unknown type 'Node' in canopy.a11y::root_of"), which is a compiler bug rather than a
/// definition problem. Erasing at the boundary sidesteps it and costs one tree map.
///
/// The caller clears the mirror first (see `clear`): a tree that shrank must not leave the
/// previous frame's extra nodes behind, and a stale `aria-checked="true"` on a checkbox
/// that is now unchecked is precisely the bug a screen reader user would hit.
pub def publish {Msg : Type} (mirror : Node) (view : Element Msg) (area : Rect)
    (focused : I64) : IO I64 := do {
    let plain : Element I64 := Element.map ignore_msg view;
    let t : Tree := build plain area focused;
    let stack : List Open := List.cons (open_at (-1i64) mirror) List.empty;
    let count <- publish_into stack mirror (Tree.depths t) (Tree.aria t);
    IO.pure count
}

/// An open element and the depth it sits at, so a child can find its parent.
pub struct Open {
    depth : I64,
    el : Node,
}

pub def Open.depth (o : Open) : I64 := o.depth
pub def Open.el (o : Open) : Node := o.el

def open_at (d : I64) (el : Node) : Open :=
    let o : Open := { depth := d, el := el } in o

/// One element per (attrs, depth), appended to the parent that depth implies.
#[terminating]
def publish_into (stack : List Open) (mirror : Node) (ds : List I64)
    (as : List (List A11yAttr)) : IO I64 :=
    match ds {
        List.empty => IO.pure 0i64,
        List.cons d dsRest =>
            match as {
                List.empty => IO.pure 0i64,
                List.cons attrs asRest => do {
                    let parent : Node := parent_for stack (I64.sub d 1i64) mirror;
                    let el <- create_with attrs;
                    Dom.append parent el;
                    let more <- publish_into (List.cons (open_at d el) stack) mirror dsRest asRest;
                    IO.pure (I64.add 1i64 more)
                },
            },
    }

/// The most recently opened element at `depth`, or `fallback`.
///
/// A pre-order walk means the nearest earlier node one level shallower IS the parent, and
/// the stack holds the open path, so the first match is the answer. `-1` matches nothing in
/// a tree (depths start at 0), which is what makes the mirror itself the root's parent.
#[terminating]
def parent_for (stack : List Open) (depth : I64) (fallback : Node) : Node :=
    match stack {
        List.empty => fallback,
        List.cons o rest => if I64.beq (Open.depth o) depth then Open.el o else parent_for rest depth fallback,
    }

/// A `div` with `attrs` written onto it.
///
/// The tag is always `div`: the role attribute says what the node IS, and `div` with
/// `role="button"` is the canonical ARIA form. A real `<button>` would have the browser's
/// own focus and activation behaviour applied to a node nothing is listening to, which
/// would fight the canvas's router rather than describe it.
def create_with (attrs : List A11yAttr) : IO Node := do {
    let el <- Dom.create "div";
    apply_attrs el attrs;
    IO.pure el
}

/// Write every attribute in `attrs` onto `el`, in order.
#[terminating]
def apply_attrs (el : Node) (attrs : List A11yAttr) : IO Unit :=
    match attrs {
        List.empty => IO.pure Unit.unit,
        List.cons a rest => do {
            Dom.set_attr el (A11yAttr.name a) (A11yAttr.value a);
            apply_attrs el rest
        },
    }
