/// The printer: a `Sheet` back to CSS text, pretty or minified.
///
/// `plans/library-ideas/css.md` §Rendering. The round-trip property the mote is
/// founded on is `to_string (parse (to_string (parse s))) == to_string (parse s)` --
/// the printer NORMALISES, so a second print must be a fixpoint. Every choice here is
/// therefore about being reproducible from the value alone, never about matching the
/// input byte for byte:
///
///   * a selector is emitted as the `String` the parser captured, joined with `", "`;
///   * a value's components are joined with ONE space, except a `,`, which attaches to
///     the component before it and is followed by one space;
///   * indentation comes from `RenderOpts.indent`, repeated by depth.
///
/// Pretty and minified output differ only in whitespace, which is what lets the golden
/// test pin both from one value.
use std::list {List.intercalate}
use std::derive {derive_copy}
use std::derive {derive_beq}
use lib::value {Component, CssDecl, Item, Rule, Sheet}

/// How to render. Options rather than a boolean flag, and every field named at every
/// literal: a partial struct literal is filled POSITIONALLY on the Rust host (the
/// `Html.RenderOpts` trap), so `Css.RenderOpts.pretty` and `Css.RenderOpts.compact` are
/// named values rather than defaults a caller adjusts.
#[derive BEq]
pub struct RenderOpts {
    /// One level of indentation.
    indent : String,
    /// Drop the space after `:` and the space before `!important`.
    minify : Bool,
    /// Emit a final newline after the last rule.
    trailing_newline : Bool,
}

pub instance Copy RenderOpts {
    def copy (o : RenderOpts) : Pair RenderOpts RenderOpts := Pair.pair o o
}

/// Two-space indentation, one declaration per line, trailing newline.
pub def RenderOpts.pretty : RenderOpts :=
    { indent := "  ", minify := false, trailing_newline := true }

/// No indentation, no spaces around `:`, no trailing newline.
pub def RenderOpts.compact : RenderOpts :=
    { indent := "", minify := true, trailing_newline := false }

/// Build options explicitly.
pub def RenderOpts.of (indent : String) (minify : Bool) (trailing_newline : Bool) : RenderOpts :=
    { indent := indent, minify := minify, trailing_newline := trailing_newline }

// ═══ Components ═══

/// `s` with the characters a CSS string cannot carry escaped.
///
/// Backslash and double quote only, which is the minimum that makes the output
/// re-parseable. A newline inside a string would need `\a`; this printer never emits
/// one, because the parser normalises it on the way in.
pub def escape_string (s : String) : String :=
    escape_string_go s 0i64 (String.length s)

#[terminating]
def escape_string_go (s : String) (i : I64) (n : I64) : String :=
    if I64.beq i n then ""
    else
        match String.get s i {
            Option.some b =>
                let code : I64 := U8.to_i64 b in
                if I64.beq code 92i64
                then String.concat "\\\\" (escape_string_go s (I64.add i 1i64) n)
                else if I64.beq code 34i64
                then String.concat "\\\"" (escape_string_go s (I64.add i 1i64) n)
                else String.concat (String.slice s i 1i64) (escape_string_go s (I64.add i 1i64) n),
            Option.none => "",
        }

/// One component, in source form. `name(arg, arg)` re-adds the punctuation the model
/// stripped.
#[terminating]
def render_component (c : Component) : String :=
    match c {
        Component.comp_ident name => name,
        Component.comp_string value =>
            String.concat_list ["\"", escape_string value, "\""],
        Component.comp_number value => value,
        Component.comp_hash value => String.concat "#" value,
        Component.comp_function name args =>
            if String.beq name "url"
            then String.concat_list [name, "(", render_url_args args, ")"]
            else String.concat_list [name, "(", render_components args, ")"],
        Component.comp_comma => ",",
    }

/// A component list, with commas ATTACHED and everything else space-separated.
///
/// The join that makes the round-trip a fixpoint regardless of the input's spacing: a
/// `,` abuts the component before it and is followed by one space, which is the single
/// spelling both `minmax(8rem, max-content)` and `transition: filter 1s, background 2s`
/// normalise to. Space-separating the comma (`filter 1s , background`) is still legal
/// CSS, but then a second print would have to make the same choice -- and the fixpoint
/// property is stated on the FIRST print.
#[terminating]
def render_components (cs : List Component) : String :=
    match cs {
        List.empty => "",
        List.cons c rest => render_component_with_sep c rest,
    }

/// One component and the separator that follows it.
///
/// The separator is decided by what comes NEXT, not by what came before: a `,` HEAD is emitted as
/// the comma itself (with its own trailing space), and a `,` in TAIL position means the component
/// just printed must not add the space that a normal token would. Getting this wrong prints
/// `a , b` or `a ,, b` -- both of which the declaration fixtures caught on the first run.
#[terminating]
def render_component_with_sep (c : Component) (rest : List Component) : String :=
    match rest {
        List.empty =>
            if is_comma c then "," else render_component c,
        List.cons next next_rest =>
            if is_comma c then String.concat ", " (render_components (List.cons next next_rest))
            else if is_comma next
            then String.concat (render_component c) (render_components (List.cons next next_rest))
            else String.concat (render_component c)
                (String.concat " " (render_components (List.cons next next_rest))),
    }

/// Whether a component is the `,` separator.
def is_comma (c : Component) : Bool :=
    match c {
        Component.comp_comma => true,
        _ => false,
    }

/// `url(...)` arguments, rendered WITHOUT quotes around a bare string.
///
/// `url("a.css")` and `url(a.css)` are the same URL, and the second is the spelling
/// every real stylesheet uses -- so the printer emits the canonical form and a
/// round-trip is a fixpoint. Quoting them (what the generic path does, since a string
/// component re-adds its quotes) produced `url("a.css")`, which the golden test caught.
#[terminating]
def render_url_args (args : List Component) : String :=
    List.intercalate ", " (map_url_args args)

#[terminating]
def map_url_args (cs : List Component) : List String :=
    match cs {
        List.empty => List.empty,
        List.cons c rest =>
            let here : String :=
                match c {
                    Component.comp_string value => value,
                    _ => render_component c,
                } in
            List.cons here (map_url_args rest),
    }

// ═══ Declarations and rules ═══

/// One declaration, with its trailing `;`.
pub def CssDecl.render (opts : RenderOpts) (d : CssDecl) : String :=
    let value : String := render_components d.value in
    if d.important
    then
        if opts.minify
        then String.concat_list [d.prop, ":", value, "!important;"]
        else String.concat_list [d.prop, ": ", value, " !important;"]
    else
        if opts.minify
        then String.concat_list [d.prop, ":", value, ";"]
        else String.concat_list [d.prop, ": ", value, ";"]

/// The selector list, joined with `", "`.
def render_selectors (ss : List String) : String :=
    List.intercalate ", " ss

/// `depth` repetitions of the indent unit.
#[terminating]
def indent_of (opts : RenderOpts) (depth : I64) : String :=
    if I64.lt depth 1i64 then ""
    else String.concat opts.indent (indent_of opts (I64.sub depth 1i64))

/// A rule at `depth`: selector list, `{`, one declaration per line, `}`.
pub def Rule.render (opts : RenderOpts) (depth : I64) (r : Rule) : String :=
    let pad : String := indent_of opts depth in
    let inner : String := indent_of opts (I64.add depth 1i64) in
    let body : String := render_decls opts inner r.decls in
    if opts.minify
    then String.concat_list [pad, render_selectors r.selectors, "{", body, "}"]
    else
        String.concat_list
            [pad, render_selectors r.selectors, " {\n", body, "\n", pad, "}"]

/// The declarations of one rule, each on its own line and JOINED by newlines.
///
/// No trailing newline: the caller supplies the one that closes the block. Emitting
/// one here as well -- the obvious spelling, "each declaration plus a newline" -- makes
/// every rule end with a blank line, which the golden test caught.
#[terminating]
def render_decls (opts : RenderOpts) (inner : String) (ds : List CssDecl) : String :=
    match ds {
        List.empty => "",
        List.cons d rest =>
            if opts.minify
            then String.concat (CssDecl.render opts d) (render_decls opts inner rest)
            else
                let head : String := String.concat inner (CssDecl.render opts d) in
                match rest {
                    List.empty => head,
                    List.cons _ _ => String.concat (String.concat head "\n")
                        (render_decls opts inner rest),
                },
    }

// ═══ Items and sheets ═══

/// One item at `depth`.
pub def Item.render (opts : RenderOpts) (depth : I64) (i : Item) : String :=
    match i {
        Item.item_rule rule => Rule.render opts depth rule,
        Item.item_at_rule name prelude body =>
            // Each list is consumed ONCE, through a pattern match, and rebuilt from its
            // own parts -- so `prelude` and `body` are never read twice (the affine rule
            // would otherwise flag both; a one-`cons` rebuild is cheaper than the copy a
            // `Clone` would buy).
            render_at_rule opts depth name prelude body
    }

/// One at-rule: `@name prelude;`, or `@name prelude { body }`.
///
/// `#[terminating]` because `render_at_rule` and `render_items` are MUTUALLY recursive
/// (an at-rule body holds items, an item may be an at-rule) and the structural check
/// only follows SELF-recursion. The measure is still real: every cycle descends one
/// level of at-rule nesting, and nesting past the parser's `depth_limit` never reaches
/// the printer in the first place.
#[terminating]
def render_at_rule
    (opts : RenderOpts) (depth : I64) (name : String)
    (prelude : List Component) (body : List Item) : String :=
    let pad : String := indent_of opts depth in
    let head : String :=
        match prelude {
            List.empty => String.concat "@" name,
            List.cons first first_rest =>
                String.concat_list
                    ["@", name, " ", render_components (List.cons first first_rest)],
        } in
    match body {
        List.empty => String.concat_list [pad, head, ";"],
        List.cons first first_rest =>
            let inner : String :=
                render_items opts (I64.add depth 1i64) (List.cons first first_rest) in
            if opts.minify
            then String.concat_list [pad, head, "{", inner, "}"]
            else String.concat_list [pad, head, " {\n", inner, "\n", pad, "}"]
    }

/// Every item at `depth`, newline-SEPARATED when pretty (never newline-terminated --
/// see `render_decls`).
#[terminating]
def render_items (opts : RenderOpts) (depth : I64) (is : List Item) : String :=
    match is {
        List.empty => "",
        List.cons i rest =>
            let here : String := Item.render opts depth i in
            if opts.minify
            then String.concat here (render_items opts depth rest)
            else
                match rest {
                    List.empty => here,
                    List.cons _ _ =>
                        String.concat (String.concat here "\n") (render_items opts depth rest),
                },
    }

/// A whole sheet.
pub def Sheet.render (opts : RenderOpts) (s : Sheet) : String :=
    let body : String := render_items opts 0i64 s.items in
    if opts.trailing_newline
    then String.concat body "\n"
    else body

/// A sheet, pretty.
pub def Sheet.to_string (s : Sheet) : String :=
    Sheet.render RenderOpts.pretty s

/// A sheet, minified.
pub def Sheet.to_string_min (s : Sheet) : String :=
    Sheet.render RenderOpts.compact s
