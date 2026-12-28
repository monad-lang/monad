/// Custom properties and `var()`: the palette layer a real stylesheet is written in.
///
/// `plans/products/understory-architecture.md` S12 group B's fourth item. `acorn.css` and
/// `docgen.css` define their whole palette as custom properties on `:root` and then write
/// `background: var(--bg); color: var(--text)` everywhere, so without this every colour on the
/// docs site resolves to `color_none` and the page is unstyled text.
///
/// ## The substitution is a DOCUMENT pass, and that is the whole design
///
/// CSS resolves a custom property by INHERITANCE from the element's ancestors, and a `:root`
/// declaration is simply the one every element inherits. So a `var()` on any node can name a
/// value declared three ancestors up, and the resolution needs the tree.
///
/// That is why this runs in `style.mo`, over the winner lists the cascade produced, rather than
/// inside `computed.mo`'s `apply_decl`: `apply_decl` sees one declaration block and no ancestors.
/// The split is the same one `font-size` inheritance already forced (`computed.mo` resolves a
/// block, `layout.mo` walks the chain), applied to a property whose INHERITED value is a token
/// list rather than a number.
///
/// ## What is resolved, and what is honestly not
///
///   * `--name: <tokens>` declarations are collected, in cascade order, from the element's own
///     block and every ancestor's, nearest last -- so the nearest declaration wins, exactly as
///     `color` does.
///   * `var(--name)` in a VALUE is replaced by that declaration's tokens.
///   * `var(--name, <fallback>)` uses the fallback when nothing on the chain declares `--name`.
///     The comma is `motes/css`'s `Component.comp_comma`, so the fallback is everything after the
///     first comma in the `var(...)` argument list.
///   * A `var()` whose name resolves to nothing and which has no fallback leaves the WHOLE
///     declaration alone rather than substituting an empty value. CSS says such a declaration is
///     invalid at computed-value time, i.e. it does not apply at all -- which is exactly "leave
///     the cascade's value as it would have been without this declaration", so dropping the
///     declaration is right and substituting nothing (which would make `padding: ;` mean zero)
///     would be wrong.
///
/// NOT done, stated rather than implied: `@property` registrations, `env()`, and a `var()`
/// nested inside another `var()`'s fallback (it resolves one level, which covers every sheet in
/// the tree -- a nested fallback is rare enough that guessing at it would be worse than saying
/// so). A custom property that names ANOTHER custom property (`--a: var(--b)`) resolves one level
/// for the same reason.
use css::lib {CssDecl, Component, Item, ParsedItem, Rule, Sheet}
use css::lib {CssDecl.plain, CssDecl.prop, CssDecl.value, CssDecl.important}
use css::lib {Component.call, Component.comma, Component.ident}
use css::lib {Rule.decls, Sheet.items}
use init::shared {Shared}

/// The prefix that makes a property a custom property.
pub def prefix : String := "--"

/// Whether `name` names a custom property.
pub def is_custom_name (name : String) : Bool :=
    String.starts_with prefix name

/// One custom property's declaration: its name (the property spelling, `--` and all) and its token
/// list, in the ORDER the cascade put it in.
///
/// A struct rather than a `Pair` so a lookup reads as `binding.value`, and `Copy` because a lookup
/// compares every name on the chain and then reads the one that matched.
pub struct Binding {
    name : String,
    value : List Component,
}

pub instance Copy Binding {
    def copy (b : Binding) : Pair Binding Binding := Pair.pair b b
}

/// `List Component` is a token list built from `String`s; a duplicate SHARES one list.
///
/// CONCRETE, not `[Copy A] Copy (List A)`: a parametric instance's premise is not discharged by
/// this checker. See plans/type-system/parametric-instance-premise-not-discharged.md.
pub instance Copy (List Component) {
    def copy (cs : List Component) : Pair (List Component) (List Component) := Pair.pair cs cs
}

/// The `Option` layer over it, for a lookup's result.
pub instance Copy (Option (List Component)) {
    def copy (o : Option (List Component))
        : Pair (Option (List Component)) (Option (List Component)) := Pair.pair o o
}

/// A declaration list is a list of immutable records, so a duplicate SHARES one list. Needed
/// because `substitute_shared`'s owner is returned through `Shared.read_with`.
///
/// `style.mo` declares this too, in its own module. The self-hosted checker keys an instance by
/// its resolved name so a re-declaration there shadows rather than collides, but the Rust host
/// panics on the duplicate (`duplicate definition in module: instance-Copy-(List CssDecl)`), so
/// only ONE module may declare it. This one is the `Shared.read_with` site, so it stays here;
/// `style.mo` already had it before the migration.
pub instance Copy (List CssDecl) {
    def copy (ds : List CssDecl) : Pair (List CssDecl) (List CssDecl) := Pair.pair ds ds
}

/// A custom property's name and value.
pub def Binding.of (name : String) (value : List Component) : Binding :=
    { name := name, value := value }

/// The bindings in `decls`: every custom property, in list order.
///
/// The name is kept WITH its `--`, and that is the matching rule: a `var(--bg)` argument arrives as
/// the ident `--bg` (`motes/css` keeps the token verbatim), so the declaration's property name and
/// the call's argument are the same spelling and `lookup` compares them directly. Stripping the
/// prefix on one side and not the other is how a resolver silently matches nothing.
///
/// The caller folds ancestor chains by concatenating, so "later wins" is the ordinary
/// last-declaration-wins rule and no ranking is repeated here -- the cascade already did it.
#[terminating]
pub def bindings_of (decls : List CssDecl) (acc : List Binding) : List Binding :=
    match decls {
        List.empty => List.reverse acc,
        List.cons d rest =>
            if is_custom_name (CssDecl.prop d)
            then bindings_of rest (List.cons (Binding.of (CssDecl.prop d) (CssDecl.value d)) acc)
            else bindings_of rest acc,
    }

/// The last binding for `name` on `chain`, or `none`.
///
/// Searched to the END because the chain is ancestor-first: the nearest declaration is the one that
/// wins, which is CSS's inheritance rule and the reason the caller concatenates instead of
/// prepending.
#[partial]
pub def lookup (chain : Shared (List Binding)) (name : String) (found : Option (List Component))
    : Option (List Component) :=
    Shared.read_with (fn (bindings : List Binding) =>
        match bindings {
            List.empty => found,
            List.cons b rest =>
                if String.beq b.name name
                then lookup (Shared.of rest) name (Option.some b.value)
                else lookup (Shared.of rest) name found,
        }) chain

/// `decls` with every `var()` in every value substituted from `chain`.
///
/// A list, not a list plus a map: the declaration ORDER is what `computed.mo`'s shorthand/longhand
/// rule depends on (`margin: 1em 0; margin-top: 6px`), so this pass must not reorder anything. A
/// declaration whose `var()` cannot be resolved is DROPPED -- see the module header.
///
/// `chain` arrives BEHIND A HANDLE, and that is forced rather than stylistic: the chain is a
/// `List Binding`, a list is affine, and the per-declaration recursion reads it once per
/// declaration -- a plain `(chain : List Binding)` parameter is rejected as "`chain` is used 2 times
/// but is affine". `Shared` is `Copy` unconditionally, so the handle travels and every read
/// re-borrows the payload. Exactly the restructure `style.mo`'s `style_cascade` records.
pub def substitute (decls : List CssDecl) (chain : Shared (List Binding)) : List CssDecl :=
    substitute_go decls chain List.empty

/// `substitute` over a declaration list that is itself behind a handle.
///
/// `style.mo` already holds the block in a handle (to ask whether it needs the pass at all), and an
/// owned copy would be a second read of an affine list. `Shared.read` hands the payload to the
/// lambda, which is the whole substitution.
pub def substitute_shared (decls : Shared (List CssDecl)) (chain : Shared (List Binding))
    : List CssDecl :=
    Shared.read_with (fn ds => substitute_go ds chain List.empty) decls

/// `substitute`'s fold.
#[terminating]
def substitute_go (decls : List CssDecl) (chain : Shared (List Binding)) (acc : List CssDecl)
    : List CssDecl :=
    match decls {
        List.empty => List.reverse acc,
        List.cons d rest =>
            match substitute_value (CssDecl.value d) chain List.empty {
                Option.none => substitute_go rest chain acc,
                Option.some value => substitute_go rest chain (List.cons (with_value d value) acc),
            },
    }

/// `d` with its value replaced, keeping its name and importance.
def with_value (d : CssDecl) (value : List Component) : CssDecl :=
    CssDecl.of (CssDecl.prop d) value (CssDecl.important d)

/// `values` with every `var()` substituted, or `none` when one cannot be resolved.
#[terminating]
pub def substitute_value (values : List Component) (chain : Shared (List Binding))
    (acc : List Component) : Option (List Component) :=
    match values {
        List.empty => Option.some (List.reverse acc),
        List.cons c rest =>
            match substitute_component c chain {
                Option.none => Option.none,
                Option.some comps => substitute_value rest chain (prepend_rev comps acc),
            }
    }

/// `comps` reversed onto `acc`: one `var()` may expand to several components
/// (`var(--shadow)` naming `0 1px 2px black`), so the fold cannot cons one at a time.
#[terminating]
def prepend_rev (comps : List Component) (acc : List Component) : List Component :=
    match comps {
        List.empty => acc,
        List.cons c rest => prepend_rev rest (List.cons c acc),
    }

/// One component, substituted. A `var()` resolves; a nested function's ARGUMENTS are substituted
/// too (`rgb(var(--r), 0, 0)`), because a palette entry is often one channel.
pub def substitute_component (c : Component) (chain : Shared (List Binding))
    : Option (List Component) :=
    match c {
        Component.comp_function name args =>
            if String.beq name "var"
            then resolve_var args chain
            else
                match substitute_value args chain List.empty {
                    Option.none => Option.none,
                    Option.some inner =>
                        Option.some (List.cons (Component.call name inner) List.empty),
                },
        Component.comp_ident _ => Option.some (List.cons c List.empty),
        Component.comp_string _ => Option.some (List.cons c List.empty),
        Component.comp_number _ => Option.some (List.cons c List.empty),
        Component.comp_hash _ => Option.some (List.cons c List.empty),
        Component.comp_comma => Option.some (List.cons c List.empty),
    }

/// A `var(…)` call's answer: the named custom property's tokens, or its fallback, or `none`.
///
/// The argument list is `--name`, or `--name , <fallback>`: `motes/css` keeps the comma as a
/// `comp_comma` leaf, so the fallback is "everything after the first comma" and needs no second
/// grammar. A call with NO name (an empty argument list) resolves to `none`, which drops the
/// declaration -- the honest answer for a malformed `var()`.
pub def resolve_var (args : List Component) (chain : Shared (List Binding))
    : Option (List Component) :=
    match args {
        List.empty => Option.none,
        List.cons first rest =>
            match first {
                Component.comp_ident name =>
                    match lookup chain name Option.none {
                        Option.some value => Option.some value,
                        Option.none => fallback_of rest,
                    },
                Component.comp_string name =>
                    // `var("--bg")` does not exist in CSS, but a caller's token list can carry a
                    // string where an ident belongs; treat it as the name rather than dropping the
                    // declaration.
                    match lookup chain name Option.none {
                        Option.some value => Option.some value,
                        Option.none => fallback_of rest,
                    },
                Component.comp_number _ => Option.none,
                Component.comp_hash _ => Option.none,
                Component.comp_function _ _ => Option.none,
                Component.comp_comma => Option.none,
            },
    }

/// A `var()`'s fallback: everything after the first comma, or `none` when there is no comma.
pub def fallback_of (rest : List Component) : Option (List Component) :=
    match rest {
        List.empty => Option.none,
        List.cons c tail =>
            match c {
                Component.comp_comma =>
                    match tail {
                        List.empty => Option.none,
                        List.cons _ _ => Option.some tail,
                    },
                Component.comp_ident _ => Option.none,
                Component.comp_string _ => Option.none,
                Component.comp_number _ => Option.none,
                Component.comp_hash _ => Option.none,
                Component.comp_function _ _ => Option.none,
            },
    }

/// Whether `bindings` holds anything at all.
///
/// The early-out a caller needs when the chain is already built and behind a handle: `Shared.read`
/// hands the payload to a lambda, so the test costs one borrow and the `substitute` it guards costs
/// a full pass. A named def because a lambda body that is a bare match confuses the affine walk in
/// `style.mo`'s larger expression.
pub def has_custom_list (bindings : List Binding) : Bool :=
    match bindings {
        List.empty => Bool.false,
        List.cons _ _ => Bool.true,
    }

/// Whether `decls` declares any custom property at all -- a cheap early-out for a sheet that
/// never mentions one (the demo's own stylesheet, and every test fixture built by hand).
#[terminating]
pub def has_custom (decls : List CssDecl) : Bool :=
    match decls {
        List.empty => Bool.false,
        List.cons d rest =>
            if is_custom_name (CssDecl.prop d) then Bool.true else has_custom rest,
    }

/// Whether any item in `parsed` DECLARES a custom property or MENTIONS `var(` -- the per-sheet
/// early-out a caller can take before walking any parent chain.
///
/// Both halves are needed, and the second is the one that is easy to miss: a sheet can be written
/// entirely with fallbacks (`background: var(--nope, #abcdef)`) and declare no `--x` at all, and
/// skipping it would leave the `var()` in the value, which nothing downstream can read. So the test
/// is "does this sheet participate in custom properties", not "does it define one".
#[terminating]
pub def any_custom (parsed : List ParsedItem) : Bool :=
    match parsed {
        List.empty => Bool.false,
        List.cons it rest =>
            if item_has_custom it then Bool.true else any_custom rest,
    }

/// One parsed item's participation: a rule's declarations, or an at-rule body's items.
#[terminating]
def item_has_custom (it : ParsedItem) : Bool :=
    match it {
        ParsedItem.parsed_rule _ decls => any_var_use decls,
        ParsedItem.parsed_at_rule body => any_custom body,
    }

/// Whether `decls` declares a custom property or has a `var()` anywhere in a value.
#[terminating]
pub def any_var_use (decls : List CssDecl) : Bool :=
    match decls {
        List.empty => Bool.false,
        List.cons d rest =>
            if is_custom_name (CssDecl.prop d) then Bool.true
            else if value_has_var (CssDecl.value d) then Bool.true
            else any_var_use rest,
    }

/// Whether any component of `values` is a `var()` call (or contains one).
#[terminating]
pub def value_has_var (values : List Component) : Bool :=
    match values {
        List.empty => Bool.false,
        List.cons c rest =>
            if component_has_var c then Bool.true else value_has_var rest,
    }

/// Whether `c` is a `var()` call, or a function whose arguments contain one.
pub def component_has_var (c : Component) : Bool :=
    match c {
        Component.comp_function name args =>
            if String.beq name "var" then Bool.true else value_has_var args,
        Component.comp_ident _ => Bool.false,
        Component.comp_string _ => Bool.false,
        Component.comp_number _ => Bool.false,
        Component.comp_hash _ => Bool.false,
        Component.comp_comma => Bool.false,
    }

/// The custom properties `sheets` declare ANYWHERE, ignoring selectors entirely.
///
/// The blunt answer, and it is a deliberate v1 cut documented at the call site rather than a
/// cascade rule: a sheet's `:root` block is what a real sheet uses, and `style.mo` supplies the
/// ancestor chain (`declared`/`inherited` in `ua_sheet`-free terms). This entry point exists for a
/// caller that has sheets but no document model -- `motes/docgen`'s colour lookup and a unit test
/// of the substitution itself.
#[terminating]
pub def sheet_bindings (sheets : List Sheet) : List Binding :=
    sheet_bindings_go sheets List.empty

#[terminating]
def sheet_bindings_go (sheets : List Sheet) (acc : List Binding) : List Binding :=
    match sheets {
        List.empty => List.reverse acc,
        List.cons s rest => sheet_bindings_go rest (item_bindings (Sheet.items s) acc),
    }

/// Every custom property in `items`, including those inside an at-rule body.
///
/// An at-rule body is walked because `:root` custom properties are commonly written inside a
/// `@media` block, and a palette that vanished at a breakpoint would be worse than one applied
/// everywhere -- the same "apply rather than ignore" reasoning `matching.mo`'s `parse_item` rejects
/// for DECLARATIONS (where applying a print-only rule is a real bug) but this entry point is the
/// selector-blind one, so there is no condition to test.
#[terminating]
def item_bindings (items : List Item) (acc : List Binding) : List Binding :=
    match items {
        List.empty => List.reverse acc,
        List.cons it rest =>
            match it {
                Item.item_rule r => item_bindings rest (append_bindings (Rule.decls r) acc),
                Item.item_at_rule _ _ body => item_bindings rest (item_bindings body acc),
            },
    }

/// `ds`'s custom properties appended to `acc` in order.
#[terminating]
def append_bindings (ds : List CssDecl) (acc : List Binding) : List Binding :=
    match ds {
        List.empty => acc,
        List.cons d rest =>
            if is_custom_name (CssDecl.prop d)
            then append_bindings rest (List.cons (Binding.of (CssDecl.prop d) (CssDecl.value d)) acc)
            else append_bindings rest acc,
    }
