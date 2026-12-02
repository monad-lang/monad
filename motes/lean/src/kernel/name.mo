/// Hierarchical names: Lean's `Name`.
///
/// A name is `anonymous`, a string component over a prefix (`name_str`), or a
/// numeric component over a prefix (`name_num`). That is Lean's representation
/// exactly, and it is what makes `_private.Lean.Expr.0.app` a single name
/// rather than a qualified path this kernel would have to re-split.
///
/// ## Ordering
///
/// `Name.compare` compares component-wise from the ROOT inward, which is
/// Lean's `Name.cmp` order: prefixes first, then the last component, and a
/// shorter name that is a prefix of a longer one is smaller
/// (`anonymous` < everything). Within one position a `num` component sorts
/// BELOW a `str` component, matching Lean's `| .num _ _, .str _ _ => .lt`.
///
/// Why bother when the environment is a list: `Environment.find` walks a list
/// by equality, so the order is not load-bearing yet. It IS load-bearing for
/// `Level.compare`'s `param` arm (two distinct parameters must be ordered so
/// `max u v` normalizes), and it is what a later hash map keys on. Having one
/// total order now means a name hash and a name sort cannot disagree later.
///
/// ## Encoding
///
/// `Name.encode`/`Name.decode` are the CODEC's spelling, not Lean's: one atom
/// with components joined by `.`, where `\` escapes `\`, `.` and a leading
/// `#`, and `#` introduces a numeric component. `Name.to_string` is the
/// human/Lean-style rendering used by diagnostics.
///
/// Depends on `kernel::ordering` and the prelude.
use lib::kernel::ordering {Ordering}
use std::list {}

/// One component of a name.
pub type NameComp {
    /// A string component (`Lean.Expr`'s `Lean`, or `app`).
    comp_str (s : String),
    /// A numeric component (`_private.Lean.Expr.0`'s `0`, or the hygiene
    /// suffix `_uniq.1234`).
    comp_num (n : U64),
}

pub instance Copy NameComp {
    def copy (c : NameComp) : Pair NameComp NameComp := Pair.pair c c
}

/// A hierarchical name. `anonymous` is the empty name (the binder name of an
/// unwritten `_`).
pub type Name {
    name_anonymous,
    name_str (prefix : Name) (s : String),
    name_num (prefix : Name) (n : U64),
}

/// A name is an immutable tree of `String`/`U64` leaves, so a duplicate is the
/// same tree. Hand-written because the derive cannot handle the recursive
/// field (see `init/src/meta.mo`'s `Copy Expr`).
pub instance Copy Name {
    def copy (n : Name) : Pair Name Name := Pair.pair n n
}

// ─── Construction ────────────────────────────────────────────────────

pub def Name.anonymous : Name := name_anonymous

/// One string component over `anonymous`: the ordinary unqualified name.
pub def Name.str (s : String) : Name := name_str name_anonymous s

/// One numeric component over `anonymous`.
pub def Name.num (n : U64) : Name := name_num name_anonymous n

/// Append a string component to an existing name.
pub def Name.add_str (n : Name) (s : String) : Name := name_str n s

/// Append a numeric component to an existing name.
pub def Name.add_num (n : Name) (d : U64) : Name := name_num n d

/// `n ++ ".s"` where the appended piece is itself dotted -- the shape
/// declaration names use (`Name.add_suffix (Name.str "Lean") "Expr.app"` is
/// `Lean.Expr.app`). An empty suffix is a no-op, which is what makes
/// `Name.add_suffix n ""` safe.
///
/// The parts are appended OUTERMOST-FIRST and each becomes a new `name_str`
/// over the accumulated prefix, so the fold is left-to-right: `["Expr", "app"]`
/// over `Lean` is `((Lean.Expr).app)`. Walking the parts in reverse would build
/// `Lean.app.Expr`.
pub def Name.add_suffix (n : Name) (suffix : String) : Name :=
    Name.add_suffix_go n (String.split suffix ".") 0i64

#[terminating]
def Name.add_suffix_go (n : Name) (parts : List String) (i : I64) : Name :=
    match List.get i parts {
        Option.none => n,
        Option.some head => Name.add_suffix_go (name_str n head) parts (I64.add i 1i64),
    }

pub def Name.is_anonymous (n : Name) : Bool :=
    match n {
        name_anonymous => true,
        _ => false,
    }

/// The last component, as a string (`some "app"` for `Lean.Expr.app`, and
/// `some "0"` for `_private.f.0`). `none` for `anonymous`.
pub def Name.last (n : Name) : Option String :=
    match n {
        name_anonymous => Option.none,
        name_str _ s => Option.some s,
        name_num _ d => Option.some (U64.to_string d),
    }

/// The prefix of the last component, `none` for `anonymous`.
pub def Name.prefix (n : Name) : Option Name :=
    match n {
        name_anonymous => Option.none,
        name_str p _ => Option.some p,
        name_num p _ => Option.some p,
    }

// ─── Components ──────────────────────────────────────────────────────

/// The components of `n`, ROOT FIRST. Accumulates reversed and reverses once,
/// the same shape `parsec`'s `many0` uses and for the same stack reason.
/// The components, ROOT FIRST.
///
/// `components_rev` walks from the OUTERMOST component inward, consing each to
/// the front -- so its accumulator is already root-first. (An earlier version
/// passed this through `List.reverse` anyway, which put the components
/// leaf-first: `Nat.zero` encoded as `zero.Nat`. That also silently inverted
/// `Name.compare`, whose documented order is root-inward, so two names could
/// compare the wrong way round entirely.)
pub def Name.components (n : Name) : List NameComp :=
    Name.components_rev n List.empty

#[terminating]
def Name.components_rev (n : Name) (acc : List NameComp) : List NameComp :=
    match n {
        name_anonymous => acc,
        name_str p s => Name.components_rev p (List.cons (comp_str s) acc),
        name_num p d => Name.components_rev p (List.cons (comp_num d) acc),
    }

/// Compare an unqualified name against a plain string -- the shape a universe
/// parameter arrives in (`level_param "u"`), where the parameter was recorded
/// as a `Name` by the declaration and as a string by the level.
pub def Name.beq_str (s : String) (n : Name) : Bool :=
    match n {
        name_anonymous => String.is_empty s,
        name_str prefix str =>
            match prefix {
                name_anonymous => String.beq str s,
                _ => false,
            },
        name_num _ _ => false,
    }

// ─── Equality and ordering ───────────────────────────────────────────

pub def Name.beq (a b : Name) : Bool :=
    Ordering.is_eq (Name.compare a b)

pub def Name.compare (a b : Name) : Ordering :=
    Name.compare_comps (Name.components a) (Name.components b)

/// Component-wise comparison from the ROOT inward. Recursion is on `arest` and
/// `brest`, but the case that reaches it is a nested `match`, so the checker
/// wants the annotation.
#[partial]
def Name.compare_comps (a : List NameComp) (b : List NameComp) : Ordering :=
    match a {
        List.empty =>
            match b {
                List.empty => ordering_eq,
                _ => ordering_lt,
            },
        List.cons ac arest =>
            match b {
                List.empty => ordering_gt,
                List.cons bc brest =>
                    match NameComp.compare ac bc {
                        ordering_eq => Name.compare_comps arest brest,
                        ordering_lt => ordering_lt,
                        ordering_gt => ordering_gt,
                    },
            },
    }

/// Component order: `num` below `str` (Lean's rule), then the components'
/// own order.
pub def NameComp.compare (a : NameComp) (b : NameComp) : Ordering :=
    match a {
        comp_str sa =>
            match b {
                comp_str sb =>
                    if String.beq sa sb
                    then ordering_eq
                    else if String.lt sa sb
                    then ordering_lt
                    else ordering_gt,
                comp_num _ => ordering_gt,
            },
        comp_num da =>
            match b {
                comp_num db =>
                    if U64.beq da db
                    then ordering_eq
                    else if U64.lt da db
                    then ordering_lt
                    else ordering_gt,
                comp_str _ => ordering_lt,
            },
    }

// ─── Rendering ───────────────────────────────────────────────────────

/// Human/Lean-style rendering: components joined by `.`, with an `anonymous`
/// root contributing nothing. `num` components print as digits. This is what
/// a diagnostic shows, and it is deliberately NOT `Name.encode` (which needs
/// escapes because it must round-trip).
pub def Name.to_string (n : Name) : String :=
    Name.to_string_comps (Name.components n)

#[terminating]
def Name.to_string_comps (cs : List NameComp) : String :=
    match cs {
        List.empty => "",
        List.cons first rest => Name.to_string_tail (NameComp.to_string first) rest,
    }

#[terminating]
def Name.to_string_tail (acc : String) (cs : List NameComp) : String :=
    match cs {
        List.empty => acc,
        List.cons c rest => Name.to_string_tail (String.concat acc (String.concat "." (NameComp.to_string c))) rest,
    }

pub def NameComp.to_string (c : NameComp) : String :=
    match c {
        comp_str s => s,
        comp_num d => U64.to_string d,
    }

// ─── Codec encoding ──────────────────────────────────────────────────

/// The codec's atom spelling: components joined by `.`, `\` escaping `\` and
/// `.`, and a component starting with `#` escaped as `\#` so it cannot be read
/// back as a numeric component. A numeric component is written `#<digits>`.
///
/// Round-trips through `Name.decode`: `Name.decode (Name.encode n)` is `n` for
/// every name, which is the property the golden corpus tests.
pub def Name.encode (n : Name) : String :=
    Name.encode_comps (Name.components n)

#[terminating]
def Name.encode_comps (cs : List NameComp) : String :=
    match cs {
        List.empty => "",
        List.cons first rest => Name.encode_tail (NameComp.encode first) rest,
    }

#[terminating]
def Name.encode_tail (acc : String) (cs : List NameComp) : String :=
    match cs {
        List.empty => acc,
        List.cons c rest => Name.encode_tail (String.concat acc (String.concat "." (NameComp.encode c))) rest,
    }

pub def NameComp.encode (c : NameComp) : String :=
    match c {
        comp_str s => Name.encode_str s,
        comp_num d => String.concat "#" (U64.to_string d),
    }

/// Escape one string component. A leading `#` is escaped so the reader does
/// not mistake the component for a numeric one.
def Name.encode_str (s : String) : String :=
    Name.encode_str_go s 0i64 true ""

#[terminating]
def Name.encode_str_go (s : String) (i : I64) (at_start : Bool) (acc : String) : String :=
    match String.get s i {
        Option.none => acc,
        Option.some b =>
            let piece : String := Name.encode_byte b at_start in
            Name.encode_str_go s (I64.add i 1i64) false (String.concat acc piece),
    }

/// The escaped spelling of one byte, given whether it is the component's first.
def Name.encode_byte (b : U8) (at_start : Bool) : String :=
    if U8.beq b 92u8 then "\\\\"
    else if U8.beq b 46u8 then "\\."
    else if U8.beq b 35u8 then
        match at_start {
            true => "\\#",
            false => "#",
        }
    else String.from_list (List.cons b List.empty)

/// Read back a `Name.encode` spelling. Total: a malformed spelling yields
/// whatever prefix parsed (`anonymous` for an empty atom), never an error --
/// the codec's grammar is where malformedness is reported.
pub def Name.decode (s : String) : Name :=
    Name.decode_parts (String.split s ".") Name.anonymous

#[terminating]
def Name.decode_parts (parts : List String) (acc : Name) : Name :=
    match parts {
        List.empty => acc,
        List.cons head rest => Name.decode_parts rest (Name.decode_comp (Name.unescape head) acc),
    }

/// One component: `#<digits>` is numeric, anything else is a string. An empty
/// component stays a string, because `Name.encode` never produces one (a
/// `comp_str ""` would encode as the empty atom) -- so the reader must not
/// invent a drop.
def Name.decode_comp (part : String) (acc : Name) : Name :=
    match String.get part 0 {
        Option.some b =>
            if U8.beq b 35u8
            then name_num acc (Name.parse_u64 (String.drop 1 part))
            else name_str acc part,
        Option.none => name_str acc part,
    }

/// Accumulate the decimal digits of `s` into a `U64`; a non-digit stops the
/// walk. Bounded at 2^63 so the multiply cannot overflow silently on a
/// malformed atom.
def Name.parse_u64 (s : String) : U64 :=
    Name.parse_u64_go s 0i64 0u64

#[terminating]
def Name.parse_u64_go (s : String) (i : I64) (acc : U64) : U64 :=
    match String.get s i {
        Option.none => acc,
        Option.some b =>
            let digit : I64 := I64.sub (U8.to_i64 b) 48i64 in
            if I64.lt digit 0i64 then acc
            else if I64.gt digit 9i64 then acc
            else if U64.gt acc 922337203685477580u64 then acc
            else Name.parse_u64_go s (I64.add i 1i64) (U64.add (U64.mul acc 10u64) (I64.to_u64 digit)),
    }

/// Undo `Name.encode_str`'s escaping.
def Name.unescape (s : String) : String :=
    Name.unescape_go s 0i64 ""

#[terminating]
def Name.unescape_go (s : String) (i : I64) (acc : String) : String :=
    match String.get s i {
        Option.none => acc,
        Option.some b =>
            let piece : String := String.from_list (List.cons b List.empty) in
            if String.beq piece "\\"
            then Name.unescape_escape s (I64.add i 1i64) acc
            else Name.unescape_go s (I64.add i 1i64) (String.concat acc piece),
    }

/// Consume the byte after a backslash literally.
#[terminating]
def Name.unescape_escape (s : String) (i : I64) (acc : String) : String :=
    match String.get s i {
        Option.none => acc,
        Option.some b =>
            Name.unescape_go s (I64.add i 1i64) (String.concat acc (String.from_list (List.cons b List.empty))),
    }
