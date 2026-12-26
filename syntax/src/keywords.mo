/// Monad's reserved words, and the membership test over them.
///
/// This is the single source of truth for the keyword list. Both the lexer
/// (`syntax/src/lexer.mo`) and the parser (`lang/src/parser.mo`) import from
/// here.

/// `pub`/`priv` are included because `vis_parser` treats both as real keywords
/// elsewhere (`tag "pub"`/`tag "priv"` before a `def`/`type`/`class`/.../
/// declaration). Without them, the general `identifier` parser accepts them
/// as ordinary identifiers, and a preceding expression with nothing to
/// naturally stop it swallows the NEXT declaration's own leading `pub`/`priv`
/// as a bogus extra argument.
///
/// `as` is NOT included despite having the identical `tag "as"` shape
/// (`use X as Y` renames) — unlike `pub`/`priv`, `as` is also used pervasively
/// as an ordinary bound variable name throughout this corpus, so reserving it
/// globally breaks far more than it fixes.
pub def kw_list : List String :=
    ["def", "let", "in", "use", "open", "class", "struct", "instance",
        "type", "fn", "match", "if", "then", "else", "infix",
        "do", "return", "for", "quote", "with", "defmacro",
        "pub", "priv"]

/// Is this identifier one of the words above?
/// Structural termination: recurses on the tail of the list.
pub def is_keyword (s : String) : Bool :=
    kw_member s kw_list

def kw_member (s : String) (kws : List String) : Bool :=
    match kws {
        List.cons kw rest => if String.beq kw s then true else kw_member s rest,
        List.empty => false
    }
