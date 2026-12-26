/// Monad's operator character set.
///
/// The raw characters that can form an operator. This is a fact about the
/// language's lexical grammar, shared by the lexer (which scans maximal runs
/// of these characters) and the parser (which looks up precedence).
///
/// The precedence/associativity table stays in `lang/src/parser/op_table.mo` —
/// that is grammar, not lexing.

/// The characters that can appear in an operator.
pub def op_chars : List String :=
    ["+", "&", "=", "|", "<", ">", "*", "/", "-", "!", ".", "@"]

/// Is this single-character string an operator character?
pub def is_op_char (c : String) : Bool :=
    op_char_member c op_chars

def op_char_member (c : String) (chars : List String) : Bool :=
    match chars {
        List.cons ch rest => if String.beq ch c then true else op_char_member c rest,
        List.empty => false
    }
