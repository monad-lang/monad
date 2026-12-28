// The ISA mote root: bare `use isa` resolves here.
//
// A0 surface: the pure word model. The differential tests live in
// `src/word_tests.mo`, deliberately NOT re-exported here -- a `#[test]`
// inside a hub-re-exported file is undiscoverable (AGENTS.md).
pub use lib::word {
    nat_to_word, word_to_nat, word_replicate,
    word_beq, word_lt,
    word_add, word_sub, word_neg,
    word_and, word_or, word_xor, word_not,
    word_shl, word_shr, word_sar,
}
