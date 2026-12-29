// dl / call -- the TYPED call bridges: calling through a `Sym A`.
//
// ─── Two decisions this file records, both forced by measurement ─────────
//
// 1. `Sym.call*`, NOT `Dl.call*` (which is what `pure-libdl.md` sketched).
//    `std::dl` already declares `Dl.call0_i`/`Dl.call1_i`/... as the raw,
//    `DlSym`-taking bridges. Monad has no overloading: two defs with one dotted
//    name in one program scope are the SAME declaration, so a typed
//    `Dl.call1_i` here shadows the imported raw one and every delegation reads as
//    direct self-recursion to the termination checker ("Recursive call:
//    (Dl.call1_i (Sym.raw_of ...))", with the argument reported as equal to the
//    parameter). `use` renaming (`as`) is not supported either. Naming the typed
//    surface after the TYPE it takes -- a `Sym` knows how it is called -- keeps
//    both names and reads better at a call site.
//
// 2. `Sym A` BY VALUE, threaded through the result -- NOT `Shared (Sym A)`.
//    This is `pure-libdl.md` Open question 1 ("Should `Dl.call*` take `Shared`
//    for the symbol?"), and the answer is a measured NO:
//
//      pub type Tag A { tag (v : I64) }
//      def wants_i64 (t : Shared (Tag I64)) : I64 := 0
//      def misuse (t : Tag String) : I64 := wants_i64 (Shared.of t)   // ACCEPTED
//
//    `Shared.of` does not propagate its argument's type into the `Shared A` it
//    builds: the `A` is left to inference, so it unifies with whatever the
//    parameter wants and the phantom is silently erased. An explicit annotation
//    does not help (`let s : Shared (Tag I64) := Shared.of t` is likewise
//    accepted), so this is a property of `Shared.of`, not of inference at one use
//    site. Taking `Shared (Sym A)` would therefore have made EVERY misuse row the
//    plan lists compile -- the opposite of the point.
//
//    By value, the phantom is enforced (measured: a `Sym (String -> I64)` where
//    `Sym (I64 -> I64)` is wanted is `type mismatch`). The cost is real and is
//    paid deliberately: a symbol is consumed per call, so a bridge RETURNS it and
//    the caller threads it. `Pair` is the threading shape -- `Shared` was an
//    attempt to avoid it, and it does not work.
//
// WHAT THIS BUYS AT A CALL SITE: a vtable's slots are looked up once and called
// in a fixed order, so threading is one extra `Pair.pair`/`Pair` destructure per
// call and the type checker then proves the slot's shape at every use.
use std::dl {Dl.call0_i, Dl.call0_s, Dl.call0_v, Dl.call1_i, Dl.call1_s, Dl.call1_v, Dl.call1_sv, Dl.call2_ii}
#[cfg {feature := "std/call2si"}]
use std::dl {Dl.call2_si}
use lib::sym {Sym, Sym.raw_of}

/// `I64` out, no argument. Returns the symbol so the caller can call again.
pub def Sym.call0_i (f : Sym (Unit -> I64)) : IO (Pair I64 (Sym (Unit -> I64))) := do {
    let v <- Dl.call0_i (Sym.raw_of f);
    IO.pure (Pair.pair v f)
}

/// `char*` out (FOREIGN-owned; copy it with `CString.read`), no argument.
pub def Sym.call0_s (f : Sym (Unit -> Ptr)) : IO (Pair Ptr (Sym (Unit -> Ptr))) := do {
    let p <- Dl.call0_s (Sym.raw_of f);
    IO.pure (Pair.pair p f)
}

/// `Unit` out, no argument.
pub def Sym.call0_v (f : Sym (Unit -> Unit)) : IO (Sym (Unit -> Unit)) := do {
    let _ <- Dl.call0_v (Sym.raw_of f);
    IO.pure f
}

/// `I64 -> I64`.
pub def Sym.call1_i (f : Sym (I64 -> I64)) (a : I64) : IO (Pair I64 (Sym (I64 -> I64))) := do {
    let v <- Dl.call1_i (Sym.raw_of f) a;
    IO.pure (Pair.pair v f)
}

/// `String -> I64`.
pub def Sym.call1_s (f : Sym (String -> I64)) (a : String) : IO (Pair I64 (Sym (String -> I64))) := do {
    let v <- Dl.call1_s (Sym.raw_of f) a;
    IO.pure (Pair.pair v f)
}

/// `I64 -> Unit`.
pub def Sym.call1_v (f : Sym (I64 -> Unit)) (a : I64) : IO (Sym (I64 -> Unit)) := do {
    let _ <- Dl.call1_v (Sym.raw_of f) a;
    IO.pure f
}

/// `String -> Unit`.
pub def Sym.call1_sv (f : Sym (String -> Unit)) (a : String) : IO (Sym (String -> Unit)) := do {
    let _ <- Dl.call1_sv (Sym.raw_of f) a;
    IO.pure f
}

/// `I64 -> I64 -> I64`: TWO `I64` arguments. Threads the symbol like the one-
/// argument bridges.
///
/// This exists because a capability slot's real shape is `alloc(bytes)` and a
/// fixture that hands the host's address to a library needs both the ADDRESS and a
/// size to cross -- one `I64` is not enough. The bridge goes through `Dl.call2_ii`,
/// the raw two-argument form, so the ABI is exercised rather than approximated by
/// currying (a curried call would pass a closure, which is the measured `qsort`
/// failure).
pub def Sym.call2_ii (f : Sym (I64 -> I64 -> I64)) (a : I64) (b : I64)
    : IO (Pair I64 (Sym (I64 -> I64 -> I64))) := do {
    let v <- Dl.call2_ii (Sym.raw_of f) a b;
    IO.pure (Pair.pair v f)
}

/// `String -> I64 -> I64`: a STRING and a word. Threads the symbol like the others.
///
/// THE ONLY BRIDGE THAT CARRIES TEXT ALONGSIDE A WORD, which is what a parser call is: the
/// text to parse and the parser cookie to parse it with. A `char*` argument is not enough
/// (the buffer may contain NULs and the callee needs the length), and two words are not
/// enough (the text has to cross). The `String` crosses through the runtime's own string
/// representation, which is why this is a bridge rather than a cast at the call site.
///
/// GATED WITH THE NATIVE IT CALLS: without the feature `Dl.call2_si` does not exist, so
/// this wrapper cannot either. A caller that wants it enables `std/call2si`.
#[cfg {feature := "std/call2si"}]
pub def Sym.call2_si (f : Sym (String -> I64 -> I64)) (a : String) (b : I64)
    : IO (Pair I64 (Sym (String -> I64 -> I64))) := do {
    let v <- Dl.call2_si (Sym.raw_of f) a b;
    IO.pure (Pair.pair v f)
}
