/// The level macros format through `fmt!` and respect the minimum level.
use log::macros {trace, debug, info, warn, error}
use log::level {LogLevel}
use log::logger {Logger, Logger.with_sink}
use std::ref {Ref, Ref.new, Ref.get, Ref.set}
use std::list {List.any}

/// A logger whose lines collect in `r`, newest first.
def capture (r : Ref (List String)) (min : LogLevel) : Logger :=
    Logger.with_sink min (fn (line : String) => do {
        let seen <- Ref.get r;
        Ref.set r (List.cons line seen)
    })

def has (lines : List String) (needle : String) : Bool :=
    List.any (fn (l : String) => String.contains l needle) lines

#[test]
def test_macros_format_their_template : IO Bool := do {
    let r <- Ref.new List.empty;
    // One `Logger` serves five macro calls. A logger holds a `List` and a
    // closure, so it is not `Copy`; `Shared` is the documented way to hand
    // one affine value to several calls.
    let sh := (capture r LogLevel.trace);
    let n : I64 := 7;
    let who : String := "weaver";
    trace! (sh) "t {n}";
    debug! (sh) "d {who}";
    info! (sh) "built {n} files";
    warn! (sh) "w {n:>3}";
    error! (sh) "e {{x}}";
    let lines <- Ref.get r;
    // Seven reads of one affine list: one `Shared` handle serves them all.
    let sh := lines;
    IO.pure (List.length (sh) == 5
        && has (sh) "TRACE t 7"
        && has (sh) "DEBUG d weaver"
        && has (sh) "INFO built 7 files"
        && has (sh) "WARN w   7"
        && has (sh) "ERROR e {x}")
}

#[test]
def test_macros_respect_the_minimum : IO Bool := do {
    let r <- Ref.new List.empty;
    let sh := (capture r LogLevel.warn);
    let n : I64 := 1;
    debug! (sh) "dropped {n}";
    info! (sh) "dropped {n}";
    warn! (sh) "kept {n}";
    let lines <- Ref.get r;
    let shl := lines;
    IO.pure (List.length (shl) == 1 && has (shl) "WARN kept 1")
}
