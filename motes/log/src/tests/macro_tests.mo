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
    let sh := Shared.of (capture r LogLevel.trace);
    let n : I64 := 7;
    let who : String := "weaver";
    trace! (Shared.get sh) "t {n}";
    debug! (Shared.get sh) "d {who}";
    info! (Shared.get sh) "built {n} files";
    warn! (Shared.get sh) "w {n:>3}";
    error! (Shared.get sh) "e {{x}}";
    let lines <- Ref.get r;
    // Seven reads of one affine list: one `Shared` handle serves them all.
    let sh := Shared.of lines;
    IO.pure (List.length (Shared.get sh) == 5
        && has (Shared.get sh) "TRACE t 7"
        && has (Shared.get sh) "DEBUG d weaver"
        && has (Shared.get sh) "INFO built 7 files"
        && has (Shared.get sh) "WARN w   7"
        && has (Shared.get sh) "ERROR e {x}")
}

#[test]
def test_macros_respect_the_minimum : IO Bool := do {
    let r <- Ref.new List.empty;
    let sh := Shared.of (capture r LogLevel.warn);
    let n : I64 := 1;
    debug! (Shared.get sh) "dropped {n}";
    info! (Shared.get sh) "dropped {n}";
    warn! (Shared.get sh) "kept {n}";
    let lines <- Ref.get r;
    let shl := Shared.of lines;
    IO.pure (List.length (Shared.get shl) == 1 && has (Shared.get shl) "WARN kept 1")
}
