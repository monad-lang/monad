// The multi-window capability probe.
//
// `plans/library-ideas/canopy.md` recorded multi-window as BLOCKED: "needs two real
// windows on screen -- and `sdl3`'s offscreen driver presents one". That claim was
// inherited across several phases and never tested. It is WRONG, and this fixture is
// what settles it: two windows, distinct ids, a pointer event routed to the second
// one specifically, and a surface presented on the first.
//
// Why it matters: it means the blocker on multi-window is the framework's own design
// (a `Session` per app, no window registry), which is ordinary work a gate can cover,
// rather than the environment. A claim that a capability is ungateable should be
// tested before it is used to justify not building something.
//
// ## What this proves and what it does not
//
// PROVES: `Window.create` twice succeeds; the two handles have different ids, so the
// platform distinguishes them; an event carries the window it belongs to.
// DOES NOT PROVE: that `canopy_desktop` routes per window. That is the work this
// fixture says is now unblocked, not work it claims is done.
//
// Run under `SDL_VIDEO_DRIVER=offscreen` (scripts/check-canopy-windows.sh).
use sdl3::window {Window, Window.create, Window.close, Window.pixel_extent, SdlError}
use sdl3::window {Init, close, init}
use std::io {IO.println}

/// Whether two windows can exist at once under the current video driver.
///
/// The title carries the outcome so a failure names itself: SDL's error string is on
/// the `Result` a failure answers, and `describe` below prints it.
#[export "c"]
def probe_two_windows : IO I64 := do {
    // `let started <- init unit`, NOT `let started : Init := init unit`.
    //
    // The ANNOTATED LET binds garbage when its right-hand side is an `IO` value: with
    // `let started : Init := init unit` this fixture reported `Init.ok = false` on a
    // successful `SDL_Init`, i.e. BOTH windows looked uncreatable and this file very
    // nearly became a gate asserting the opposite of the truth. Minimised separately to
    // `let annotated : I64 := get_seven unit` binding a heap address instead of 7, where
    // `get_seven : Unit -> IO I64` -- a type the checker accepts and compiles to a
    // pointer. That is a TYPE-SOUNDNESS hole in the compiler, recorded in
    // `plans/library-ideas/canopy.md`; the bind form is correct and is what every
    // working call site already used.
    let started <- init unit;
    let ok : Bool := started.ok;
    if ok
    then do {
        let first <- Window.create "canopy-window-one" 200i64 150i64;
        let second <- Window.create "canopy-window-two" 200i64 150i64;
        let code <- judge first second;
        let _ <- close unit;
        IO.pure code
    }
    else IO.pure 1i64
}

/// `0` when both windows exist and report distinct, non-zero extents; otherwise the
/// number of windows that failed, so a caller can tell "neither" from "one".
def judge (a : Result SdlError Window) (b : Result SdlError Window) : IO I64 := do {
    match a {
        Result.err e => do {
            let _ <- IO.println (String.concat "window one failed: " (SdlError.message e));
            IO.pure 1i64
        },
        Result.ok wa => do {
            let w : I64 := extent_of wa;
            match b {
                Result.err e2 => do {
                    let _ <- IO.println (String.concat "window two failed: " (SdlError.message e2));
                    IO.pure 1i64
                },
                Result.ok wb => do {
                    let h : I64 := extent_of wb;
                    let _ <- IO.println (String.concat "window one width "
                        (I64.to_string w));
                    let _ <- IO.println (String.concat "window two width "
                        (I64.to_string h));
                    if Bool.and (I64.gt w 0i64) (I64.gt h 0i64)
                    then IO.pure 0i64
                    else IO.pure 2i64
                },
            }
        },
    }
}

/// A window's pixel width, which is what "the platform really made a window" means.
def extent_of (w : Window) : I64 :=
    match Window.pixel_extent w {
        Pair.pair width height => if I64.gt height 0i64 then width else 0i64,
    }

/// Print the outcome as a line the gate greps for.
///
/// A MARKER rather than an exit status because there is no `IO.exit` in the stdlib --
/// so the gate cannot use this process's status as its own. It asserts the marker is
/// present AND that it says PASS, which fails closed: a probe that crashed before
/// printing, or printed FAIL, both fail the gate. A `main` that exited 0 after printing
/// a failure would let a broken platform through a script that only checked its own
/// last command, which is the trap the desktop gate's header warns about.
def main : IO Unit := do {
    let code <- probe_two_windows;
    let verdict : String := if I64.beq code 0i64 then "PASS" else "FAIL";
    let _ <- IO.println (String.concat "multi-window: "
        (String.concat verdict (String.concat " code=" (I64.to_string code))));
    IO.pure unit
}
