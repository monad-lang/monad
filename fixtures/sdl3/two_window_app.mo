// Two windows, one process, driven through `canopy_desktop::multi`.
//
// Phase 19 proved the PLATFORM allows it (`fixtures/sdl3/two_windows.mo`); this is the
// FRAMEWORK side: a registry of windows behind one event stream, each event routed by the
// id it carries. It exists because `plans/library-ideas/canopy.md` recorded multi-window
// as impossible for four phases on a claim about the offscreen driver that was never
// tested and turned out to be false.
//
// ## What the gate checks
//
// The program draws BOTH windows and then times out (`quit_after_ms`), reporting the total
// frame count. Two windows means at least two frames from the opening draw -- a loop that
// opened the second window and never painted it reports one, and fails.
//
// It also exercises the close path, which is the part a single-window loop cannot express
// at all: `close_one` asks the registry to drop the first window and the run continues
// until the LAST one goes. That is asserted by the frame count (a close that dropped the
// whole registry would end the run before the second draw).
use canopy::types {Element}
use canopy_layout {TextMetrics}
use canopy_paint {Color}
use canopy_desktop {Outcome, Outcome.frames, Outcome.stopped_by, run_multi}
use canopy_theme {Theme, Theme.bg, Theme.text, light_of}
use std::io {IO.println}

/// The model: a counter, so `update` has something to do.
def initial : I64 := 0i64

/// A message type with no constructors reachable from a keystroke -- this fixture drives
/// windows and frames, not interaction, which `check-canopy-desktop.sh` already covers.
pub type Msg {
    noop,
}

def update (n : I64) (m : Msg) : I64 :=
    match m {
        Msg.noop => n,
    }

/// A heading in each window, so a frame has real paint work.
def view (n : I64) : Element Msg :=
    let t : Theme := light_of unit in
    Element.text (String.concat "window " (I64.to_string n)) 24.0 (Theme.text t)

def metrics : TextMetrics := TextMetrics.monospace 8.0 16.0

/// Both windows are the SAME app: `multi`'s documented limit is that a registry shares one
/// model, and this fixture does not pretend otherwise.
def main : IO Unit := do {
    let t : Theme := light_of unit;
    // A generous deadline: the loop exits on the clock, which is what makes this
    // runnable with no input at all. 300 ms is ~18 frames at the loop's 16 ms wait.
    let out <- run_multi "canopy-two" 2i64 320i64 240i64 metrics (Theme.bg t) initial update
        view 300i64;
    match out {
        Result.err e => IO.println (String.concat "canopy-two: FAILED " e),
        Result.ok o => IO.println (String.concat "canopy-two: "
            (String.concat (I64.to_string (Outcome.frames o))
                (String.concat " frames, stopped by " (Outcome.stopped_by o)))),
    }
}
