#![mote { name := "canopy_dbg7", deps := [init, std, canopy, canopy_layout, canopy_paint] }]
use canopy::types {Element}
use canopy_layout {Align, Rect, TextMetrics}
use canopy_paint {Color}
use canopy::headless {Frame, layout_frame, Frame.elements}
use std::io {IOprintln}
type ActMsg { first, second }
def metrics : TextMetrics := TextMetrics.monospace 8.0 16.0
def area : Rect := { x := 0.0, y := 0.0, width := 400.0, height := 400.0 }
def two_buttons : Element ActMsg :=
    Element.row 0.0 Align.align_start [
        Element.button (Element.text "aa" 16.0 (Color.black)) (Option.some ActMsg.first),
        Element.button (Element.text "bb" 16.0 (Color.black)) (Option.some ActMsg.second),
    ]
def kind (e : Element ActMsg) : String :=
    match e {
        Element.button l p => "B",
        Element.text v s c => "t",
        Element.row g xs => "R",
        _ => "?",
    }
def kinds (es : List (Element ActMsg)) : String :=
    match es {
        List.empty => "",
        List.cons e rest => String.concat (kind e) (kinds rest),
    }
def main (_args : List String) : IO I64 := do {
    let f : Frame ActMsg := layout_frame metrics two_buttons area;
    IO.println (String.concat "kinds=" (kinds (Frame.elements f)));
    IO.pure 0i64
}
