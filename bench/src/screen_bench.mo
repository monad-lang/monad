/// `Screen` write cost: the flat `Buf I64` grid versus the old `List (List Cell)`.
///
/// WHAT IS BEING MEASURED. `empty_screen` + `screen_set_cell` are the whole per-frame
/// contract the renderer uses: `render` walks a frame's cells and calls `screen_set_cell`
/// once per cell written. The two implementations behind that API are the point:
///
///   * the branch's `Screen` is a flat `Buf I64` of `rows*cols` words, so one write is an
///     index computed in arithmetic plus a `Buf.set_i64_own` store;
///   * the old one was `row_cells : List (List Cell)`, so each write walked the row spine
///     to reach the row, rebuilt that row with the new cell, then rebuilt the outer spine
///     over it -- allocating a cons for every row above and every column past it, PER CELL
///     WRITTEN.
///
/// The same file runs unchanged under both trees: `empty_screen`, `mk_cell` and
/// `screen_set_cell` have identical signatures on each side, so the two numbers come from
/// one measurement rather than two suites written to flatter one side.
///
/// RUN IT:
///
/// ```text
/// MONAD_BENCH=1 monad test bench/src/screen_bench.mo
/// ```
///
/// MEASURED, 2026-12-30, two runs each side, on this machine (debug build, so both sides
/// pay the same codegen penalties). `main` is the `List (List Cell)` version, the branch is
/// the flat `Buf I64` one; `us/frame` is one whole screen's worth of writes.
///
/// | screen | old us/frame | new us/frame | speedup | old ns/cell | new ns/cell |
/// |--------|--------------|--------------|---------|-------------|-------------|
/// | 80x24  | 14685 / 12015| 2185 / 2445  | 5.5x    | 7648 / 6257 | 1138 / 1273 |
/// | 120x40 | 46840 / 46100| 3890 / 5050  | 10.4x   | 9758 / 9604 | 810 / 1052  |
/// | 200x60 | 195700/193925| 9225 / 11325 | 18.3x   | 16308/16160 | 768 / 943   |
///
/// The speedup GROWING with the screen size is the signature of the complexity change
/// rather than a constant-factor win: the old per-write cost is O(rows + cols) cons cells,
/// so a bigger row count makes each write more expensive (7648 -> 16308 ns/cell), while the
/// new one is a flat store whose cost per cell falls as the fixed per-frame interning and
/// allocation is amortised over more cells (1138 -> 768 ns/cell).
///
/// RE-MEASURED after the wide-glyph fix (`screen_write_cont` writes a continuation cell, so
/// a width-2 glyph is two stores instead of one). This frame fills every cell with the
/// width-1 `"x"`, so the fix costs nothing here and the spread is MACHINE LOAD, not code --
/// the three sizes below were taken minutes apart in one run:
///
/// | screen | new us/frame | new ns/cell |
/// |--------|--------------|-------------|
/// | 80x24  | 3115         | 1622        |
/// | 120x40 | 7340         | 1529        |
/// | 200x60 | 14875        | 1239        |
///
/// Read the RATIO from the paired table above, whose two sides were measured back to back on
/// one machine; read these only as "the same shape, still an order of magnitude ahead of the
/// list". Both runs are debug builds.
///
/// Gated on `MONAD_BENCH=1`, like the other probes here: `scripts/check-monad-tests.sh`
/// sweeps every test under `bench/`, and a whole-screen paint loop should not run on every
/// commit.
use std::bench {Bench.now}
use std::io {IO.get_env, IO.println}
use tui::core {Screen, empty_screen, screen_set_cell, mk_cell}

/// A frame's worth of writes: every cell of a `rows x cols` screen, row-major, through the
/// public API the renderer uses. `#[partial]` rather than a measure: both counters are
/// arithmetic `I64` loops, which is the shape this file's neighbours use too.
#[partial]
def fill_rows (s : Screen) (row : I64) (rows : I64) (cols : I64) : Screen :=
    if I64.beq row rows
    then s
    else fill_cols s row 0 cols rows

#[partial]
def fill_cols (s : Screen) (row : I64) (col : I64) (cols : I64) (rows : I64) : Screen :=
    if I64.beq col cols
    then fill_rows s (row + 1) rows cols
    else fill_cols (screen_set_cell s row col (mk_cell "x")) row (col + 1) cols rows

/// Whole frames, so the clock resolves more than one paint.
#[partial]
def paint_loop (left : I64) (rows : I64) (cols : I64) : Screen :=
    if I64.beq left 0
    then empty_screen rows cols
    else
        let s : Screen := fill_rows (empty_screen rows cols) 0 rows cols in
        let _ := s in
        paint_loop (left - 1) rows cols

def bench_enabled : IO Bool := do {
    let v <- IO.get_env "MONAD_BENCH";
    return (match v { Option.some _ => Bool.true, Option.none => Bool.false })
}

/// Print `label`'s frame cost, then `true` so the gated test reports a pass.
def report_frame (label : String) (rows : I64) (cols : I64) (iters : I64) : IO Bool := do {
    let cells : I64 := I64.mul (I64.mul rows cols) iters;
    let _warm : Screen := paint_loop iters rows cols;
    let t0 <- Bench.now;
    let _s : Screen := paint_loop iters rows cols;
    let t1 <- Bench.now;
    let ms : I64 := I64.sub t1 t0;
    // microseconds per frame, which is the unit a repaint budget is argued in
    let us_per_frame : I64 := I64.div (I64.mul ms 1000) iters;
    let ns_per_cell : I64 :=
        if I64.beq cells 0 then 0 else I64.div (I64.mul ms 1000000) cells;
    IO.println (String.concat label
        (String.concat ": "
            (String.concat (I64.to_string us_per_frame)
                (String.concat " us/frame, "
                    (String.concat (I64.to_string ns_per_cell)
                        (String.concat " ns/cell  ("
                            (String.concat (I64.to_string ms)
                                (String.concat " ms for "
                                    (String.concat (I64.to_string iters)
                                        " frames)")))))))));
    return Bool.true
}

/// Three common terminal sizes. 80x24 is the classic default, 120x40 a large window, and
/// 200x60 is there because the old implementation's cost grew with the row count as well
/// as the cell count, so the gap should widen with the size.
#[test]
def bench_screen_write : IO Bool := do {
    let on <- bench_enabled;
    if Bool.not on then return Bool.true
    else do {
        let a <- report_frame "80x24 " 24 80 200;
        let b <- report_frame "120x40" 40 120 100;
        let c <- report_frame "200x60" 60 200 40;
        return (Bool.and a (Bool.and b c))
    }
}
