// The differential probe: `canopy_shape` must DISAGREE with `canopy_text`.
//
// `scripts/check-canopy-shape.sh`'s step 3. The shaping suite next door pins
// HarfBuzz's numbers, but a suite can pass while a binding is wrong in a way that
// happens to match its own goldens -- and, more to the point, a suite cannot prove
// the mote is doing anything `canopy_text` could not already do. This can: it
// shapes each string through BOTH shapers and asserts the results DIFFER.
//
// The differences it asserts are the four things HarfBuzz has and
// `canopy_text` does not:
//
//   * `"fi"`      -> 1 glyph through HarfBuzz, 2 through `canopy_text` (a `GSUB`
//                    ligature).
//   * `"ffl"`     -> 1 against 3.
//   * `"سلام"`    -> 3 against 4 (Arabic joining + the lam-alef ligature).
//   * `"AVATAR"`  -> the same COUNT but a different total WIDTH: HarfBuzz reads
//                    `GPOS` kerning, `canopy_text` reads only a legacy format-0
//                    `kern` table.
//
// It prints one verdict line and `exit`s through the marker rather than a status,
// because there is no `IO.exit` in the stdlib: the script greps for
// `canopy-shape: PASS`, so a crash before the line and a printed FAIL both fail
// closed. That is `check-canopy-windows.sh`'s lesson, recorded in its own header
// after its first version printed "ok" over a probe that had printed FAIL.
//
// Built and run by the gate; not a `monad test` file, because it needs BOTH motes
// at once and a `#[test]` file that imports both would still be one shaper's suite
// claiming the other's results.
use std::io {IO.println}
// `canopy_text` and `canopy_shape` BOTH export `Shaped`/`Glyph`, and
// `{name as alias}` is not a form the loader supports -- so this file imports only
// `canopy_shape`'s entry point by name and reaches `canopy_text` through its mote
// path (`CanopyText.shape`), which the compiler resolves because the mote is a
// declared dependency. That is the one qualified form that works, and it is used
// HERE rather than in the mote because a name collision is this file's problem.
use canopy_text {Font, Font.parse, Bytes, Bytes.of_list}
// `Shaped`, `shape` and its accessors are `canopy_text`'s; `canopy_shape` re-uses
// the type rather than redefining it, which is this mote's whole seam.
use canopy_text {Shaped, Shaped.glyphs, Shaped.width, shape}
use canopy_shape {Direction, Face, load, shape_run}
use canopy_shape::fixtures::free_serif {fixture}

// ═══ the two shapers, normalised to (glyph count, width) ═══

/// A run's shape as the pair this probe compares.
pub struct Run {
    n : I64,
    width : F64,
}

pub def Run.n (r : Run) : I64 := r.n

pub def Run.width (r : Run) : F64 := r.width

/// `canopy_text`'s answer: one glyph per code point, unkerned by `GPOS`.
///
/// Bound through `text_run` rather than projecting off the call: a projection on a
/// CALL result (`(shape ...).width`) is an infix `.` the host's lowering has no
/// entry for, which `canopy_text::shape_width`'s own note records.
def via_text (f : Font) (text : String) : Run :=
    let sh : Shaped := shape f text 16.0 in
    text_run sh

/// HarfBuzz's answer.
def via_hb (face : Face) (text : String) (d : Direction) : IO (Option Run) := do {
    let got <- shape_run face text 16.0 d;
    match got {
        Result.err _ => IO.pure Option.none,
        Result.ok sh => IO.pure (Option.some (text_run sh)),
    }
}

/// A `canopy_text::Shaped` as the compared pair. Its own def because a bare
/// struct literal in an argument position is the shape both hosts mis-lower.
def text_run (sh : Shaped) : Run :=
    let made : Run :=
        { n := List.length (Shaped.glyphs sh), width := Shaped.width sh } in
    made

// ═══ the assertions ═══

/// One row of the report: both shapers' counts and widths, so a failure names the
/// shaper that was wrong rather than only that they differed.
def show (label : String) (text : String) (t : Run) (h : Run) : IO Unit :=
    IO.println (String.concat label
        (String.concat ": canopy_text " (String.concat (I64.to_string t.n)
            (String.concat " glyphs / " (String.concat (F64.to_string t.width)
                (String.concat " px, harfbuzz " (String.concat (I64.to_string h.n)
                    (String.concat " glyphs / "
                        (String.concat (F64.to_string h.width) " px")))))))))

/// The whole probe, in one def so the `do` block stays flat.
def run (u : Unit) : IO Unit := do {
    // `fixture` is a `List U8` used twice, so it travels as a `Shared` view: the
    // affine rule refuses a bare list read at two sites.
    let sh : Shared (List U8) := Shared.of fixture;
    let font : Font := Font.parse (Bytes.of_list (Shared.get sh));
    let got <- load (Shared.get sh);
    match got {
        Option.none => IO.println "canopy-shape: FAIL the fixture font would not load",
        Option.some face => compare_all font face,
    }
}

/// All four comparisons; the verdict is the AND of them.
def compare_all (font : Font) (face : Face) : IO Unit := do {
    let t_fi : Run := via_text font "fi";
    let t_ffl : Run := via_text font "ffl";
    let t_salam : Run := via_text font "سلام";
    let t_avatar : Run := via_text font "AVATAR";
    let h_fi <- via_hb face "fi" Direction.ltr;
    let h_ffl <- via_hb face "ffl" Direction.ltr;
    let h_salam <- via_hb face "سلام" Direction.rtl;
    let h_avatar <- via_hb face "AVATAR" Direction.ltr;
    check t_fi t_ffl t_salam t_avatar h_fi h_ffl h_salam h_avatar
}

/// The verdict: unwrap the four `Option`s, naming the first that failed to shape.
///
/// A four-deep nested `match` with each arm a `println` is ugly, and it is the
/// shape that WORKS: `Option.unwrap`-style helpers do not exist for a `Run`, and
/// an arm that is a multi-statement `do` block is a parse error inside a `do`
/// caller (its diagnostic points at the enclosing `do`, several lines up). One
/// expression per arm is the rule.
def check (t_fi : Run) (t_ffl : Run) (t_salam : Run) (t_avatar : Run)
    (h_fi : Option Run) (h_ffl : Option Run) (h_salam : Option Run)
    (h_avatar : Option Run) : IO Unit :=
    match h_fi {
        Option.none => IO.println "canopy-shape: FAIL harfbuzz could not shape 'fi'",
        Option.some fi => check_ffl t_fi t_ffl t_salam t_avatar fi h_ffl h_salam h_avatar,
    }

def check_ffl (t_fi : Run) (t_ffl : Run) (t_salam : Run) (t_avatar : Run)
    (h_fi : Run) (h_ffl : Option Run) (h_salam : Option Run)
    (h_avatar : Option Run) : IO Unit :=
    match h_ffl {
        Option.none => IO.println "canopy-shape: FAIL harfbuzz could not shape 'ffl'",
        Option.some ffl => check_salam t_fi t_ffl t_salam t_avatar h_fi ffl h_salam h_avatar,
    }

def check_salam (t_fi : Run) (t_ffl : Run) (t_salam : Run) (t_avatar : Run)
    (h_fi : Run) (h_ffl : Run) (h_salam : Option Run)
    (h_avatar : Option Run) : IO Unit :=
    match h_salam {
        Option.none => IO.println "canopy-shape: FAIL harfbuzz could not shape 'salam'",
        Option.some salam => check_avatar t_fi t_ffl t_salam t_avatar h_fi h_ffl salam h_avatar,
    }

def check_avatar (t_fi : Run) (t_ffl : Run) (t_salam : Run) (t_avatar : Run)
    (h_fi : Run) (h_ffl : Run) (h_salam : Run)
    (h_avatar : Option Run) : IO Unit :=
    match h_avatar {
        Option.none => IO.println "canopy-shape: FAIL harfbuzz could not shape 'AVATAR'",
        Option.some avatar => verdict t_fi t_ffl t_salam t_avatar h_fi h_ffl h_salam avatar,
    }

/// Print the two shapers' answers for every row and then the verdict.
def verdict (t_fi : Run) (t_ffl : Run) (t_salam : Run) (t_avatar : Run)
    (h_fi : Run) (h_ffl : Run) (h_salam : Run) (h_avatar : Run) : IO Unit := do {
    show "fi" "fi" t_fi h_fi;
    show "ffl" "ffl" t_ffl h_ffl;
    show "salam" "سلام" t_salam h_salam;
    show "AVATAR" "AVATAR" t_avatar h_avatar;
    if all_differ t_fi t_ffl t_salam t_avatar h_fi h_ffl h_salam h_avatar
    then IO.println "canopy-shape: PASS -- harfbuzz ligates, joins and kerns where canopy_text does not"
    else IO.println "canopy-shape: FAIL -- the two shapers agreed where they had to differ"
}

/// Whether every row differs. `fi`/`ffl`/`salam` differ in COUNT (the ligature and
/// the joins); `AVATAR` differs in WIDTH only, because kerning changes the pen
/// positions without changing how many glyphs there are -- asserting a count
/// difference there would be wrong and would make this probe pass for the wrong
/// reason.
def all_differ (t_fi : Run) (t_ffl : Run) (t_salam : Run) (t_avatar : Run)
    (h_fi : Run) (h_ffl : Run) (h_salam : Run) (h_avatar : Run) : Bool :=
    Bool.and (count_differs t_fi h_fi)
        (Bool.and (count_differs t_ffl h_ffl)
            (Bool.and (count_differs t_salam h_salam)
                (width_differs t_avatar h_avatar)))

/// `canopy_text` said more glyphs than HarfBuzz did -- the direction a LIGATURE
/// implies. A shaper that returned more would be adding glyphs, which is a
/// different (and wrong) claim.
def count_differs (t : Run) (h : Run) : Bool := I64.lt h.n t.n

/// The widths are not equal. `F64.beq` is the only float comparison `init`
/// exports, so "differ" is its negation spelled as two comparisons -- there is no
/// `Bool.beq` function, only a `BEq Bool` instance.
def width_differs (t : Run) (h : Run) : Bool :=
    Bool.or (F64.gt h.width t.width) (F64.gt t.width h.width)

def main (u : Unit) : IO Unit := run unit
