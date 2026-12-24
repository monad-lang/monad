/// Tests for `lang/src/mote.mo`'s policy walk: which `[affine]`/`[termination]`
/// mode a file resolves to.
///
/// The acceptance row they carry is the bug they were written for. The walk
/// that reads a file's nearest `mote.toml` used `Path.parent` to step upward,
/// and `Path.parent` answers `none` as soon as the path has no `/` left -- so a
/// file under a TOP-LEVEL directory (`fixtures/wasm/x.mo`) stopped at
/// `fixtures` and never reached the repository root's manifest. The workspace
/// fallback was silently lost, and because the default is `error` while the
/// root manifest asks for `warn`, a file in `fixtures/` was enforced at
/// `error` while its sibling in a real mote was not. Nothing failed loudly:
/// the modes are both plausible, so only a test that compares them catches it.

use lang::mote {
    Mote.affine_mode_of_text, Mote.policy_of_path, Mote.termination_mode_of_text,
}
use lang::types {AffineMode, TerminationMode}
use std::path {Path}

/// The two `[mode]` readers, in one place. A manifest that says nothing gets
/// `error` -- the default is the strict one, which is what makes the ratchet a
/// ratchet rather than an opt-in.
#[test]
def test_a_manifest_without_a_table_is_at_error : Bool :=
    match Mote.affine_mode_of_text "version = 1\n" {
        AffineMode.affine_error =>
            match Mote.termination_mode_of_text "version = 1\n" {
                TerminationMode.termination_error => true,
                TerminationMode.termination_warn => false,
            },
        AffineMode.affine_warn => false,
    }

/// `warn` is one literal spelling. Anything else -- including a typo -- stays
/// at `error`, so a manifest cannot accidentally widen its own exemption.
#[test]
def test_only_the_literal_warn_demotes : Bool :=
    match Mote.affine_mode_of_text "[termination]\nmode = \"warn\"\n" {
        AffineMode.affine_error =>
            match Mote.affine_mode_of_text "[termination]\nmode = \"Warn\"\n" {
                AffineMode.affine_error =>
                    match Mote.affine_mode_of_text "[termination]\nmode = \"warning\"\n" {
                        AffineMode.affine_error => true,
                        AffineMode.affine_warn => false,
                    },
                AffineMode.affine_warn => false,
            },
        AffineMode.affine_warn => false,
    }

/// A file under a top-level directory must reach the workspace manifest above
/// it. The repository root declares `[affine] mode = "warn"` and no
/// `[termination]` table, so a file in `fixtures/` resolves to the pair
/// (warn, error) -- and crucially NOT to the (error, error) the broken walk
/// returned. This is the regression pin: it fails on `Path.parent`.
#[test]
def test_a_top_level_directory_reaches_the_workspace_manifest : IO Bool := do {
    let pair <- Mote.policy_of_path (Path.unsafe "fixtures/wasm/web_new_surface.mo");
    match pair {
        Pair.pair affine termination => match affine {
            AffineMode.affine_warn => match termination {
                TerminationMode.termination_error => return true,
                TerminationMode.termination_warn => return false,
            },
            AffineMode.affine_error => return false,
        },
    }
}

/// The same walk from one level DEEPER, which `Path.parent` did handle. Both
/// spellings must agree -- that equality is what makes the pin above a
/// statement about the walk rather than about one lucky depth.
#[test]
def test_the_walk_is_depth_independent : IO Bool := do {
    let deep <- Mote.policy_of_path (Path.unsafe "fixtures/wasm/web_new_surface.mo");
    let shallow <- Mote.policy_of_path (Path.unsafe "fixtures/x.mo");
    match deep {
        Pair.pair da dt => match shallow {
            Pair.pair sa st => match da {
                AffineMode.affine_warn => match sa {
                    AffineMode.affine_warn => return termination_modes_eq dt st,
                    AffineMode.affine_error => return false,
                },
                AffineMode.affine_error => match sa {
                    AffineMode.affine_error => return termination_modes_eq dt st,
                    AffineMode.affine_warn => return false,
                },
            },
        },
    }
}

/// Two `TerminationMode`s are the same mode. Spelled out because the type
/// carries no `BEq` instance of its own -- a ratchet mode is read, never
/// compared in production, so the pin owns the comparison it needs.
def termination_modes_eq (a : TerminationMode) (b : TerminationMode) : Bool :=
    match a {
        TerminationMode.termination_error => match b {
            TerminationMode.termination_error => true,
            TerminationMode.termination_warn => false,
        },
        TerminationMode.termination_warn => match b {
            TerminationMode.termination_error => false,
            TerminationMode.termination_warn => true,
        },
    }
