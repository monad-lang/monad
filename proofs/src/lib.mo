// The ambient re-export hub for proofs/ (bare `proofs` resolves to this
// file, mirroring init/lib.mo and std/lib.mo).
//
// Deliberately EMPTY for now, and the reason is worth keeping: every
// candidate export so far lives in `src/checker/`, and `src/checker/`
// imports the compiler itself. Re-exporting any of it here would mean a
// `use lib` in a mathematical proof file pulled the whole 179-file
// `lang` closure in with it -- turning the cheap half of this mote into
// the expensive half.
//
// The cubical primitives' declarations moved to the prelude
// (`with Cubical { ... }` in init/src/prelude.mo). The HoTT type formers
// (`Path`/`isContr`/`fiber`/`isEquiv`/`Equiv`) live in `init/src/equiv.mo`
// and are reached as `init::equiv`; they are NOT re-exported here, because
// `init`'s `Path` and `std::path`'s would collide. The mathematical proof
// modules (`paths`, `nat`, `list`, `vec` follow) get re-exported here as
// they land.

pub use lib::paths {*}
pub use lib::dependent {*}
pub use lib::contract {*}
pub use lib::bool {*}
pub use lib::nat {*}
pub use lib::list {*}
pub use lib::vec {*}
pub use lib::univalence {*}
pub use lib::lawful {*}
// Pins on `Nat`'s definitional equations. Pure and `init`-only, like the rest
// of this half; ISSUE-19's regression gate (see the file's header).
pub use lib::nat_reduction_props {*}
// The linear-logic connectives and the laws the checker can prove about
// them. Pure and `init`-only like the rest of this half, so it costs nothing
// on the cheap side of the mote's split (see this file's header).
pub use lib::linear {*}
