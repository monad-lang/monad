// Init module -- the ambient re-export hub for init/ (bare `init`
// resolves to this file, see AGENTS.md's "init vs std" section).

pub use lib::id {*}
pub use lib::io {*}
pub use lib::number {*}
pub use lib::math {*}
pub use lib::string {*}
pub use lib::list {*}
// `Copy` is re-exported alongside the rest because under Design B
// (branch `experiment/qtt-affine`) its instances are the only route to
// unrestricted use, so they must be ambient: a file that never
// declares `use init::copy` still has I64 binders, and the affine
// gate consults the file's own scope. Without this line the gate
// fail-closed every binder in every module outside init's closure
// that didn't import copy.mo by hand (measured: 0 candidates).
pub use lib::copy {*}
// `Clone` is ambient for the same reason as `Copy`: the affine
// diagnostic offers `Clone.clone` as a remedy in every file, so the
// class and its instances have to be in scope without an import.
pub use lib::clone {*}
// `Shared` is ambient like `Copy`: every file must be able to name the
// handle and its defs without an import. EXPLICIT, not a glob: shared.mo
// imports `Cell`/`View` from init::view for its own definitions, and a glob
// re-export leaks those imported type names into every file that reaches
// this hub — colliding with any other `Cell` (tui::types::Cell) and
// breaking its `{ .. }` patterns.
pub use lib::shared {Shared, Shared.of, Shared.wrap, Shared.with_view, Shared.read_with}
// `BigNat` (`init/src/bigint.mo`) is re-exported because the `Nat` fast paths
// at the end of `init/src/prelude.mo` (feature `bignat`) name it. The
// prelude's scope is `prelude.mo`'s own decls plus this hub, so a type the
// prelude names has to be reachable from here. `bigint.mo` in turn uses the
// prelude's `List`/`U64`/`Option`: the loader builds one whole-program
// scope, so the mutual visibility resolves.
pub use lib::bigint {*}

// The HoTT `Path` (`equiv.mo`) lives in this mote but is DELIBERATELY not
// re-exported: its `Path` would be ambient in every file, and `std::path`'s
// `Path` is what most of them mean. Callers reach it as `init::equiv`; only
// the cubical proofs need the HoTT one. (Measured: re-exporting it here made
// bare `Path` ambiguous in 12 files -- `llvm::link`, `build::*`,
// `lsp::navigation`, `lang::lock`, `lang::mote` -- and `use lib::equiv {}`,
// which avoids the re-export, broke the same 12 by merely LOADING the module.
// See `slow_tests/src/path_elaboration_tests.mo`.)

// No `infix (+)` override here: `init/src/prelude.mo`'s own
// `infix (+) := HAdd.add` is what `+` resolves to, through the
// `[Add A] HAdd A A A` bridge and each type's `Add` instance. This line
// used to shadow it with `infix (+) := I64.add`, from when the Rust
// checker could not resolve a call through a variable-headed bridge.

class From T A {
    def from (t : T) : A
}

pub instance [BEq A] BEq (Option A) {
    def beq (oa ob : Option A) : Bool :=
        match oa {
            some a => match ob {
                some b => a == b,
                none => false
            },
            none => match ob {
                some b => false,
                none => true,
            }
        }
}
