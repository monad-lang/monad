// The shale mote's library root -- bare `use shale` resolves here.
//
// A schema is a value, so the root exports the value type, its field type and
// the emitter -- nothing else. Builders and constraints are reached through the
// module (`use shale::schema {Shale.Schema, Shale.field, ...}`), because a
// builder's vocabulary is wide and naming all of it here would make the root
// stop meaning "a schema".
//
// The type is declared `Shale.Schema`, so that -- not a bare `Shale` -- is the
// name a consumer imports, exactly as `json`'s type is `Json`.
//
// THE ROOT IS THE FEATURE SWITCH (`mote.toml`): a whole module cannot carry
// `#[cfg]`, but the `use` that NAMES it can, and a dropped `use` is what keeps
// it out of the load closure. Measured 2026-12-03: with
// `MONAD_FEATURES="not shale/schema"` a `use shale {Shale.Schema}` is a hard
// `nothing in shale is declared as ...` error. A consumer that names
// `shale::schema` DIRECTLY bypasses this by design -- that is
// `cli/mote.toml`'s recorded caveat, not a hole in the gate.
//
// No `{*}` globs, following json's and yaml's lib.mo.

#[cfg {feature := "schema"}]
pub use lib::schema {
    Shale.Schema, Shale.Field, Shale.to_json, Shale.to_string,
}
