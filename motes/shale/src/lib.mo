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
// No `{*}` globs, following json's and yaml's lib.mo.

pub use lib::schema {
    Shale.Schema, Shale.Field, Shale.to_json, Shale.to_string,
}
