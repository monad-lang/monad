// The openapi mote's library root -- bare `use openapi` resolves here.
//
// Phase 0/1 surface: the schema vocabulary (re-exported from `shale`, so a
// document author writes one name), the endpoint descriptor, and the document
// generator. The router adapter, parity check, dev UI and export command are
// phase 2+ and are not here yet (`plans/library-ideas/openapi.md`).
//
// No `{*}` globs, following json's and yaml's lib.mo.

pub use lib::endpoint {
    Openapi.Endpoint, Openapi.Param, Openapi.ParamLoc, Openapi.BodySpec,
    Openapi.ResponseSpec,
}
