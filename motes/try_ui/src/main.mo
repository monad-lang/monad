// The /try page's wasm entry: the three exports every Oak app has
// (`motes/oak_wasm/src/program.mo`), plus a trivial `main` for the normal
// entry point. `oak_mount` reads a `?src=` query parameter first
// (`Window.search_param` percent-decodes it), so a link can pre-fill the
// scratchpad; an absent parameter mounts the default app. `oak_tick` keeps
// using `try_app` -- the two programs share update/view/subscriptions and
// only `init` differs, which mount alone reads.
use oak_wasm::program {Runtime.dispatch, Runtime.mount, Runtime.tick}
use web_wasm::window {Window.search_param}
use lib::app {try_app, try_app_from, try_host}

#[export "c"]
def oak_mount : IO Unit := do {
    let found <- Window.search_param "src";
    mount_with found
}

def mount_with (found : Option String) : IO Unit :=
    match found {
        Option.none => Runtime.mount try_app,
        Option.some source => Runtime.mount (try_app_from source),
    }

#[export "c"]
def oak_dispatch_event (handler : I64) : IO Unit := Runtime.dispatch handler

#[export "c"]
def oak_tick : IO Unit := Runtime.tick try_app try_host

def main : IO Unit := IO.pure unit
