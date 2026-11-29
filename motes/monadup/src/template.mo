/// The project templates `monadup new` can scaffold.
///
/// Three shapes, one per way of shipping a web app:
///
///   `bin`       an ordinary command-line program (the original template)
///   `oak`       a browser SPA: Oak views, compiled to wasm32, mounted into a
///               page. No server.
///   `moon`      a server: `moon`'s router, middleware and `Server.serve`.
///   `oak-moon`  both: `moon` serves the page and the SPA's static files, and
///               `/api` is the same router the SPA calls.
///
/// WHY THE MANIFESTS LOOK THE WAY THEY DO. Every dependency is a sub-table
/// (`[dependencies.oak]`), never an inline table (`oak = "1.0"`), because the
/// self-hosted TOML reader only guarantees the sub-table form. Every
/// `[dependencies.<name>]` entry is sourceless on purpose: the name alone is
/// what makes the `use` legal, and resolution falls through to the installed
/// toolchain (`Mote.toolchain_candidates`). That is what lets a generated
/// project build with no `path` into this checkout -- the nightly installs
/// `oak`/`moon` beside `init`/`std`.
///
/// The generated code also has to pass the DEFAULT affine rule (an
/// unannotated binder may be used at most once). No template declares
/// `[affine] mode = "warn"`: a scaffold that needs the migration escape hatch
/// would be teaching the wrong thing.
use std::list {List.intercalate}
use lib::scaffold {
    Scaffold.gitignore, Scaffold.main_source, Scaffold.manifest, Scaffold.readme,
}
use lib::shell {*}

/// Which set of files a project gets.
pub type Template {
    bin,
    oak,
    moon,
    oak_moon
}

/// The `--template` spelling of each arm, and the reverse.
pub def Template.name (t : Template) : String :=
    match t {
        Template.bin => "bin",
        Template.oak => "oak",
        Template.moon => "moon",
        Template.oak_moon => "oak-moon"
    }

pub def Template.all : List Template :=
    [Template.bin, Template.oak, Template.moon, Template.oak_moon]

/// Parse `--template`'s value. The error lists what IS available: a typo in
/// a flag the user has not used before is the common case here.
pub def Template.parse (s : String) : Result String Template :=
    if String.beq s "bin" then Result.ok Template.bin
    else if String.beq s "oak" then Result.ok Template.oak
    else if String.beq s "moon" then Result.ok Template.moon
    else if String.beq s "oak-moon" || String.beq s "oak_moon" then Result.ok Template.oak_moon
    else Result.err
        ("unknown template `" ++ s ++ "`; choose one of: "
            ++ "bin, oak, moon, oak-moon")

/// One line describing what the template creates, for `monadup new`'s
/// closing message.
pub def Template.summary (t : Template) : String :=
    match t {
        Template.bin => "a command-line program (monad run .)",
        Template.oak => "a browser SPA (monad script build, then serve dist/)",
        Template.moon => "a moon web server (monad run .)",
        Template.oak_moon => "a moon server + Oak SPA (monad script build, then monad run .)"
    }

// ═══ Manifests ═══

def Template.manifest_header (name : String) : String :=
    "[mote]\nname = \"" ++ name
        ++ "\"\nversion = \"0.1.0\"\nedition = \"2026\"\n"

def Template.dep (mote : String) : String :=
    "\n[dependencies." ++ mote ++ "]\nversion = \"0.1.0\"\n"

/// Each template's manifest is its own def: a `do { }` block is not accepted
/// as a `match` arm body, so the arms delegate rather than inlining.
pub def Template.manifest (t : Template) (name : String) : String :=
    match t {
        Template.bin => Scaffold.manifest name,
        Template.oak => Template.oak_manifest name,
        Template.moon => Template.moon_manifest name,
        Template.oak_moon => Template.oak_moon_manifest name,
    }

/// A wasm build has no `[[bin]]`: `monad build --target
/// wasm32-unknown-unknown src/main.mo` names the file directly, and a
/// `[[bin]]` table would make `monad build .` try to link a native binary out
/// of code that cannot run natively.
///
/// The `[[script]] build` entry is what `monad script build` resolves, and
/// `path` is relative to the project root, where the script lives.
def Template.oak_manifest (name : String) : String :=
    let head := Template.manifest_header name in
    let deps := Template.web_deps in
    let scripts := Template.build_script_entry ++ Template.web_asset_entry in
    String.concat_list [head, deps, scripts]

def Template.moon_manifest (name : String) : String :=
    let head := Template.manifest_header name in
    let deps := Template.dep "moon" ++ Template.dep "http" in
    let bins := Template.bin_entry name in
    String.concat_list [head, deps, bins]

def Template.oak_moon_manifest (name : String) : String :=
    let head := Template.manifest_header name in
    let deps := Template.web_deps in
    let bins := Template.bin_entry name in
    let scripts := Template.build_script_entry ++ Template.web_asset_entry in
    String.concat_list [head, deps, bins, scripts]

def Template.web_deps : String :=
    Template.dep "oak"
        ++ Template.dep "oak_wasm"
        ++ Template.dep "web_event"
        ++ Template.dep "web_wasm"
        ++ Template.dep "xml_html"

def Template.bin_entry (name : String) : String :=
    "\n[[bin]]\nname = \"" ++ name ++ "\"\npath = \"src/main.mo\"\n"

/// One of the project's `scripts/` files: the directory comes from `dir`, so
/// the template names no path literal of its own.
def Template.script_path (dir : Path) (name : String) : Path :=
    Path.child_under (Path.child_under dir "scripts") name

def Template.build_script_entry : String :=
    "\n[[script]]\nname = \"build\"\npath = \"scripts/build.mo\"\n"

/// The three generated JavaScript files, declared as one asset.
///
/// They are content the TOOLCHAIN produces rather than source the project
/// owns -- `web.js` (the loader), `web_runtime.js` (the host) and
/// `float_format.js` (the number formatter) are rendered from `web_wasm`'s
/// own generators. Declaring them as an `[[asset]]` means:
///
///   * `monad asset web --dry-run` prints the key of the exact set a deploy
///     would use, so a stale `dist/` is visible without diffing bytes;
///   * `monad asset web` regenerates them into `dist/` from the toolchain,
///     so a project never vendors a hand-copied JS file;
///   * the key moves when the generator or the compiler moves, so an
///     upgrade cannot silently leave an old runtime in place.
///
/// `outputs` names all three because they are one lockstep family: a page
/// whose loader and runtime come from different toolchain versions is
/// broken in ways that are hard to see.
def Template.web_asset_entry : String :=
    "\n[[asset]]\n"
        ++ "name = \"web\"\n"
        ++ "generator = \"scripts/gen-web-js.mo\"\n"
        ++ "outputs = [\"dist/web.js\", \"dist/web_runtime.js\", \"dist/float_format.js\"]\n"
        ++ "inputs = [\"scripts/build.mo\"]\n"

// ═══ `oak`: a browser SPA ═══
//
// The three `#[export "c"]` thunks are the app's half of the web ABI: the
// generated loader calls `oak_mount` once, `oak_dispatch_event(handler)` from
// a DOM listener, and `oak_tick` once per animation frame. Everything else
// (patching, listeners, the event snapshot) is `oak_wasm`'s.
//
// The counter is `I64`, which is `Copy`, so `view` may read the model as
// often as it likes under the default affine rule -- that is why the
// scaffold can be this small without a `[Copy]` bound or a warn override.

pub def Template.oak_main (name : String) : String :=
    "// " ++ name ++ ": a browser SPA.\n"
        ++ "//\n"
        ++ "// `scripts/build.mo` compiles this to wasm32 and writes the page.\n"
        ++ "\n"
        ++ "use oak::app {Command, Host, Program}\n"
        ++ "use oak::elements {Html.attr, Html.button, Html.div, Html.h1, Html.span, Html.text}\n"
        ++ "use oak::events {Html.on_click}\n"
        ++ "use oak::typed {Oak.Node}\n"
        ++ "use oak_wasm::program {Runtime.dispatch, Runtime.mount, Runtime.tick}\n"
        ++ "\n"
        ++ "type Msg {\n"
        ++ "    increment,\n"
        ++ "    reset,\n"
        ++ "}\n"
        ++ "\n"
        ++ "def init : I64 := 0i64\n"
        ++ "\n"
        ++ "def update (model : I64) (msg : Msg) : Pair I64 (Command Unit Msg) :=\n"
        ++ "    match msg {\n"
        ++ "        Msg.increment => Pair.pair (model + 1i64) Command.none,\n"
        ++ "        Msg.reset => Pair.pair 0i64 Command.none,\n"
        ++ "    }\n"
        ++ "\n"
        ++ "def view (model : I64) : Oak.Node Msg :=\n"
        ++ "    let count : Oak.Node Msg :=\n"
        ++ "        Html.span [Html.attr \"id\" \"count\"] [Html.text (I64.to_string model)] in\n"
        ++ "    let add : Oak.Node Msg :=\n"
        ++ "        Html.button [Html.on_click Msg.increment] [Html.text \"add\"] in\n"
        ++ "    let clear : Oak.Node Msg :=\n"
        ++ "        Html.button [Html.on_click Msg.reset] [Html.text \"reset\"] in\n"
        ++ "    let root : Oak.Node Msg :=\n"
        ++ "        Html.div [Html.attr \"class\" \"app\"] [\n"
        ++ "            Html.h1 [] [Html.text \"" ++ name ++ "\"],\n"
        ++ "            add,\n"
        ++ "            clear,\n"
        ++ "            count,\n"
        ++ "        ] in\n"
        ++ "    root\n"
        ++ "\n"
        ++ "def app : Program I64 Msg Unit := Program.app init update view\n"
        ++ "\n"
        ++ "/// No effects yet: a host that produces no messages is enough.\n"
        ++ "def host : Host IO Unit Msg := Host.host (fn _effect => IO.pure Option.none)\n"
        ++ "\n"
        ++ "#[export \"c\"]\n"
        ++ "def oak_mount : IO Unit := Runtime.mount app\n"
        ++ "\n"
        ++ "#[export \"c\"]\n"
        ++ "def oak_dispatch_event (handler : I64) : IO Unit := Runtime.dispatch handler\n"
        ++ "\n"
        ++ "#[export \"c\"]\n"
        ++ "def oak_tick : IO Unit := Runtime.tick app host\n"
        ++ "\n"
        ++ "def main : IO Unit := IO.pure unit\n"

/// The build script both web templates share.
///
/// `monad script build` runs this from the project root. It does two things:
/// compile the SPA to `dist/app.wasm`, then let `WebApp.write_dist` write the
/// rest of the deployable directory. That second call is the whole point of
/// the plug-and-play change -- `web.js`, `web_runtime.js`, `float_format.js`
/// and `index.html` come from the toolchain's `web_wasm` mote, so nothing is
/// copied out of a checkout and nothing can be stale.
pub def Template.build_script (wasm_src : String) : String :=
    Template.substitute_wasm Template.build_script_template wasm_src

/// The `[[asset]] web` generator: `monad asset web` runs this, and it
/// writes exactly the three generated JavaScript files into `dist/`.
///
/// It is a separate file from `build.mo` on purpose. `build.mo` compiles the
/// wasm AND writes the page; an asset's key covers its generator, so fusing
/// them would re-key the JavaScript every time the Rust-side compile flags
/// changed, and re-compile the wasm every time a JS generator changed. Two
/// files, two keys, each moving only for its own reason.
///
/// The bodies come from `web_wasm`, so the project still owns no JavaScript.
pub def Template.gen_web_js_script : String :=
    "// Write the three generated JavaScript files: `monad asset web`.\n"
        ++ "//\n"
        ++ "// `web.js` is the loader, `web_runtime.js` the browser host, and\n"
        ++ "// `float_format.js` the number formatter. All three are rendered by\n"
        ++ "// `web_wasm`, so this project vendors none of them -- and\n"
        ++ "// `monad asset web --dry-run` prints the key of the exact set a deploy\n"
        ++ "// would use.\n"
        ++ "\n"
        ++ "use web_wasm::deploy {WebApp.write_js, WebAppOptions, WebAppOptions.default}\n"
        ++ "\n"
        ++ "def main : IO Unit := do {\n"
        ++ "    let opts : WebAppOptions := WebAppOptions.default \"app.wasm\";\n"
        ++ "    let w <- WebApp.write_js (Path.of \"dist\") opts;\n"
        ++ "    match w {\n"
        ++ "        Result.err e => do {\n"
        ++ "            IO.write_stderr (\"gen-web-js: \" ++ e ++ \"\\n\");\n"
        ++ "            return unit\n"
        ++ "        },\n"
        ++ "        Result.ok _ => return unit,\n"
        ++ "    }\n"
        ++ "}\n"

/// `{{WASM_SRC}}` substitution, for the build script's template.
#[terminating]
def Template.substitute_wasm (body : String) (wasm_src : String) : String :=
    List.intercalate wasm_src (String.split body "{{WASM_SRC}}")

/// The script. Escaped rather than raw because it contains `\"` and `${`-free
/// braces only -- the raw form would need `r##` for the `r#"` inside.
def Template.build_script_template : String :=
    "// Build the deployable web directory: `monad script build`.\n"
        ++ "//\n"
        ++ "// The wasm comes from the compiler; everything else (the loader, the\n"
        ++ "// browser host, the float formatter, the page) comes from `web_wasm`,\n"
        ++ "// so this project owns no JavaScript at all.\n"
        ++ "//\n"
        ++ "// `dist/` is the finished site: index.html, app.wasm and the three `.js`\n"
        ++ "// files, all flat, ready to upload.\n"
        ++ "\n"
        ++ "use std::process {exec_cmd}\n"
        ++ "use web_wasm::deploy {WebApp.write_dist, WebAppOptions, WebAppOptions.default}\n"
        ++ "\n"
        ++ "/// Where the compiler writes the module. `monad build` resolves its\n"
        ++ "/// output name against `<target-dir>/<profile>/`, so pointing\n"
        ++ "/// `--target-dir` at `dist` with `--release` lands the file exactly here.\n"
        ++ "def built_path : String := \"dist/release/app.wasm\"\n"
        ++ "\n"
        ++ "/// The flat path the page loads.\n"
        ++ "def served_path : String := \"dist/app.wasm\"\n"
        ++ "\n"
        ++ "/// Compile the client for the web profile, lift the module to the flat\n"
        ++ "/// path the page names, then write the rest of `dist/`.\n"
        ++ "///\n"
        ++ "/// `exec_cmd` inherits this process's stdio and returns the child's exit\n"
        ++ "/// status, so a compile failure shows the compiler's own diagnostics and\n"
        ++ "/// this hands that status back unchanged.\n"
        ++ "def compile : IO I64 := do {\n"
        ++ "    let code <- exec_cmd \"monad\" [\n"
        ++ "        \"build\",\n"
        ++ "        \"--release\",\n"
        ++ "        \"--target\",\n"
        ++ "        \"wasm32-unknown-unknown\",\n"
        ++ "        \"--target-dir\",\n"
        ++ "        \"dist\",\n"
        ++ "        \"-o\",\n"
        ++ "        \"app.wasm\",\n"
        ++ "        \"{{WASM_SRC}}\",\n"
        ++ "    ];\n"
        ++ "    if Bool.not (I64.beq code 0)\n"
        ++ "    then return code\n"
        ++ "    else do {\n"
        ++ "        let mv <- exec_cmd \"mv\" [\"-f\", built_path, served_path];\n"
        ++ "        if Bool.not (I64.beq mv 0)\n"
        ++ "        then do {\n"
        ++ "            IO.write_stderr (\"build: the compiler reported success but \"\n"
        ++ "                ++ built_path ++ \" is missing\\n\");\n"
        ++ "            return 1\n"
        ++ "        }\n"
        ++ "        else do {\n"
        ++ "            let opts : WebAppOptions := WebAppOptions.default \"app.wasm\";\n"
        ++ "            let w <- WebApp.write_dist (Path.unsafe \"dist\") opts;\n"
        ++ "            match w {\n"
        ++ "                Result.err e => do {\n"
        ++ "                    IO.write_stderr (\"build: \" ++ e ++ \"\\n\");\n"
        ++ "                    return 1\n"
        ++ "                },\n"
        ++ "                Result.ok _ => do {\n"
        ++ "                    IO.println \"build: wrote dist/{index.html,app.wasm,web.js,web_runtime.js,float_format.js}\";\n"
        ++ "                    return 0\n"
        ++ "                },\n"
        ++ "            }\n"
        ++ "        }\n"
        ++ "    }\n"
        ++ "}\n"
        ++ "\n"
        ++ "def main (args : List String) : IO I64 := compile\n"

// ═══ `moon`: a server ═══

pub def Template.moon_main (name : String) : String :=
    "// " ++ name ++ ": a moon web server.\n"
        ++ "//\n"
        ++ "// `monad run .` serves on http://127.0.0.1:8080/ until Ctrl-C.\n"
        ++ "\n"
        ++ "use http::types {Request, Response}\n"
        // Brace items are DECLARATION names: the dotted spelling is the one
        // that matches, so a bare `{Middleware}` binds nothing.
        ++ "use moon::lib {\n"
        ++ "    Route, Router.get, Router.route,\n"
        ++ "    Server.run,\n"
        ++ "    ServerConfig, ServerConfig.on, ServerConfig.with_host,\n"
        ++ "}\n"
        ++ "\n"
        ++ "def home (req : Request) : IO Response :=\n"
        ++ "    IO.pure (Response.html 200u16 (\"<!doctype html><title>" ++ name ++ "</title><h1>"
        ++ name ++ "</h1>\"))\n"
        ++ "\n"
        ++ "def health (req : Request) : IO Response :=\n"
        ++ "    IO.pure (Response.text 200u16 \"ok\")\n"
        ++ "\n"
        ++ "def router : List Route :=\n"
        ++ "    [\n"
        ++ "        Router.get \"/\" home,\n"
        ++ "        Router.get \"/health\" health,\n"
        ++ "    ]\n"
        ++ "\n"
        ++ "/// A middleware: the router's own `Request -> IO Response` shape,\n"
        ++ "/// wrapped around it. `Middleware`'s own helpers (`cors`, `recover`,\n"
        ++ "/// `session`) are this same shape and compose the same way.\n"
        ++ "///\n"
        ++ "/// It works on the RESPONSE, not the request: an unannotated binder may be\n"
        ++ "/// used once under the default affine rule, and handing `req` on to `next`\n"
        ++ "/// is already that one use. Reading a header first would need\n"
        ++ "/// `[Copy A]`-style sharing; touching the result does not.\n"
        ++ "def with_server_header (next : Request -> IO Response) (req : Request) : IO Response := do {\n"
        ++ "    let res <- next req;\n"
        ++ "    IO.pure (Response.with_header \"X-Served-By\" \"monad\" res)\n"
        ++ "}\n"
        ++ "\n"
        ++ "def handler : Request -> IO Response :=\n"
        ++ "    with_server_header (Router.route router)\n"
        ++ "\n"
        ++ "def main (args : List String) : IO I64 := do {\n"
        ++ "    // 127.0.0.1, not the 0.0.0.0 default: a generated project should not\n"
        ++ "    // listen on every interface until its author says so.\n"
        ++ "    let cfg : ServerConfig := ServerConfig.with_host \"127.0.0.1\" (ServerConfig.on 8080u16);\n"
        ++ "    IO.println \"listening on http://127.0.0.1:8080/\";\n"
        ++ "    let r <- Server.run cfg handler;\n"
        ++ "    match r {\n"
        ++ "        Result.err e => do {\n"
        ++ "            IO.write_stderr (\"server: \" ++ e ++ \"\\n\");\n"
        ++ "            return 1\n"
        ++ "        },\n"
        ++ "        Result.ok _ => return 0,\n"
        ++ "    }\n"
        ++ "}\n"

// ═══ `oak-moon`: a server plus its SPA ═══
//
// The split that makes this shape worth a template: `src/main.mo` is the
// SERVER (it links natively and serves both the page and `dist/`), and
// `src/client.mo` is the SPA (compiled to wasm, never linked natively). They
// share nothing but the JSON at `/api`, which is the point -- each side
// compiles for its own target and neither pulls the other's runtime into its
// binary.

/// The server half's body. `{{NAME}}` is replaced by `Template.substitute`.
///
/// A raw string keeps this readable: the value IS Monad code, so escaping
/// every quote twice would make it unmaintainable. `r##` (two hashes) because
/// the body itself contains `r#"..."#`.
def Template.oak_moon_main_body : String := r##"
// {{NAME}}: a moon server serving an Oak SPA.
//
//   monad script build   # compile src/client.mo to dist/app.wasm and write
//                        # the page + loader beside it
//   monad run .          # serve http://127.0.0.1:8080/
//
// `dist/` must exist before the server starts, so run the build first.

use moon::lib {Server.serve_static, StaticConfig, StaticConfig.default}

def main (args : List String) : IO I64 := do {
    // `dist/` only exists after `monad script build`.
    //
    // `serve_static` hashes each file once into one ETag cache and handles
    // conditional requests, ranges and 404s for you. When you need real
    // routes alongside the SPA, switch to `Server.run` with a
    // `List Route` from `Router` -- the static handler and the router compose
    // through `Handler`, which raises both to the same shape.
    let cfg : StaticConfig := StaticConfig.default "dist";
    IO.println "listening on http://127.0.0.1:8080/ (run `monad script build` first)";
    let r <- Server.serve_static cfg "127.0.0.1" 8080u16;
    match r {
        Result.err e => do {
            IO.write_stderr ("server: " ++ e ++ "\n");
            return 1
        },
        Result.ok _ => return 0,
    }
}
"##

/// `{{NAME}}` substitution. Split-based, so a name is never rescanned for
/// placeholders and a name containing `{{` cannot re-expand.
#[terminating]
def Template.substitute (body : String) (name : String) : String :=
    List.intercalate name (String.split body "{{NAME}}")

/// The SPA half: same program as the `oak` template, in `src/client.mo`.
pub def Template.oak_moon_client (name : String) : String :=
    Template.oak_main name

pub def Template.oak_moon_main (name : String) : String :=
    Template.substitute Template.oak_moon_main_body name

// ═══ The file set ═══
//
// A template is a list of `(path, contents)`. Every path is built with
// `Path.join` from the project directory, so a template can never write
// outside it -- the names are literals here, not user input.

/// The README, which is also the only place the build/serve steps are
/// written down for the person who just scaffolded the project.
pub def Template.readme (t : Template) (name : String) : String :=
    match t {
        Template.bin => Scaffold.readme name,
        Template.oak => Template.oak_readme name,
        Template.moon => Template.moon_readme name,
        Template.oak_moon => Template.oak_moon_readme name,
    }

def Template.oak_readme (name : String) : String := r##"# {{NAME}}

A browser SPA built with [Oak](https://monad-lang.org) and compiled to
WebAssembly. No server: `dist/` is a static directory you can host anywhere.

## Build

```bash
monad script build
```

That writes `dist/`:

| file | what it is |
|---|---|
| `app.wasm` | this app, compiled for `wasm32-unknown-unknown` |
| `index.html` | the page, mounting into `#app` |
| `web.js` | the loader (`WebAssembly.instantiateStreaming` + `start`) |
| `web_runtime.js` | the browser host behind every `WebAbi` import |
| `float_format.js` | the `F64.to_string` spelling the web profile needs |

The last three come from the toolchain's `web_wasm` mote, so this project owns
no JavaScript at all.

## Serve it

```bash
python3 -m http.server -d dist 8000   # or any static host
```

Serve it over HTTP, not `file://`: a module script and
`instantiateStreaming` both need an origin.

## Layout

    src/main.mo       the app: Msg, init/update/view, and the three exports
    scripts/build.mo  the build (wasm + the deployable directory)

`#[export "c"]` declares the three functions the loader calls: `oak_mount`
once, `oak_dispatch_event(handler)` per DOM event, `oak_tick` per animation
frame.
"##

def Template.moon_readme (name : String) : String := r##"# {{NAME}}

A web server built with [moon](https://monad-lang.org).

## Run

```bash
monad run .
```

Then open <http://127.0.0.1:8080/>. Ctrl-C stops it.

## Layout

    src/main.mo    the router, the handlers, and `Server.run`

`router` is a `List Route`; `Router.get`, `post`, `put`, `patch`, `delete` and
`options` build them, `:param` captures a path segment, and `Router.mount`
hangs a sub-router under a prefix. Add behavior in front of the router with
`Middleware` (`moon::lib` re-exports the whole surface).
"##

def Template.oak_moon_readme (name : String) : String := r##"# {{NAME}}

A full-stack Monad app: a [moon](https://monad-lang.org) server and an
[Oak](https://monad-lang.org) SPA in one project.

The two halves never link together. `src/main.mo` compiles natively and
serves; `src/client.mo` compiles to wasm32 and runs in the browser. They meet
at `/api`.

## Build the SPA, then serve

```bash
monad script build   # src/client.mo -> dist/app.wasm + the page + loader
monad run .          # http://127.0.0.1:8080/
```

Re-run `monad script build` after changing the client, then reload.

## Layout

    src/main.mo       the server: router, /api, static files from dist/
    src/client.mo     the SPA: Msg, init/update/view, the three exports
    scripts/build.mo  compiles the SPA and writes dist/

`build` is a `[[script]]` in `mote.toml`, so `monad script build` works from
the project root.
"##

/// `{{NAME}}` for the READMEs.
pub def Template.render (t : Template) (name : String) : String :=
    Template.substitute (Template.readme t name) name

/// Every `(path, contents)` a template writes, relative to the project dir.
pub def Template.files (t : Template) (dir : Path) (name : String) : List (Pair Path String) :=
    match t {
        Template.bin => Template.bin_files dir name,
        Template.oak => Template.oak_files dir name,
        Template.moon => Template.moon_files dir name,
        Template.oak_moon => Template.oak_moon_files dir name,
    }

/// The two files every template has: its manifest and a `.gitignore`.
/// Each builder names its own constructor rather than threading the value it
/// was dispatched on, so no arm shares an affine binder.
#[terminating]
def Template.manifest_file (t : Template) (dir : Path) (name : String) : Pair Path String :=
    Pair.pair (Path.join dir (Path.path "mote.toml")) (Template.manifest t name)

#[terminating]
def Template.gitignore_file (dir : Path) : Pair Path String :=
    Pair.pair (Path.join dir (Path.path ".gitignore")) Scaffold.gitignore

def Template.readme_file (t : Template) (dir : Path) (name : String) : Pair Path String :=
    Pair.pair (Path.join dir (Path.path "README.md")) (Template.render t name)

def Template.bin_files (dir : Path) (name : String) : List (Pair Path String) := [
    Template.manifest_file Template.bin dir name,
    Pair.pair (Path.join dir (Path.path "src/main.mo")) (Scaffold.main_source name),
    Template.readme_file Template.bin dir name,
    Template.gitignore_file dir,
]

def Template.oak_files (dir : Path) (name : String) : List (Pair Path String) := [
    Template.manifest_file Template.oak dir name,
    Pair.pair (Path.join dir (Path.path "src/main.mo")) (Template.oak_main name),
    Pair.pair (Template.script_path dir "build.mo")
        (Template.build_script "src/main.mo"),
    Pair.pair (Template.script_path dir "gen-web-js.mo")
        Template.gen_web_js_script,
    Template.readme_file Template.oak dir name,
    Template.gitignore_file dir,
]

def Template.moon_files (dir : Path) (name : String) : List (Pair Path String) := [
    Template.manifest_file Template.moon dir name,
    Pair.pair (Path.join dir (Path.path "src/main.mo")) (Template.moon_main name),
    Template.readme_file Template.moon dir name,
    Template.gitignore_file dir,
]

def Template.oak_moon_files (dir : Path) (name : String) : List (Pair Path String) := [
    Template.manifest_file Template.oak_moon dir name,
    Pair.pair (Path.join dir (Path.path "src/main.mo")) (Template.oak_moon_main name),
    Pair.pair (Path.join dir (Path.path "src/client.mo")) (Template.oak_moon_client name),
    Pair.pair (Template.script_path dir "build.mo")
        (Template.build_script "src/client.mo"),
    Pair.pair (Template.script_path dir "gen-web-js.mo")
        Template.gen_web_js_script,
    Template.readme_file Template.oak_moon dir name,
    Template.gitignore_file dir,
]

/// The parent directories a file set needs, deduplicated, so `write_all` can
/// `mkdir -p` each one before writing. `src/` and `scripts/` do not exist in a
/// fresh directory, and a template that writes into `scripts/` differs from
/// the original one-file scaffold.
pub def Template.dirs (files : List (Pair Path String)) : List Path :=
    Template.dirs_of files List.empty

/// Each file's parent directory, deduplicated. `Path.parent` answers `none`
/// for a bare file name, which needs no directory of its own.
#[terminating]
def Template.dirs_of (files : List (Pair Path String)) (acc : List Path) : List Path :=
    match files {
        List.empty => acc,
        List.cons head rest =>
            match head {
                Pair.pair path _ =>
                    match Path.parent path {
                        Option.none => Template.dirs_of rest acc,
                        Option.some parent => Template.add_dir parent rest acc
                    }
            }
    }

/// Add `parent` to the accumulator unless it is already there, then carry on.
/// Split out so the accumulator and the parent are each bound once: `Path` is
/// `Copy`, but the LIST is not, and reading it twice in one arm is a violation.
#[terminating]
def Template.add_dir (parent : Path) (rest : List (Pair Path String)) (acc : List Path)
    : List Path :=
    // A shared view, because the accumulator is TESTED and then either
    // returned or extended -- two reads of an affine list.
    let sa := Shared.of acc in
    if Template.path_mem parent (Shared.get sa)
    then Template.dirs_of rest (Shared.get sa)
    else Template.dirs_of rest (List.cons parent (Shared.get sa))

#[terminating]
def Template.path_mem (needle : Path) (paths : List Path) : Bool :=
    match paths {
        List.empty => false,
        List.cons p rest =>
            if Path.beq p needle then true else Template.path_mem needle rest
    }
