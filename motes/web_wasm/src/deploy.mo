/// Write a deployable web directory: the one call a project needs.
///
/// `WebApp.write_dist` puts the whole static set in one place:
///
///   index.html        the page, mounting into the selector
///   <wasm>            the app, already compiled (see below)
///   web.js            the loader (`WebAbi.default` through `Glue.loader`)
///   web_runtime.js    the browser host behind every import (`RuntimeJs`)
///   float_format.js   the `F64.to_string` spelling the web profile needs
///
/// That set is what makes the web target plug and play: before this, every
/// project copied the JavaScript out of a checkout of the Monad repository.
/// Now the three `.js` files are RENDERED here, from the same motes the
/// compiler uses, so a deployed directory cannot drift from the toolchain
/// that produced the wasm beside it -- and a project owns no JS at all.
///
/// THE WASM IS NOT BUILT HERE. Compiling is the `monad` binary's job and the
/// project's `[[script]]` invokes it (see the templates' `scripts/build.mo`);
/// this module only writes files. That keeps the dependency one-way: the
/// toolchain's web library renders text, it does not shell out to a compiler
/// that may be the very one running it.
use std::io {IO.write_file, IO.is_dir}
use lib::float_js {FloatJs.source}
use lib::glue {Glue.loader}
use lib::runtime_js {RuntimeJs.source}
use lib::shell {ShellOptions, Shell.default_options, Shell.index_html}
use lib::web_abi {WebAbi}

/// What to write, and how the page should mount.
pub struct WebAppOptions {
    /// The compiled module's file name, written into `index.html`
    /// (`app.wasm`). The file itself must already exist in `dir`.
    wasm : String,
    /// The mount selector (`#app`).
    selector : String,
    /// The page title.
    title : String,
    /// Extra CSS, or `""`.
    css : String
}

/// Four `String`s, each `Copy`.
pub instance Copy WebAppOptions {
    def copy (o : WebAppOptions) : Pair WebAppOptions WebAppOptions := Pair.pair o o
}

/// `app.wasm`, `#app`, title `Monad`, no extra CSS.
pub def WebAppOptions.default (wasm : String) : WebAppOptions :=
    { wasm := wasm, selector := "#app", title := "Monad", css := "" }

pub def WebAppOptions.with_title (title : String) (o : WebAppOptions) : WebAppOptions :=
    { o with title := title }

pub def WebAppOptions.with_selector (selector : String) (o : WebAppOptions) : WebAppOptions :=
    { o with selector := selector }

pub def WebAppOptions.with_css (css : String) (o : WebAppOptions) : WebAppOptions :=
    { o with css := css }

/// The `ShellOptions` the page is rendered from.
def WebAppOptions.shell (o : WebAppOptions) : ShellOptions :=
    { wasm := o.wasm, selector := o.selector, title := o.title, css := o.css }

/// Write `dir`'s deployable set. The directory must already exist; a missing
/// directory is an error rather than a silent no-op, because
/// `IO.write_file`'s native returns nothing when `fopen` fails.
///
/// The four `String` fields are `Copy`, so building the file list does not
/// consume the options.
pub def WebApp.write_dist (dir : Path) (opts : WebAppOptions) : IO (Result String Unit) := do {
    let isdir <- IO.is_dir dir;
    if Bool.not isdir
    then return (Result.err ("no such directory: " ++ Path.to_string dir
        ++ " (create it, or run the build from the project root)"))
    else do {
        let html := Shell.index_html (WebAppOptions.shell opts);
        let page : List (Pair String String) := [Pair.pair "index.html" html];
        let written <- WebApp.write_each dir page;
        match written {
            Result.err e => return (Result.err e),
            Result.ok _ => WebApp.write_js dir opts
        }
    }
}

/// Write ONLY the three generated JavaScript files, into `dir`.
///
/// Split out of `write_dist` because they are an ASSET: `monad asset web`
/// runs a generator that calls this, and the asset's key must not move when
/// the page's HTML changes. `write_dist` is this plus `index.html`, so a
/// caller that wants the whole set still has one call and the two can never
/// disagree about which JS is current.
///
/// The three are one lockstep family -- a loader and a runtime from different
/// toolchain versions do not interoperate -- which is why they are written
/// together and declared as one asset rather than three.
pub def WebApp.write_js (dir : Path) (opts : WebAppOptions) : IO (Result String Unit) :=
    WebApp.write_each dir (WebApp.js_files opts)

/// The three generated JavaScript files, as name/content pairs. One list so
/// the asset's declared `outputs` and what `write_js` writes cannot drift.
pub def WebApp.js_files (opts : WebAppOptions) : List (Pair String String) :=
    Ignore.unused opts;
    [
        Pair.pair "web.js" (Glue.loader WebAbi.default),
        Pair.pair "web_runtime.js" RuntimeJs.source,
        Pair.pair "float_format.js" FloatJs.source,
    ]

#[terminating]
def WebApp.write_each (dir : Path) (files : List (Pair String String))
    : IO (Result String Unit) :=
    match files {
        List.empty => return (Result.ok unit),
        List.cons head rest =>
            match head {
                Pair.pair name content => do {
                    let path : Path := Path.join dir (Path.path name);
                    let r <- IO.write_file path content;
                    match r {
                        // `IO.write_file`'s error type is opaque here; the
                        // path is the useful half of the message and the only
                        // one this module can spell without importing
                        // `std::stream`'s error kind.
                        Result.err _ =>
                            return (Result.err
                                ("could not write " ++ Path.to_string path)),
                        Result.ok _ => WebApp.write_each dir rest,
                    }
                },
            },
    }
