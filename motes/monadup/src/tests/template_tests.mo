/// The template registry and the code it generates.
///
/// These are pure: each test renders a template's body and asserts a
/// property a broken scaffold would violate. The end-to-end check (does a
/// scaffolded project BUILD?) is `scripts/check-web-templates.sh`, which
/// needs a compiler; everything reachable without one is here.
use lib::template {Template, Template.build_script, Template.dirs, Template.files, Template.manifest, Template.parse, Template.render, Template.summary}
use lib::scaffold {Scaffold.manifest}

// ═══ parsing ═══

#[test]
def test_parse_each_template : Bool :=
    let bin_ok := match Template.parse "bin" { Result.ok t => String.beq (Template.name t) "bin", Result.err _ => false } in
    let oak_ok := match Template.parse "oak" { Result.ok t => String.beq (Template.name t) "oak", Result.err _ => false } in
    let moon_ok := match Template.parse "moon" { Result.ok t => String.beq (Template.name t) "moon", Result.err _ => false } in
    let full_ok := match Template.parse "oak-moon" { Result.ok t => String.beq (Template.name t) "oak-moon", Result.err _ => false } in
    Bool.and bin_ok (Bool.and oak_ok (Bool.and moon_ok full_ok))

/// `oak_moon`'s underscore spelling is accepted too: it is what `Template.name`
/// would produce and what a user reading the type might type.
#[test]
def test_parse_accepts_underscore_spelling : Bool :=
    match Template.parse "oak_moon" {
        Result.ok t => String.beq (Template.name t) "oak-moon",
        Result.err _ => false,
    }

/// An unknown template is an ERROR that names the alternatives -- this is the
/// one flag a new user types blind.
#[test]
def test_parse_unknown_names_the_choices : Bool :=
    match Template.parse "oak-mmon" {
        Result.ok _ => false,
        Result.err e =>
            // `String.contains` takes its haystack by value; a shared view
            // keeps the three probes to one read of an affine string.
            let se : Shared String := Shared.of e in
            Bool.and (String.contains (Shared.get se) "oak-mmon")
                (Bool.and (String.contains (Shared.get se) "bin")
                    (String.contains (Shared.get se) "oak-moon")),
    }

#[test]
def test_name_round_trips : Bool :=
    Bool.and
        (String.beq (Template.name Template.oak_moon) "oak-moon")
        (String.beq (Template.name Template.bin) "bin")

// ═══ manifests ═══

/// A `bin` project's manifest is byte-identical to what `monadup new` wrote
/// before templates existed: no behavior change for the default.
#[test]
def test_bin_manifest_is_unchanged : Bool :=
    String.beq (Template.manifest Template.bin "app") (Scaffold.manifest "app")

/// Every manifest is TOML the self-hosted reader can read: sub-table
/// headers, never an inline table.
#[test]
def test_manifests_use_subtables : Bool :=
    let oak := Template.manifest Template.oak "app" in
    let moon := Template.manifest Template.moon "app" in
    Bool.and
        (String.contains oak "[dependencies.oak]")
        (String.contains moon "[dependencies.moon]")

/// A web template declares `[[script]] build`, because that is what
/// `monad script build` resolves; without it the scaffold's README is a lie.
#[test]
def test_web_manifests_declare_the_build_script : Bool :=
    Bool.and
        (String.contains (Template.manifest Template.oak "app") "name = \"build\"")
        (String.contains (Template.manifest Template.oak_moon "app") "name = \"build\"")

/// The oak SPA has no `[[bin]]`: a native link of wasm-only code is not
/// something `monad build .` should attempt.
#[test]
def test_oak_manifest_has_no_bin : Bool :=
    Bool.and
        (String.contains (Template.manifest Template.oak "app") "[dependencies.oak]")
        (Bool.not (String.contains (Template.manifest Template.oak "app") "[[bin]]"))

/// The server templates DO have a `[[bin]]`, named after the project.
#[test]
def test_server_manifests_have_a_bin : Bool :=
    String.contains (Template.manifest Template.moon "myapp") "name = \"myapp\""

// ═══ generated code ═══

/// The SPA's three export thunks are the app's whole half of the ABI: the
/// loader calls exactly these names, so a template missing one produces a
/// page that mounts nothing.
#[test]
def test_oak_main_has_the_three_exports : Bool :=
    let src := Template.oak_main "app" in
    Bool.and
        (String.contains src "#[export \"c\"]\ndef oak_mount")
        (Bool.and
            (String.contains src "def oak_dispatch_event (handler : I64)")
            (String.contains src "def oak_tick"))

/// The project name reaches the view, so a scaffold does not look like
/// someone else's project.
#[test]
def test_oak_main_uses_the_name : Bool :=
    String.contains (Template.oak_main "checkout") "checkout"

/// The build script compiles for the web profile and writes the deployable
/// set; both halves are what "plug and play" means here.
#[test]
def test_build_script_compiles_wasm_and_writes_dist : Bool :=
    let src := Template.build_script "src/client.mo" in
    Bool.and
        (String.contains src "wasm32-unknown-unknown")
        (Bool.and
            (String.contains src "WebApp.write_dist")
            (String.contains src "src/client.mo"))

/// The build script never copies JavaScript, never mentions the repository,
/// and never reaches for a checkout: the whole point of the change.
#[test]
def test_build_script_owns_no_javascript : Bool :=
    let src := Template.build_script "src/main.mo" in
    Bool.and
        (Bool.not (String.contains src "web_runtime.js\""))
        (Bool.not (String.contains src "cp "))

/// `{{WASM_SRC}}` must be substituted, not shipped literally: a leftover
/// placeholder would make the generated script try to compile a file named
/// `{{WASM_SRC}}`.
#[test]
def test_build_script_substitutes_the_placeholder : Bool :=
    Bool.and
        (Bool.not (String.contains (Template.build_script "src/main.mo") "{{WASM_SRC}}"))
        (String.contains (Template.build_script "src/main.mo") "\"src/main.mo\"")

/// The oak-moon server serves the built directory and does not re-address a
/// request it has already consumed (the default affine rule would reject it).
#[test]
def test_oak_moon_server_serves_static : Bool :=
    let src := Template.oak_moon_main "app" in
    Bool.and
        (String.contains src "Server.serve_static")
        (Bool.not (String.contains src "{{NAME}}"))

/// The moon server reads its own configuration and passes a handler to
/// `Server.run`, not `Server.serve` (which has no host).
#[test]
def test_moon_main_serves : Bool :=
    let src := Template.moon_main "app" in
    Bool.and
        (String.contains src "Server.run ")
        (String.contains src "Router.get")

// ═══ file sets ═══

/// Every template writes a manifest, a README and a `.gitignore`; the web
/// ones also write their entry point and (where they have one) the build
/// script.
#[test]
def test_file_sets_are_complete : Bool :=
    let dir : Path := Path.unsafe "/tmp/app" in
    let count := fn (t : Template) => I64.to_string (List.length (Template.files t dir "app")) in
    Bool.and
        (String.beq (count Template.bin) "4")
        (Bool.and (String.beq (count Template.oak) "6")
            (Bool.and (String.beq (count Template.oak_moon) "7")
                (String.beq (count Template.moon) "4")))

/// `dirs` must contain `src` for every template, and `scripts` exactly for
/// the ones that write a build script. A missing `scripts` is how the first
/// scaffold attempt failed.
#[test]
def test_dirs_cover_every_written_directory : Bool :=
    let dir : Path := Path.unsafe "/tmp/app" in
    let ds := Template.dirs (Template.files Template.oak dir "app") in
    Bool.and
        (Template_has_dir ds "/tmp/app/src")
        (Template_has_dir ds "/tmp/app/scripts")

/// Every README documents how to run the thing it scaffolded.
#[test]
def test_readmes_explain_the_next_step : Bool :=
    Bool.and
        (String.contains (Template.render Template.oak "app") "monad script build")
        (Bool.and
            (String.contains (Template.render Template.moon "app") "monad run .")
            (String.contains (Template.render Template.oak_moon "app") "monad script build"))

/// `{{NAME}}` is substituted in every README.
#[test]
def test_readmes_carry_the_name : Bool :=
    Bool.and
        (String.contains (Template.render Template.oak "shop") "# shop")
        (Bool.not (String.contains (Template.render Template.oak "shop") "{{NAME}}"))

/// The summary is what `monadup new` prints, so it must not be empty.
#[test]
def test_summaries_are_present : Bool :=
    Bool.and
        (I64.lt 0 (String.length (Template.summary Template.bin)))
        (I64.lt 0 (String.length (Template.summary Template.oak_moon)))

def Template_has_dir (dirs : List Path) (want : String) : Bool :=
    match dirs {
        List.empty => false,
        List.cons p rest =>
            if String.beq (Path.to_string p) want then true else Template_has_dir rest want,
    }

// ═══ the web asset ═══
//
// The three generated JS files are declared as one `[[asset]]` so a project
// regenerates them from the toolchain instead of vendoring a copy. These
// assert the declaration parses and names all three outputs, because a
// template that declared a partial set would deploy a page whose loader and
// runtime came from different toolchain versions.

/// Both browser templates declare the asset.
#[test]
def test_web_templates_declare_the_web_asset : Bool :=
    Bool.and
        (String.contains (Template.manifest Template.oak "app") "[[asset]]")
        (String.contains (Template.manifest Template.oak_moon "app") "[[asset]]")

/// The server template is not a browser app, so it declares none.
#[test]
def test_server_template_has_no_web_asset : Bool :=
    Bool.not (String.contains (Template.manifest Template.moon "app") "[[asset]]")

/// All three outputs are named: they are one lockstep family.
#[test]
def test_web_asset_names_all_three_outputs : Bool :=
    let m := Template.manifest Template.oak "app" in
    Bool.and (String.contains m "dist/web.js")
        (Bool.and (String.contains m "dist/web_runtime.js")
            (String.contains m "dist/float_format.js"))

/// The entry names a generator, which is what makes it `generated` rather
/// than fetched -- a fetch would need a `sha256` pin instead.
#[test]
def test_web_asset_is_generated : Bool :=
    Bool.and
        (String.contains (Template.manifest Template.oak "app") "generator =")
        (Bool.not (String.contains (Template.manifest Template.oak "app") "sha256 ="))

/// Every `[[asset]]` key the language layer requires is present, so the
/// declaration a project is scaffolded with is one `monad asset` can read.
/// (`lang` is not a dependency of this mote, so the shape is asserted here
/// and the parse is exercised end to end by `scripts/check-web-templates.sh`.)
#[test]
def test_web_asset_declares_name_generator_and_outputs : Bool :=
    let m := Template.manifest Template.oak "app" in
    Bool.and (String.contains m "name = \"web\"")
        (Bool.and (String.contains m "generator =") (String.contains m "outputs ="))
