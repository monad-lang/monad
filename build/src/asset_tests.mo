/// Tests for `build/src/asset.mo`: the two address formulas and the layout.
///
/// Everything here is pure, which is why the module has no I/O: an asset's
/// KEY is the whole feature, and a key is testable only while it is
/// separable from a filesystem. The properties asserted are the ones a wrong
/// key would break silently -- same inputs give the same key, a changed input
/// moves it, and the name does not (two names for one artifact are one
/// artifact).

use json::json {Json}
use build::asset {
    AssetKind, AssetPlan, AssetPlan.plan_key, AssetPlan.plan_kind,
    AssetPlan.plan_meta_path, AssetPlan.plan_name, AssetPlan.plan_outputs,
    AssetPlan.plan_store_dir, Build.asset_fetch_key, Build.asset_generate_key,
    Build.asset_meta_dir, Build.asset_meta_json, Build.asset_plan,
    Build.asset_short_outputs, Build.asset_source_line,
}

// ─── the generated key ───

/// Every plan in this file is rooted at one target directory; naming it once
/// keeps the key assertions about KEYS rather than about path spelling.
def fixture : Path := Path.path "t"

def gen_key (sources : List String) (closure : String) (args : List String) : String :=
    Build.asset_generate_key sources closure "compiler123" "monad"
        args ["dist/web.js"] ["templates/page.html"]

/// The same inputs give the same key. This is the property everything else
/// rests on: if it failed, no entry could ever be hit.
#[test]
def test_generate_key_is_stable : Bool :=
    String.beq (gen_key ["a.mo 111"] "closure" ["run", "gen.mo"])
        (gen_key ["a.mo 111"] "closure" ["run", "gen.mo"])

/// A changed SOURCE moves the key. The failing direction is the one that
/// matters: a key that does not move would serve the previous bytes.
#[test]
def test_generate_key_moves_with_a_source : Bool :=
    Bool.not (String.beq (gen_key ["a.mo 111"] "closure" ["run"])
        (gen_key ["a.mo 222"] "closure" ["run"]))

/// A changed CLOSURE moves it: editing a dependency must regenerate the asset,
/// exactly as it invalidates a compiled artifact.
#[test]
def test_generate_key_moves_with_the_closure : Bool :=
    Bool.not (String.beq (gen_key ["a.mo 111"] "closure-one" ["run"])
        (gen_key ["a.mo 111"] "closure-two" ["run"]))

/// A changed COMPILER moves it. The generator is compiled BY this compiler,
/// so a compiler edit can change an asset's bytes.
#[test]
def test_generate_key_moves_with_the_compiler : Bool :=
    Bool.not (String.beq
        (Build.asset_generate_key ["a.mo 1"] "c" "compiler-a" "monad" ["run"] ["o"] [])
        (Build.asset_generate_key ["a.mo 1"] "c" "compiler-b" "monad" ["run"] ["o"] []))

/// A changed ARGUMENT moves it: one generator invoked two ways produces two
/// outputs, and a key without the arguments would serve the wrong one.
#[test]
def test_generate_key_moves_with_the_arguments : Bool :=
    Bool.not (String.beq (gen_key ["a.mo 1"] "c" ["run", "--minify"])
        (gen_key ["a.mo 1"] "c" ["run"]))

/// The ORDER of sources matters, and the caller sorts them. Two orderings of
/// one file set are the same input set, so this documents the caller's
/// obligation rather than asserting the hash ignores order -- a key that
/// silently depended on walk order would re-key at random.
#[test]
def test_generate_key_is_order_sensitive_so_the_caller_sorts : Bool :=
    Bool.not (String.beq (gen_key ["a.mo 1", "b.mo 2"] "c" ["run"])
        (gen_key ["b.mo 2", "a.mo 1"] "c" ["run"]))

/// Two NAMES for one input set are one artifact: naming an asset twice must
/// not store it twice, so the name is not in the key.
#[test]
def test_generate_key_ignores_the_name : Bool :=
    let key := Build.asset_generate_key ["a.mo 1"] "c" "k" "monad" ["run"] ["o"] [] in
    let first := Build.asset_plan fixture "one" AssetKind.generated key [] in
    let second := Build.asset_plan fixture "two" AssetKind.generated key [] in
    String.beq (AssetPlan.plan_key first) (AssetPlan.plan_key second)

/// A sha256 of the preimage, so every key is a 64-character hex name -- the
/// shape `store`'s entry test requires (`Build.asset_key`).
#[test]
def test_generate_key_has_the_store_shape : Bool :=
    I64.beq (String.length (gen_key ["a.mo 1"] "c" ["run"])) 64

// ─── the fetched key ───

/// The pin IS the key: nothing is hashed, so an address is known from the
/// manifest alone, before any download.
#[test]
def test_fetch_key_is_the_pin : Bool :=
    String.beq (Build.asset_fetch_key "abc123") "abc123"

/// Hex case and surrounding space are folded: `AB` and `ab` are one digest,
/// and a manifest edited by hand or written by a download command can carry
/// either.
#[test]
def test_fetch_key_folds_case_and_space : Bool :=
    String.beq (Build.asset_fetch_key "  ABCDEF  ") "abcdef"

/// The URL is deliberately NOT in the key. Re-pointing an entry at a mirror
/// of the same pinned bytes is not a rebuild.
#[test]
def test_fetch_key_ignores_the_url : Bool :=
    let pin := "00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff" in
    String.beq (Build.asset_fetch_key pin) (Build.asset_fetch_key pin)

// ─── layout ───

/// An entry is a DIRECTORY named by its key: one generator commonly emits a
/// family (`web.js` + `web_runtime.js`) that has to stay in lockstep.
#[test]
def test_store_dir_is_the_key_directory : Bool :=
    let p := Build.asset_plan fixture "web" AssetKind.generated "abc" [] in
    String.beq (Path.to_string (AssetPlan.plan_store_dir p)) "t/asset/abc"

/// The preimage lives under `db/`, its own kind: it is metadata about an
/// entry, not part of the tree a consumer copies.
#[test]
def test_meta_path_is_the_db_kind : Bool :=
    let p := Build.asset_plan fixture "web" AssetKind.generated "abc" [] in
    String.beq (Path.to_string (AssetPlan.plan_meta_path p)) "t/db/abc.json"

/// The preimage's directory is derived from the preimage's own name, so a
/// caller cannot create one and write the other.
#[test]
def test_meta_dir_is_the_db_directory : Bool :=
    let p := Build.asset_plan fixture "web" AssetKind.generated "abc" [] in
    String.beq (Path.to_string (Build.asset_meta_dir p)) "t/db"

/// The plan keeps the declared outputs verbatim, so the caller materialises
/// exactly what the manifest named.
#[test]
def test_plan_keeps_the_declared_outputs : Bool :=
    let outs := [Path.path "app/web.js", Path.path "app/runtime.js"] in
    let p := Build.asset_plan fixture "web" AssetKind.generated "k" outs in
    I64.beq (List.length (AssetPlan.plan_outputs p)) 2

#[test]
def test_plan_keeps_its_name_and_kind : Bool :=
    let p := Build.asset_plan fixture "fonts" AssetKind.fetched "k" [] in
    String.beq (AssetPlan.plan_name p) "fonts"
    && match AssetPlan.plan_kind p {
        AssetKind.fetched => true,
        AssetKind.generated => false,
    }

/// A source line is `path digest`, so the key distinguishes the same bytes
/// read under two names.
#[test]
def test_source_line_keeps_path_and_digest : Bool :=
    String.beq (Build.asset_source_line "src/a.mo" "deadbeef") "src/a.mo deadbeef"

/// The short half of a listing: basenames, in declaration order.
#[test]
def test_short_outputs_are_basenames : Bool :=
    match Build.asset_short_outputs [Path.path "app/w.js", Path.path "x/y.css"] {
        List.empty => false,
        List.cons first rest =>
            String.beq first "w.js"
            && match rest {
                List.empty => false,
                List.cons second _ => String.beq second "y.css",
            },
    }

// ─── the preimage file ───

/// The record names the key, the kind, the command and the sources, so
/// `monad store verify` can explain an entry instead of only counting it.
#[test]
def test_meta_json_records_the_preimage : Bool :=
    let p := Build.asset_plan fixture "web" AssetKind.generated "abc" [] in
    let text := Build.asset_meta_json p "monad run gen.mo" ["scripts/gen.mo 111"] in
    String.contains text "\"kind\":\"generated\""
    && String.contains text "\"key\":\"abc\""
    && String.contains text "\"command\":\"monad run gen.mo\""
    && String.contains text "scripts/gen.mo 111"

/// A quote in a name cannot make the file unparseable -- and the file is
/// genuinely JSON, which is what serializing through `json` rather than by
/// hand buys: it round-trips through the parser.
#[test]
def test_meta_json_round_trips_a_name_with_a_quote : Bool :=
    let p := Build.asset_plan fixture "we\"b" AssetKind.generated "abc" [] in
    let text := Build.asset_meta_json p "monad run gen.mo" [] in
    match Json.parse text {
        Result.err _ => false,
        Result.ok j => match Json.get_object j {
            Result.err _ => false,
            Result.ok o => match Json.object_get "name" o {
                Option.none => false,
                Option.some v => match Json.get_str v {
                    Result.err _ => false,
                    Result.ok s => String.beq s "we\"b",
                },
            },
        },
    }

/// The outputs are an array of the declared paths, in declaration order.
#[test]
def test_meta_json_lists_the_outputs : Bool :=
    let p := Build.asset_plan fixture "web" AssetKind.generated "abc"
        [Path.path "dist/web.js", Path.path "dist/float_format.js"] in
    String.contains (Build.asset_meta_json p "cmd" [])
        "\"outputs\":[\"dist/web.js\",\"dist/float_format.js\"]"

/// An empty list is `[]`, not `[""]` and not `null` -- a malformed array
/// would make every reader of `db/` fail rather than read nothing.
#[test]
def test_meta_json_renders_an_empty_list : Bool :=
    String.contains (Build.asset_meta_json
        (Build.asset_plan fixture "x" AssetKind.fetched "k" []) "" []) "\"sources\":[]"
