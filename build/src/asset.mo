/// Assets: content the toolchain produces or fetches, addressed by its inputs.
///
/// An ASSET is what neither `[[bin]]` nor `[[script]]` can express: something
/// that is not a compiled program and not a source file, yet still has to be
/// regenerated when its inputs change and must not be hand-copied. The
/// motivating set is the web profile's three JavaScript files -- `web.js`,
/// `web_runtime.js` and `float_format.js` -- which are rendered from the
/// toolchain, are inputs to a deploy, and go stale silently if a project
/// keeps its own copy.
///
/// TWO KEYS, AND WHY THE DISTINCTION IS THE WHOLE DESIGN.
///
///   * A `generated` asset is addressed by its INPUTS: the source, the mote's
///     compile closure, the compiler, the generator command line, and any
///     declared `inputs` files. It cannot be addressed by its bytes, because
///     learning those bytes is exactly what running the generator does --
///     an address you can only compute by doing the work is not an address.
///
///   * A `fetched` asset is addressed by CONTENT: the manifest pins a
///     `sha256`, and that pin IS the key. Nothing is downloaded to learn it,
///     which is what makes a fetch verifiable before it happens. An unpinned
///     URL is refused at parse time (`Mote.asset_target_sourced`) rather than
///     stored, because bytes under an address they do not determine are the
///     one thing this store must never hold.
///
/// This module is NAMES, ARITHMETIC AND TEXT ONLY -- every function is pure and
/// no path is opened. That is `build/src/store.mo`'s stated rule, for the same
/// reason: the naming rules are the part worth testing exhaustively, and they
/// are testable only while they are separable from I/O. The reading, running
/// and writing sit above, in `cli/src/main.mo`'s `monad asset`.
///
/// WHERE AN ENTRY LIVES. `target/asset/<key>/` holds the output TREE verbatim
/// -- a directory rather than a single file, since one generator commonly
/// emits a family that must stay in lockstep. `target/db/<key>.json` records
/// what the key was made of, which is the metadata half the plan's layout has
/// reserved since the store was designed and nothing had written.
use std::list {List.intercalate}
use std::sha256 {Sha256.hash}
use json::json {Json}
use build::store {Build.store_asset_dir, Build.store_entry_root_named}

/// Which of the two address formulas applies. Carried through the plan so a
/// caller never has to re-ask "was this the generated one or the fetched
/// one" -- that question is answered once, where the manifest is read.
pub type AssetKind {
    generated,
    fetched,
}

open AssetKind {generated, fetched}

/// One asset's identity and where it goes: everything a verb needs, with no
/// I/O implied. `key` is the store address; `outputs` are the paths the
/// caller materialises relative to `target/asset/<key>/`.
pub struct AssetPlan {
    /// The `[[asset]] name` -- the verb argument and the `db/` slug.
    name : String,
    kind : AssetKind,
    /// The content address (fetched) or input hash (generated). 64 hex chars
    /// by construction, which is what `store`'s entry shape test requires.
    key : String,
    /// Declared output paths, as spelled in the manifest (already joined onto
    /// the manifest's directory by `lang::mote`).
    outputs : List Path,
    /// `<target-dir>/asset/<key>`, where the tree is stored.
    store_dir : Path,
    /// `<target-dir>/db/<key>.json`, the key's preimage.
    meta_path : Path,
}

pub def AssetPlan.plan_name (p : AssetPlan) : String := p.name

pub def AssetPlan.plan_kind (p : AssetPlan) : AssetKind := p.kind

pub def AssetPlan.plan_key (p : AssetPlan) : String := p.key

pub def AssetPlan.plan_outputs (p : AssetPlan) : List Path := p.outputs

pub def AssetPlan.plan_store_dir (p : AssetPlan) : Path := p.store_dir

pub def AssetPlan.plan_meta_path (p : AssetPlan) : Path := p.meta_path

/// The `fetched` key: the pin, and nothing else.
///
/// Two entries with the same pinned bytes are the same asset whatever URL
/// they came from, so the URL is deliberately NOT in the key -- a mirror that
/// moved does not invalidate anything, and re-pointing at a mirror is not a
/// rebuild. The pin is already a sha256 of the bytes, so it is used directly
/// rather than hashed again: hashing a hash would make the address
/// unguessable from the manifest, which is the property a fetch needs.
///
/// Lowercased, because manifest pins are written by hand or by a download
/// command and `AB` and `ab` are the same digest. Hex case folding is
/// spelled out because there is no `String.to_lower` in the prelude, and the
/// alphabet here is only ever `[0-9a-f]`.
pub def Build.asset_fetch_key (pinned : String) : String :=
    String.from_list (Build.hex_lower (String.to_list (String.trim pinned)))

#[terminating]
def Build.hex_lower (bytes : List U8) : List U8 :=
    match bytes {
        List.empty => List.empty,
        List.cons b rest =>
            List.cons (if U8.lt 64u8 b && U8.lt b 91u8 then U8.add b 32u8 else b)
                (Build.hex_lower rest)
    }

/// The `generated` key: every input that can change the output, and no input
/// that cannot.
///
/// `sources` is one line per input file (`path` and content digest), sorted
/// by the caller so that directory-walk order cannot move the key. `closure`
/// is the mote's compile digest, `compiler` the running compiler's -- the same
/// pair `Build.artifact_key` uses, for the same reason: editing either must
/// invalidate everything built from it.
///
/// The command line IS in the key. A generator invoked with different
/// arguments produces different bytes from the same source, so a key without
/// it would serve the other invocation's output.
///
/// The `[[asset]]` name is NOT in the key, deliberately: two names for one
/// generator and one input set are one artifact, and naming it twice must not
/// compile it twice. (The name reaches nothing else either -- it is a verb and
/// a `db/` slug, exactly as `Build.store_path`'s slug is.)
pub def Build.asset_generate_key
    (sources : List String) (closure : String) (compiler : String)
    (command : String) (args : List String) (outputs : List String) (inputs : List String)
    : String :=
    Sha256.hash (List.intercalate "\n" [
        "asset/v1",
        List.intercalate "\n" sources,
        closure,
        compiler,
        command,
        List.intercalate " " args,
        List.intercalate "\n" outputs,
        List.intercalate "\n" inputs,
    ])

/// A file's contribution to the key: its path and its content digest.
///
/// The path is in it because two generators reading the same bytes at
/// different names are different programs (an include by name, a basename
/// written into an output). The digest is the content; `build::hash`'s
/// `file_digest` produces it.
pub def Build.asset_source_line (path : String) (digest : String) : String :=
    String.concat path (String.concat " " digest)

/// `<target-dir>/asset` -- the kind directory, spelled through `store` so
/// there is one answer to "where does a kind live".
pub def Build.asset_root (target_dir : Path) : Path :=
    Build.store_asset_dir target_dir

/// The whole plan for one asset, once its key is known.
///
/// `db/` is deliberately its OWN kind directory rather than living inside
/// `asset/<key>/`: it is metadata about an entry, not part of the tree a
/// consumer copies, and `gc` treats the two differently (a `db/` file with no
/// entry beside it is junk; an entry with no `db/` file is still usable, just
/// harder to explain).
pub def Build.asset_plan
    (target_dir : Path) (name : String) (kind : AssetKind) (key : String)
    (outputs : List Path) : AssetPlan :=
    { name := name,
        kind := kind,
        key := key,
        outputs := outputs,
        store_dir := Build.store_asset_dir_at target_dir key,
        meta_path := Build.asset_meta_path target_dir key }

/// `<target-dir>/asset/<key>`: the tree, per key.
pub def Build.store_asset_dir_at (target_dir : Path) (key : String) : Path :=
    Path.child_under (Build.store_asset_dir target_dir) key

/// `<target-dir>/db/<key>.json`: the preimage, per key.
pub def Build.asset_meta_path (target_dir : Path) (key : String) : Path :=
    Path.child_under (Build.store_entry_root_named target_dir "db")
        (String.concat key ".json")

/// `<target-dir>/db`, the directory the preimage lives in. Derived from the
/// preimage's own name so the two cannot disagree, and named here rather than
/// at the call site because every other path rule in this feature is.
pub def Build.asset_meta_dir (plan : AssetPlan) : Path :=
    Path.directory (AssetPlan.plan_meta_path plan)

/// The preimage, as JSON text.
///
/// Built with `json`'s `Json.to_string` rather than by hand: a name is
/// arbitrary text, so the escaping rules are the serializer's business and a
/// hand-rolled escaper is one missed case away from writing a file no reader
/// can parse. Keys come out in `BTreeMap` order, so the bytes are
/// deterministic and a test can assert on them.
///
/// `command` is the generator's command line (`generated`) or the source URL
/// (`fetched`); `sources` are the input lines the key was made from, empty for
/// a fetch, whose key IS its pin.
pub def Build.asset_meta_json
    (p : AssetPlan) (command : String) (sources : List String) : String :=
    // `AssetPlan` is `Copy`, so the accessors read it directly; there is no
    // borrow to launder through a `Shared` wrapper any more.
    Json.to_string (Json.make_object_pairs [
        Pair.pair "name" (Json.make_str (AssetPlan.plan_name p)),
        Pair.pair "kind"
            (Json.make_str (Build.asset_kind_name (AssetPlan.plan_kind p))),
        Pair.pair "key" (Json.make_str (AssetPlan.plan_key p)),
        Pair.pair "command" (Json.make_str command),
        Pair.pair "outputs" (Build.asset_json_outputs (AssetPlan.plan_outputs p)),
        Pair.pair "sources" (Json.make_array (List.map Json.make_str sources)),
    ])

/// The declared outputs as a JSON array, in declaration order.
def Build.asset_json_outputs (ps : List Path) : Json :=
    Json.make_array (List.map (fn (p : Path) => Json.make_str (Path.to_string p)) ps)

def Build.asset_kind_name (k : AssetKind) : String :=
    match k {
        generated => "generated",
        fetched => "fetched",
    }

/// Every output's basename, in declaration order -- what a `cached:` line or
/// `monad asset --list` shows a human. The full paths are in the plan; this
/// is the short half.
#[terminating]
pub def Build.asset_short_outputs (ps : List Path) : List String :=
    match ps {
        List.empty => List.empty,
        List.cons p rest =>
            List.cons (Path.file_name p) (Build.asset_short_outputs rest)
    }
