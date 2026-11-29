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
/// This module is NAMES AND ARITHMETIC ONLY -- every function is pure and no
/// path is opened. That is `build/src/store.mo`'s stated rule, for the same
/// reason: the naming rules are the part worth testing exhaustively, and they
/// are testable only while they are separable from I/O. The reading, running
/// and writing sit above, in `cli/src/main.mo`'s `monad asset`.
///
/// WHERE AN ENTRY LIVES. `target/asset/<key>/` holds the output TREE verbatim
/// -- a directory rather than a single file, since one generator commonly
/// emits a family that must stay in lockstep. `target/db/<key>.json` records
/// what the key was made of, which is the metadata half the plan's layout has
/// reserved since the store was designed and nothing has written.
use std::list {List.intercalate}
use std::sha256 {Sha256.hash}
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

/// The metadata file, as JSON text. Hand-rendered rather than through a
/// serializer because it is six flat fields and a `build` dependency on
/// `motes/json` would be a new edge in the compiler-source surface for one
/// file. Every value is string-escaped, so a name with a quote cannot make
/// the file unparseable.
pub def Build.asset_meta_json
    (p : AssetPlan) (command : String) (sources : List String) : String :=
    let shared : Shared AssetPlan := Shared.of p in
    String.concat_list [
        "{\n",
        "  \"name\": ", Build.json_str (AssetPlan.plan_name (Shared.get shared)), ",\n",
        "  \"kind\": ",
        Build.json_str (Build.asset_kind_name (AssetPlan.plan_kind (Shared.get shared))), ",\n",
        "  \"key\": ", Build.json_str (AssetPlan.plan_key (Shared.get shared)), ",\n",
        "  \"command\": ", Build.json_str command, ",\n",
        "  \"sources\": ", Build.json_str_list sources, ",\n",
        "  \"outputs\": ",
        Build.json_str_list (Build.path_strings (AssetPlan.plan_outputs (Shared.get shared))), "\n",
        "}\n",
    ]

def Build.asset_kind_name (k : AssetKind) : String :=
    match k {
        generated => "generated",
        fetched => "fetched",
    }

#[terminating]
def Build.path_strings (ps : List Path) : List String :=
    match ps {
        List.empty => List.empty,
        List.cons p rest => List.cons (Path.to_string p) (Build.path_strings rest)
    }

/// One JSON string, quotes and escapes included.
#[terminating]
pub def Build.json_str (s : String) : String :=
    String.concat_list ["\"", String.from_list (Build.json_escape (String.to_list s)), "\""]

#[terminating]
def Build.json_escape (bytes : List U8) : List U8 :=
    match bytes {
        List.empty => List.empty,
        List.cons b rest =>
            List.append (Build.json_escape_byte b) (Build.json_escape rest)
    }

def Build.json_escape_byte (b : U8) : List U8 :=
    if U8.beq b 34u8 then String.to_list "\\\""
    else if U8.beq b 92u8 then String.to_list "\\\\"
    else if U8.beq b 10u8 then String.to_list "\\n"
    else if U8.beq b 13u8 then String.to_list "\\r"
    else if U8.beq b 9u8 then String.to_list "\\t"
    else List.cons b List.empty

#[terminating]
pub def Build.json_str_list (xs : List String) : String :=
    match xs {
        List.empty => "[]",
        List.cons head rest =>
            String.concat_list ["[", Build.json_str head, Build.json_tail rest, "]"]
    }

#[terminating]
def Build.json_tail (xs : List String) : String :=
    match xs {
        List.empty => "",
        List.cons head rest =>
            String.concat_list [", ", Build.json_str head, Build.json_tail rest]
    }

/// Every output's basename, in declaration order -- what a `cached:` line or
/// `monad asset --list` shows a human. The full paths are in the plan; this
/// is the short half.
#[terminating]
pub def Build.asset_short_outputs (ps : List Path) : List String :=
    match ps {
        List.empty => List.empty,
        List.cons p rest =>
            List.cons (Build.basename_of (Path.to_string p)) (Build.asset_short_outputs rest)
    }

/// The last segment of a path. `Path.file_name` exists but answers an
/// `Option`; every output here has one, and an empty basename would only
/// mean the manifest named a directory, which the plan never asks about.
def Build.basename_of (s : String) : String :=
    match List.reverse (String.split s "/") {
        List.empty => s,
        List.cons head _rest => head
    }
