/// Weaver's provider table -- the providers a run may talk to, as DATA
/// rather than as a chain of `if name == "..."` branches. The built-in
/// entries live in `Providers.defaults` below; a run's actual table
/// comes from `~/.weaver/providers.toml` under `.weaver/providers.toml`
/// (`provider_file.mo`), which is seeded with these defaults and is
/// AUTHORITATIVE once it exists -- deleting an entry from it means that
/// provider is gone, which a fallback to the code table would quietly
/// undo.
///
/// Everything name-keyed lives here: the host, the key env var, the
/// wire, the preferred model name, the window the autocompact estimate
/// is a fraction of, and the output-budget ceiling. Model AVAILABILITY
/// still lives nowhere in this file: it comes from the provider's own
/// `/v1/models` (`catalog.mo`).
use shuttle::provider {ProviderConfig, Wire}
use std::map {Map, BTreeMap, BTreeMap.to_list}
use std::list {List.intercalate}
use weaver::catalog {Catalog.contains}
use parsec::number {parse_i64}

// ── the table's entry type ─────────────────────────────────────────────

/// One provider, as a configuration file spells it. Every field but
/// `name` and `base_url` has a default, so a hand-written entry can be
/// as short as a name and a host.
pub struct ProviderSpec {
    name : String,
    base_url : String,
    /// The environment variable holding this provider's key. "" means
    /// none (a local server that wants no auth at all).
    api_key_env : String := "",
    wire : Wire := Wire.openai,
    /// The name to TRY when no model is configured -- not an
    /// availability claim. `none` means the API list (or an explicit
    /// `--model`) has to decide.
    preferred_model : Option String := Option.none,
    /// Extra guidance for the "needs a model" error, when the provider
    /// has no preferred name. OpenRouter's names are vendor-qualified,
    /// which no single default could be right for.
    model_hint : Option String := Option.none,
    /// The window the autocompact estimate is a fraction of; `none`
    /// falls back to `Weaver.default_window_fallback`.
    context_window : Option I64 := Option.none,
    /// The `max_tokens` ceiling this provider accepts; `none` means no
    /// separate cap (Ollama's window is the limit).
    max_tokens_cap : Option I64 := Option.none,
    /// The cap weaver itself clamped to before 2026-11-14, raised on
    /// resume when the session's budget was weaver's own choice.
    legacy_max_tokens_cap : Option I64 := Option.none,
    thinking : Bool := false,
}

// ── the built-in defaults ──────────────────────────────────────────────

/// The scripted wire (`shuttle::wire::mock`) as a spec: offline runs and
/// the e2e tests. `base_url` is decorative -- the mock wire reads its
/// script file -- and the key env names a var nothing sets.
pub def Providers.mock_spec : ProviderSpec :=
    { name := "mock", base_url := "mock", api_key_env := "WEAVER_UNUSED_KEY", wire := Wire.mock }

/// The providers weaver ships with. `ollama` is a local daemon
/// (plaintext, no key by default); `mistral`, `openrouter` and `nebius`
/// are OpenAI-compatible hosted vendors; `anthropic` is the one live
/// entry on `Wire.anthropic`; `mock` is the offline scripted wire.
///
/// `preferred_model` values are names to TRY, never availability claims:
/// model names churn faster than this file, which is exactly why
/// `/model` fetches the API's own list.
///
/// `nebius` has no preferred model on purpose. Its catalogue is large and
/// its names are not a fixed family prefix, so a guessed default would be
/// a name that does not exist; `/provider nebius` fetches the list
/// instead, exactly as OpenRouter does.
/// One def per entry, each with its declared type. A bare struct literal in
/// a `List` element position is the shape AGENTS.md warns about: the Rust
/// host cannot infer it (`cannot infer the type of `{ .. }``), so the corpus
/// check fails on a file the self-hosted compiler accepts. Naming each entry
/// also gives its defaults a place to be read.
pub def Providers.ollama_spec : ProviderSpec :=
    { name := "ollama", base_url := "http://localhost:11434", api_key_env := "OLLAMA_API_KEY",
        preferred_model := Option.some "qwen2.5-coder", context_window := Option.some 32768 }

pub def Providers.mistral_spec : ProviderSpec :=
    { name := "mistral", base_url := "https://api.mistral.ai", api_key_env := "MISTRAL_API_KEY",
        preferred_model := Option.some "mistral-large-latest", context_window := Option.some 128000,
        max_tokens_cap := Option.some 16384, legacy_max_tokens_cap := Option.some 8192 }

pub def Providers.openrouter_spec : ProviderSpec :=
    { name := "openrouter", base_url := "https://openrouter.ai/api", api_key_env := "OPENROUTER_API_KEY",
        model_hint := Option.some "vendor-qualified, e.g. mistralai/mistral-large",
        context_window := Option.some 128000,
        max_tokens_cap := Option.some 16384, legacy_max_tokens_cap := Option.some 8192 }

pub def Providers.nebius_spec : ProviderSpec :=
    { name := "nebius", base_url := "https://api.studio.nebius.ai", api_key_env := "NEBIUS_API_KEY",
        model_hint := Option.some "one of the provider's own model ids, e.g. from /provider nebius",
        context_window := Option.some 128000, max_tokens_cap := Option.some 16384 }

pub def Providers.anthropic_spec : ProviderSpec :=
    { name := "anthropic", base_url := "https://api.anthropic.com", api_key_env := "ANTHROPIC_API_KEY",
        wire := Wire.anthropic, preferred_model := Option.some "claude-opus-5",
        context_window := Option.some 200000, max_tokens_cap := Option.some 16384,
        legacy_max_tokens_cap := Option.some 8192 }

pub def Providers.defaults : List ProviderSpec :=
    [Providers.ollama_spec, Providers.mistral_spec, Providers.openrouter_spec,
        Providers.nebius_spec, Providers.anthropic_spec, Providers.mock_spec]

/// The configured provider names, for `/providers keys` to walk.
pub def Providers.keys_of_table (table : BTreeMap String ProviderSpec) : List String :=
    Providers.names table

/// The keys of an `[api_keys]` table, in name order -- the plaintext
/// warning names them, never their values.
pub def Providers.names_of_keys (keys : BTreeMap String String) : List String :=
    List.map key_name (BTreeMap.to_list keys)

def key_name (kv : Pair String String) : String :=
    match kv { Pair.pair k _ => k }

/// The built-in table, keyed by name.
pub def Providers.default_table : BTreeMap String ProviderSpec :=
    Providers.table_of Providers.defaults BTreeMap.empty

#[partial]
pub def Providers.table_of (specs : List ProviderSpec) (acc : BTreeMap String ProviderSpec) : BTreeMap String ProviderSpec :=
    match specs {
        List.empty => acc,
        List.cons s rest => Providers.table_of rest (Map.insert s.name s acc),
    }

// ── reading the table ──────────────────────────────────────────────────

pub def Providers.find (name : String) (table : BTreeMap String ProviderSpec) : Option ProviderSpec :=
    Map.lookup name table

/// Every configured provider's name, in key order -- `/provider` with no
/// argument lists these, and an error message names them.
pub def Providers.names (table : BTreeMap String ProviderSpec) : List String :=
    List.map spec_name (BTreeMap.to_list table)

def spec_name (kv : Pair String ProviderSpec) : String :=
    match kv { Pair.pair k _ => k }

/// ` (a, b, c)` -- the configured names, for an error message that tells
/// the user what IS available instead of only what is not.
pub def Providers.name_list (table : BTreeMap String ProviderSpec) : String :=
    String.concat " (" (String.concat (List.intercalate ", " (Providers.names table)) ")")

/// `unknown provider: <name> (ollama, mistral, ...)` -- the one message
/// every name lookup failure produces.
pub def Providers.unknown (name : String) (table : BTreeMap String ProviderSpec) : String :=
    String.concat "unknown provider: " (String.concat name (Providers.name_list table))

/// The config a spec describes, for an explicit model name. `max_tokens`
/// starts at shuttle's conservative 512: the interactive default is
/// applied later by `main.effective_cfg`, which is what keeps a settings
/// file's budget and weaver's own default distinguishable
/// (`max_tokens_auto`).
pub def Providers.config_of (spec : ProviderSpec) (model : String) : ProviderConfig :=
    Providers.config_keyed spec model Option.none

/// `config_of` with the `[api_keys]` entry for this provider, which lands
/// as the DIRECT key and so beats `api_key_env` at send time (Design 8:
/// the file entry is the more deliberate act).
pub def Providers.config_keyed (spec : ProviderSpec) (model : String) (key : Option String) : ProviderConfig :=
    let c : ProviderConfig := {
        base_url := spec.base_url,
        model := model,
        api_key_env := spec.api_key_env,
        api_key := key,
        max_tokens := 512,
        wire := spec.wire,
        thinking := spec.thinking,
        max_tokens_auto := true,
        effort := Option.none,
    } in
    c

/// The scripted wire as a config: what `Weaver.mock_config` used to
/// build by hand, now derived from the table's own entry so the two
/// cannot drift.
pub def Weaver.mock_config (model : String) : ProviderConfig :=
    Providers.config_of Providers.mock_spec model

/// The interactive agent's output budget. shuttle's presets keep their
/// conservative 512 for the headless CLI; a complex coding turn writes a
/// whole source file in one `tool_use` block (or a compaction summary
/// that is refused when truncated), so 4k cut large edits off mid-block.
pub def Weaver.default_max_tokens : I64 := 16384

/// The session's model-call budget. A turn is one model call, and a
/// tool-using turn makes several: a complex change (read, edit, test,
/// fix across many files) spends hundreds. `/budget` raises it mid-session.
pub def Weaver.default_max_turns : I64 := 500

/// The window a provider's entry falls back to when it names none. No
/// provider API reports a window, so this is a conservative default, not
/// a claim: a too-large window means autocompact never fires before the
/// provider truncates. `context_window` in settings overrides it.
pub def Weaver.default_window_fallback : I64 := 128000

/// The context window the autocompact estimate is a fraction of, from
/// the provider's own entry. A provider the table does not know gets the
/// fallback rather than an error: the window is an estimate, and
/// `Provider.send` is what decides whether the provider is real.
pub def Weaver.default_window (spec : ProviderSpec) : I64 :=
    match spec.context_window {
        Option.some n => n,
        Option.none => Weaver.default_window_fallback,
    }

/// The name to TRY when none is configured -- not an availability claim.
/// A provider with neither a preferred name nor a hint is a plain
/// "needs a model"; one with a hint says what kind of name it wants.
pub def Weaver.preferred_model (spec : ProviderSpec) : Result String String :=
    match spec.preferred_model {
        Option.some m => Result.ok m,
        Option.none => Result.err (String.concat spec.name (String.concat " needs a model"
            (match spec.model_hint {
                Option.some h => String.concat " (" (String.concat h ")"),
                Option.none => "",
            }))),
    }

/// Resolve a provider name to a config, keeping the model name given
/// ("" falls back to the preferred name).
pub def Weaver.preset (table : BTreeMap String ProviderSpec) (keys : BTreeMap String String) (provider : String) (model : String) : Result String ProviderConfig :=
    if Bool.not (String.is_empty model) then Weaver.config_for table keys provider model
    else match Providers.find provider table {
        Option.none => Result.err (Providers.unknown provider table),
        Option.some spec => match Weaver.preferred_model spec {
            Result.err e => Result.err e,
            Result.ok m => Weaver.config_for table keys provider m,
        },
    }

/// The model string startup hands `Weaver.preset`, from where each name
/// came from. An explicit `-m` wins outright. Without one, the settings
/// file's model applies ONLY to the provider it was configured for: a
/// `-p` flag naming a different provider must not inherit it -- an
/// ollama model name sent to mistral is a 400 invalid_model, not a
/// preference. `settings_provider` is the provider the settings model
/// belongs to (the no-flag resolution, default floor included), so a
/// `-p` naming that same provider keeps the model. A dropped settings
/// model reaches `preset` as "", which falls back to the NEW provider's
/// own preferred name -- the same re-resolution `/provider` does
/// mid-session.
pub def Weaver.startup_model (settings_model : Option String) (model_flag : String)
    (provider_flag : String) (provider : String) (settings_provider : String) : String :=
    if Bool.not (String.is_empty model_flag) then model_flag
    else match settings_model {
        Option.none => "",
        Option.some m =>
            if String.is_empty provider_flag || String.beq provider settings_provider
            then m
            else "",
    }

/// A config for an explicit model name, with NO default substitution --
/// the shape `/provider` and `/model` need before a model is chosen. The
/// `[api_keys]` entry for the provider rides along as the direct key.
pub def Weaver.config_for (table : BTreeMap String ProviderSpec) (keys : BTreeMap String String) (provider : String) (model : String) : Result String ProviderConfig :=
    match Providers.find provider table {
        Option.none => Result.err (Providers.unknown provider table),
        Option.some spec => Result.ok (Providers.config_keyed spec model (Map.lookup provider keys)),
    }

/// The provider a config belongs to, matched on the table's `base_url`.
/// A resumed session keeps the saved vendor's config while this run's
/// CLI names its own provider; the session's wire -- not the flag -- is
/// what answers requests, so it decides the label, the catalogue's owner
/// and the key it resolves. `fallback` answers a config this table did
/// not build (a hand-written session file, a base_url a user changed).
///
/// Two entries sharing a `base_url` is a configuration error the table
/// cannot see; the FIRST in key order wins, deterministically, so a
/// resumed session at least always lands on the same one.
pub def Weaver.provider_of (table : BTreeMap String ProviderSpec) (fallback : String) (cfg : ProviderConfig) : String :=
    match spec_with_url cfg.base_url (BTreeMap.to_list table) {
        Option.some n => n,
        Option.none => fallback,
    }

#[partial]
def spec_with_url (url : String) (entries : List (Pair String ProviderSpec)) : Option String :=
    match entries {
        List.empty => Option.none,
        List.cons kv rest =>
            match kv {
                Pair.pair name spec =>
                    if String.beq spec.base_url url then Option.some name else spec_with_url url rest,
            },
    }

/// The model a fetched catalogue implies: the preferred name when it is
/// listed, else the first listed name, else the preference (an empty
/// list cannot choose).
pub def Weaver.model_for (spec : ProviderSpec) (models : List String) : Result String String :=
    match Weaver.preferred_model spec {
        Result.ok p =>
            if Catalog.contains p models
            then Result.ok p
            else Result.ok (first_listed p models),
        Result.err e =>
            if provider_list_empty models
            then Result.err e
            else Result.ok (first_listed "" models),
    }

def first_listed (fallback : String) (models : List String) : String :=
    match models {
        List.empty => fallback,
        List.cons m _ => m,
    }

def provider_list_empty (models : List String) : Bool :=
    match models {
        List.empty => true,
        List.cons _ _ => false,
    }

// ── the output budget's provider ceiling ────────────────────────────────

/// `cfg` with a different direct key. A def rather than an inline
/// `{ cfg with ... }`: a struct literal inside an `IO` do-block is a
/// parse error (see the parser bug plan).
pub def Weaver.with_api_key (cfg : ProviderConfig) (key : Option String) : ProviderConfig :=
    let out : ProviderConfig := { cfg with api_key := key } in
    out

/// The `max_tokens` ceiling a provider accepts, from its own entry. These
/// are conservative provider FLOORS, not per-model maxima: hosted vendors
/// 400 on a request above the model's limit (and the loop does not retry
/// a 4xx), so a value every current model accepts is safer than a bigger
/// one that fails. 16384, not 8192: a reasoning model spends output
/// tokens before it writes anything, and 8192 cut a plan-writing turn off
/// at the preamble (measured 2026-11-14 -- seven turns, each exactly 8192
/// output tokens, no tool call). `max_tokens_reclamp` handles a model with
/// a lower limit. `none` means no separate cap (Ollama's window is the
/// limit; the mock fixtures set tiny budgets and must never be raised).
pub def Weaver.output_cap (spec : ProviderSpec) : Option I64 :=
    spec.max_tokens_cap

/// `output_cap` for a NAME and a table: `none` for a provider the table
/// does not know, which is what every "no separate cap" caller wants.
pub def Weaver.output_cap_opt (table : BTreeMap String ProviderSpec) (provider : String) : Option I64 :=
    match Providers.find provider table {
        Option.none => Option.none,
        Option.some spec => spec.max_tokens_cap,
    }

/// The caps weaver clamped to before 2026-11-14. A saved session that
/// carries one of these was almost certainly weaver's own default (the
/// config records `max_tokens_auto` for certainty), so it is raised on
/// resume instead of pinning the old ceiling.
pub def Weaver.legacy_output_cap (spec : ProviderSpec) : Option I64 :=
    spec.legacy_max_tokens_cap

def clamp_with_note (provider : String) (cfg : ProviderConfig) (cap : I64) : Pair ProviderConfig (Option String) :=
    let capped : ProviderConfig := { cfg with max_tokens := cap } in
    let note : String := String.concat_list ["max_tokens ", I64.to_string cfg.max_tokens,
        " clamped to ", I64.to_string cap, " (", provider, ")"] in
    Pair.pair capped (Option.some note)

/// `cfg` with `max_tokens` clamped to the provider's ceiling (never up),
/// and the note to show when it changed. A provider the table does not
/// know has no cap: refusing to clamp is the safe direction.
pub def Weaver.clamp_cfg (spec : Option ProviderSpec) (provider : String) (cfg : ProviderConfig) : Pair ProviderConfig (Option String) :=
    match spec {
        Option.none => Pair.pair cfg Option.none,
        Option.some s => match Weaver.output_cap s {
            Option.none => Pair.pair cfg Option.none,
            Option.some cap =>
                if Bool.not (I64.gt cfg.max_tokens cap)
                then Pair.pair cfg Option.none
                else clamp_with_note provider cfg cap,
        },
    }

/// The default output budget for a provider: weaver's 16384, lowered to
/// the provider's ceiling so an untouched default never trips the clamp
/// note (the note is for a value the user actually chose).
pub def Weaver.default_tokens_for (spec : Option ProviderSpec) : I64 :=
    match spec {
        Option.none => Weaver.default_max_tokens,
        Option.some s => match Weaver.output_cap s {
            Option.none => Weaver.default_max_tokens,
            Option.some cap => if I64.lt cap Weaver.default_max_tokens then cap else Weaver.default_max_tokens,
        },
    }

// ── the output limit a provider names in a 400 ─────────────────────────

#[partial]
def digit_at (s : String) (i : I64) : Bool :=
    let c : String := String.slice s i 1 in
    Bool.and (Bool.not (String.is_empty c)) (String.contains "0123456789" c)

#[partial]
def take_digits (s : String) (i : I64) (acc : String) : Pair I64 String :=
    if digit_at s i
    then take_digits s (i + 1) (String.concat acc (String.slice s i 1))
    else Pair.pair i acc

/// The first integer at or after byte `from`.
#[partial]
def int_from (s : String) (from : I64) : Option I64 :=
    if I64.lt (String.length s) (from + 1) then Option.none
    else if digit_at s from
    then match take_digits s from "" {
        Pair.pair _ digits => parse_i64 digits,
    }
    else int_from s (from + 1)

def int_after (marker : String) (s : String) : Option I64 :=
    match String.index_of s marker {
        Option.none => Option.none,
        Option.some i => int_from s (i + String.length marker),
    }

def bound_limit (n : I64) : Option I64 :=
    if Bool.and (I64.gt n 15) (I64.lt n 1000001) then Option.some n else Option.none

/// The output-token limit named by a provider's 400 body, when it names
/// one. Two live shapes (2026-11-11/14):
///   `max_tokens: 8192 > 4096, which is the maximum allowed number of ...`
///   `max_tokens (409600) exceeds model's maximum`
/// The second carried no number; 8192 (the old floor) is the conservative
/// answer there. Anything else is `none` -- this only ever LOWERS a budget.
pub def Weaver.max_tokens_limit_of (message : String) : Option I64 :=
    if Bool.not (String.contains message "max_tokens") then Option.none
    else match int_after "> " message {
        Option.some n => bound_limit n,
        Option.none => match int_after "maximum (" message {
            Option.some n => bound_limit n,
            Option.none => match int_after "at most " message {
                Option.some n => bound_limit n,
                Option.none => match int_after "maximum is " message {
                    Option.some n => bound_limit n,
                    Option.none =>
                        if String.contains message "maximum" then Option.some 8192 else Option.none,
                },
            },
        },
    }

/// A one-shot re-clamp: when a provider error names a limit below the
/// session's budget, the new budget and the note to print. Never raises.
pub def Weaver.max_tokens_reclamp (cfg : ProviderConfig) (msg : String) : Option (Pair I64 String) :=
    match Weaver.max_tokens_limit_of msg {
        Option.none => Option.none,
        Option.some n =>
            if Bool.and (I64.lt n cfg.max_tokens) (I64.gt n 15)
            then
                let note : String := String.concat_list ["output budget lowered to ",
                    I64.to_string n, " (the provider's limit); retrying the turn once"] in
                Option.some (Pair.pair n note)
            else Option.none,
    }

/// A resumed session's saved budget: raise weaver's own LEGACY cap to
/// today's default; leave anything a user or a provider limit chose
/// (`max_tokens_auto = false`).
pub def Weaver.migrate_max_tokens (spec : Option ProviderSpec) (provider : String) (cfg : ProviderConfig) : Pair ProviderConfig (Option String) :=
    match spec {
        Option.none => Pair.pair cfg Option.none,
        Option.some s => match Weaver.legacy_output_cap s {
            Option.none => Pair.pair cfg Option.none,
            Option.some legacy =>
                if Bool.and cfg.max_tokens_auto (I64.beq cfg.max_tokens legacy)
                then
                    let next : I64 := Weaver.default_tokens_for spec in
                    if I64.gt next legacy
                    then
                        let updated : ProviderConfig := { cfg with max_tokens := next } in
                        let note : String := String.concat "max_tokens "
                            (String.concat (I64.to_string legacy)
                                (String.concat " raised to "
                                    (String.concat (I64.to_string next) " (weaver's newer default)"))) in
                        Pair.pair updated (Option.some note)
                    else Pair.pair cfg Option.none
                else Pair.pair cfg Option.none,
        },
    }
