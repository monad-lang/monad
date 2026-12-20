/// The provider TABLE: its built-in entries, the name lookups every
/// consumer goes through, and the catalogue-driven model choice. The API
/// list is the authority for availability, so the only pinned names are
/// the PREFERENCES used when no list is available.
///
/// This file also pins each shipped entry's host, env var, window and
/// cap VERBATIM: `providers.toml` is seeded from `Providers.defaults`,
/// so a change here silently moves what every existing install talks to.
use weaver::providers {
    ProviderSpec, Providers.defaults, Providers.default_table, Providers.find, Providers.names,
    Providers.unknown, Providers.config_of, Providers.mock_spec, Providers.table_of,
    Weaver.preset, Weaver.preferred_model, Weaver.config_for, Weaver.model_for, Weaver.provider_of,
    Weaver.default_max_tokens, Weaver.default_max_turns, Weaver.default_window,
    Weaver.default_window_fallback, Weaver.output_cap, Weaver.output_cap_opt, Weaver.clamp_cfg,
    Weaver.max_tokens_limit_of, Weaver.max_tokens_reclamp, Weaver.migrate_max_tokens, Weaver.mock_config,
    Weaver.startup_model,
}
use weaver::provider_file {
    ProviderFile.parse, ProviderFile.resolve, ProviderFile.render_defaults, ProviderFile.specs_table,
    ProviderFile.spec_table, ProviderFile.specs_of, ProviderFile.render_spec_entry, ProviderFile.loaded_of,
    LoadedProviders, LoadedProviders.of_text,
}
use weaver::catalog {Catalog.contains, Catalog.note, Catalog.render, Catalog.max_shown}
use weaver::error {WeaverError}
use shuttle::provider {ProviderConfig, Wire}
use std::map {BTreeMap, BTreeMap.to_list}
use std::list {List.all}

/// The default table, for the tests that exercise a named lookup.
def tbl : BTreeMap String ProviderSpec := Providers.default_table

def spec_of (name : String) : ProviderSpec :=
    match Providers.find name tbl { Option.some s => s, Option.none => Providers.mock_spec }

#[test]
def test_preferred_defaults_are_the_documented_names : Bool :=
    (match Weaver.preferred_model (spec_of "mistral") {
        Result.ok m => String.beq m "mistral-large-latest",
        Result.err _ => false,
    })
        && (match Weaver.preferred_model (spec_of "anthropic") {
            Result.ok m => String.beq m "claude-opus-5",
            Result.err _ => false,
        })
        && (match Weaver.preferred_model (spec_of "ollama") {
            Result.ok m => String.beq m "qwen2.5-coder",
            Result.err _ => false,
        })

#[test]
def test_provider_of_follows_the_config_not_the_flag : Bool :=
    // A session resumed under the wrong flag still talks to the vendor
    // its saved config names -- and the catalogue must be keyed by it.
    match Weaver.config_for tbl BTreeMap.empty "mistral" "mistral-large-latest" {
        Result.err _ => false,
        Result.ok cfg => String.beq (Weaver.provider_of tbl "ollama" cfg) "mistral",
    }

#[test]
def test_provider_of_keeps_an_unknown_config_name : Bool :=
    let cfg : ProviderConfig := {
        base_url := "https://example.test",
        model := "m",
        api_key_env := "K",
        max_tokens := 8,
        wire := Wire.openai,
        thinking := false,
    } in
    String.beq (Weaver.provider_of tbl "ollama" cfg) "ollama"

#[test]
def test_openrouter_has_no_preferred_name : Bool :=
    match Weaver.preferred_model (spec_of "openrouter") {
        Result.err _ => true,
        Result.ok _ => false,
    }

/// Nebius, like OpenRouter, ships no preferred model: its catalogue is
/// large and its names are not a fixed family prefix, so a guessed
/// default would be a name that does not exist.
#[test]
def test_nebius_has_no_preferred_name_either : Bool :=
    (match Weaver.preferred_model (spec_of "nebius") {
        Result.err e => String.contains e "nebius needs a model",
        Result.ok _ => false,
    })
        && (match Weaver.model_for (spec_of "nebius") ["Qwen/Qwen3-235B-A22B", "meta-llama/Llama-3.3-70B-Instruct"] {
            Result.ok m => String.beq m "Qwen/Qwen3-235B-A22B",
            Result.err _ => false,
        })

#[test]
def test_model_for_prefers_the_listed_default : Bool :=
    match Weaver.model_for (spec_of "mistral") ["mistral-small-latest", "mistral-large-latest"] {
        Result.ok m => String.beq m "mistral-large-latest",
        Result.err _ => false,
    }

#[test]
def test_model_for_falls_back_to_the_first_listed : Bool :=
    match Weaver.model_for (spec_of "mistral") ["codestral-latest", "mistral-small-latest"] {
        Result.ok m => String.beq m "codestral-latest",
        Result.err _ => false,
    }

#[test]
def test_model_for_uses_the_preference_for_an_empty_list : Bool :=
    match Weaver.model_for (spec_of "mistral") [] {
        Result.ok m => String.beq m "mistral-large-latest",
        Result.err _ => false,
    }

/// OpenRouter's no-preference error only applies when the API answered
/// with nothing; a fetched list supplies the choice.
#[test]
def test_model_for_openrouter_takes_the_first_listed : Bool :=
    match Weaver.model_for (spec_of "openrouter") ["mistralai/mistral-large", "openai/gpt-5"] {
        Result.ok m => String.beq m "mistralai/mistral-large",
        Result.err _ => false,
    }

#[test]
def test_model_for_openrouter_without_a_list_still_errors : Bool :=
    match Weaver.model_for (spec_of "openrouter") [] {
        Result.err _ => true,
        Result.ok _ => false,
    }

#[test]
def test_config_for_leaves_the_model_alone : Bool :=
    match Weaver.config_for tbl BTreeMap.empty "openrouter" "vendor/model" {
        Result.ok cfg => String.beq cfg.model "vendor/model"
            && (match cfg.wire { Wire.openai => true, _ => false }),
        Result.err _ => false,
    }

// ── the built-in entries themselves ───────────────────────────────────

/// The shipped hosts, env vars and windows, pinned verbatim. These are
/// what `providers.toml` is seeded with, so a typo here (or a moved
/// port) is what every fresh install would talk to.
#[test]
def test_builtin_entries_are_the_shipped_values : Bool :=
    (match Providers.find "ollama" tbl {
        Option.some s => String.beq s.base_url "http://localhost:11434"
            && String.beq s.api_key_env "OLLAMA_API_KEY"
            && (match s.context_window { Option.some n => n == 32768i64, Option.none => false }),
        Option.none => false,
    })
        && (match Providers.find "mistral" tbl {
            Option.some s => String.beq s.base_url "https://api.mistral.ai"
                && String.beq s.api_key_env "MISTRAL_API_KEY",
            Option.none => false,
        })
        && (match Providers.find "openrouter" tbl {
            Option.some s => String.beq s.base_url "https://openrouter.ai/api",
            Option.none => false,
        })
        && (match Providers.find "anthropic" tbl {
            Option.some s => String.beq s.base_url "https://api.anthropic.com"
                && (match s.wire { Wire.anthropic => true, _ => false }),
            Option.none => false,
        })

/// A `base_url` must NOT carry a trailing `/v1`: both wires append it.
#[test]
def test_no_builtin_host_ends_in_v1 : Bool :=
    List.all (fn (s : ProviderSpec) => Bool.not (String.ends_with s.base_url "/v1")) (ProviderFile.specs_of tbl)

/// The six names weaver ships, and the list an unknown-provider error
/// prints.
#[test]
def test_the_builtin_table_has_the_six_shipped_names : Bool :=
    Providers.names tbl == ["anthropic", "mistral", "mock", "nebius", "ollama", "openrouter"]

#[test]
def test_unknown_provider_error_names_what_is_configured : Bool :=
    let msg : String := Providers.unknown "bogus" tbl in
    String.contains msg "unknown provider: bogus"
        && String.contains msg "nebius"
        && String.contains msg "ollama"

// ── a user-defined provider ────────────────────────────────────────────

/// The point of the table: a provider that is not in the built-ins
/// resolves exactly like one that is.
#[test]
def test_a_user_defined_provider_resolves : Bool :=
    let custom : ProviderSpec := {
        name := "groq",
        base_url := "https://api.groq.com/openai",
        api_key_env := "GROQ_API_KEY",
        preferred_model := Option.some "llama-3.3-70b-versatile" } in
    let t : BTreeMap String ProviderSpec := Providers.table_of [custom] BTreeMap.empty in
    (match Weaver.config_for t BTreeMap.empty "groq" "llama-3.3-70b-versatile" {
        Result.ok cfg => String.beq cfg.base_url "https://api.groq.com/openai"
            && String.beq cfg.api_key_env "GROQ_API_KEY"
            && (match cfg.wire { Wire.openai => true, _ => false }),
        Result.err _ => false,
    })
        && (match Weaver.preset t BTreeMap.empty "groq" "" {
            Result.ok cfg => String.beq cfg.model "llama-3.3-70b-versatile",
            Result.err _ => false,
        })
        && String.beq (Weaver.provider_of t "fallback" (Providers.config_of custom "m")) "groq"
        && Bool.not (String.is_empty (Providers.unknown "nope" t))

/// A user entry whose host matches a built-in's is the one the table
/// reports -- the table is the authority, not the code.
#[test]
def test_a_renamed_builtin_host_maps_to_the_users_name : Bool :=
    let mine : ProviderSpec := { name := "local-mistral", base_url := "https://api.mistral.ai" } in
    let t : BTreeMap String ProviderSpec := Providers.table_of [mine] BTreeMap.empty in
    String.beq (Weaver.provider_of t "fallback" (Providers.config_of mine "m")) "local-mistral"

/// Two entries on one host is a config error the table cannot see; the
/// first in KEY order wins, deterministically.
#[test]
def test_two_entries_on_one_host_pick_the_first_in_key_order : Bool :=
    let a : ProviderSpec := { name := "alpha", base_url := "https://same.test" } in
    let b : ProviderSpec := { name := "beta", base_url := "https://same.test" } in
    let t : BTreeMap String ProviderSpec := Providers.table_of [b, a] BTreeMap.empty in
    String.beq (Weaver.provider_of t "fallback" (Providers.config_of a "m")) "alpha"

// ── startup's model resolution ─────────────────────────────────────────

/// The settings' model belongs to the settings' provider: a `-p` flag
/// naming a DIFFERENT provider must not inherit it (an ollama name sent
/// to mistral is a 400 invalid_model), so it reaches `preset` as "",
/// which falls back to the new provider's preferred name.
#[test]
def test_startup_model_flag_provider_drops_the_settings_model : Bool :=
    String.beq (Weaver.startup_model (Option.some "deepseek-v4.1-flash:cloud") ""
        "mistral" "mistral" "ollama") ""

/// A `-p` naming the provider the settings model was configured for
/// keeps it.
#[test]
def test_startup_model_same_provider_keeps_the_settings_model : Bool :=
    String.beq (Weaver.startup_model (Option.some "qwen3:8b") ""
        "ollama" "ollama" "ollama") "qwen3:8b"

/// No `-p` flag at all: the settings pair stands as configured.
#[test]
def test_startup_model_no_provider_flag_keeps_the_settings_model : Bool :=
    String.beq (Weaver.startup_model (Option.some "qwen3:8b") ""
        "" "ollama" "ollama") "qwen3:8b"

/// An explicit `-m` wins over everything, whatever the providers are.
#[test]
def test_startup_model_explicit_model_flag_wins : Bool :=
    String.beq (Weaver.startup_model (Option.some "qwen3:8b") "mistral-large-latest"
        "mistral" "mistral" "ollama") "mistral-large-latest"

/// No settings model and no flag: "" -- `preset` falls back to the
/// provider's preferred name.
#[test]
def test_startup_model_nothing_configured_is_empty : Bool :=
    String.beq (Weaver.startup_model Option.none "" "mistral" "mistral" "ollama") ""

// ── the file round-trip ────────────────────────────────────────────────

/// Render the built-ins to TOML and read them back: same names, same
/// hosts, same windows. This is what seeding promises.
#[test]
def test_render_and_parse_round_trip : Bool :=
    let loaded : LoadedProviders := ProviderFile.parse ProviderFile.render_defaults in
    let back : BTreeMap String ProviderSpec := Providers.table_of loaded.specs BTreeMap.empty in
    Providers.names back == Providers.names tbl
        && (match Providers.find "ollama" back {
            Option.some s => String.beq s.base_url "http://localhost:11434"
                && (match s.context_window { Option.some n => n == 32768i64, Option.none => false }),
            Option.none => false,
        })
        && (match Providers.find "anthropic" back {
            Option.some s => (match s.wire { Wire.anthropic => true, _ => false }),
            Option.none => false,
        })

/// The seeded document is a valid document with the root table the
/// loader reads, and it says it is authoritative.
#[test]
def test_the_seeded_document_is_readable_and_says_so : Bool :=
    String.contains ProviderFile.render_defaults "[providers.ollama]"
        && String.contains ProviderFile.render_defaults "AUTHORITATIVE"

/// An entry with no base_url is dropped WITH a warning; its siblings
/// survive. An unknown wire is dropped too -- silently defaulting to
/// openai would send an openai-shaped request to an anthropic host.
#[test]
def test_a_broken_entry_drops_itself_not_the_file : Bool :=
    let text : String := String.concat_list [
        "[providers.good]\nbase_url = \"https://good.test\"\n",
        "[providers.nohost]\napi_key_env = \"X\"\n",
        "[providers.badwire]\nbase_url = \"https://bad.test\"\nwire = \"gemini\"\n",
        "[providers.also_good]\nbase_url = \"https://also.test\"\n",
    ] in
    let loaded : LoadedProviders := ProviderFile.parse text in
    let back : BTreeMap String ProviderSpec := Providers.table_of loaded.specs BTreeMap.empty in
    Providers.names back == ["also_good", "good"]
        && List.length loaded.warnings == 2
        && List.all (fn (w : WeaverError) => String.contains (WeaverError.show w) "providers.toml") loaded.warnings

/// A document that does not parse at all is one warning and no specs.
#[test]
def test_an_unparseable_document_warns_once : Bool :=
    let loaded : LoadedProviders := ProviderFile.parse "this is not = = toml" in
    List.is_empty loaded.specs && List.length loaded.warnings == 1

/// `thinking` is a BOOL on the spec, so a file value must land in it and an
/// absent one falls back to false. (It was being assigned an `Option Bool`,
/// which the self-hosted checker accepted and the Rust host rejected.)
#[test]
def test_thinking_parses_as_a_bool_with_a_false_default : Bool :=
    let text : String := String.concat_list [
        "[providers.thinky]\nbase_url = \"https://thinky.test\"\nthinking = true\n",
        "[providers.plain]\nbase_url = \"https://plain.test\"\n",
    ] in
    let loaded : LoadedProviders := ProviderFile.parse text in
    let back : BTreeMap String ProviderSpec := Providers.table_of loaded.specs BTreeMap.empty in
    (match Providers.find "thinky" back { Option.some s => s.thinking, Option.none => false })
        && (match Providers.find "plain" back { Option.some s => Bool.not s.thinking, Option.none => false })

/// The project file overrides a shared name; a name only the global file
/// has survives. `resolve` is where that rule lives.
#[test]
def test_resolve_lets_the_project_win_a_shared_name : Bool :=
    let g : ProviderSpec := { name := "ollama", base_url := "https://global-ollama.test" } in
    let p : ProviderSpec := { name := "ollama", base_url := "https://project-ollama.test" } in
    let extra : ProviderSpec := { name := "groq", base_url := "https://api.groq.com/openai" } in
    let gl : LoadedProviders := ProviderFile.loaded_of [g] List.empty BTreeMap.empty Option.none in
    let pl : LoadedProviders := ProviderFile.loaded_of [p, extra] List.empty BTreeMap.empty Option.none in
    let t : BTreeMap String ProviderSpec := ProviderFile.resolve Providers.default_table gl pl in
    (match Providers.find "ollama" t {
        Option.some s => String.beq s.base_url "https://project-ollama.test",
        Option.none => false,
    })
        && (match Providers.find "groq" t { Option.some _ => true, Option.none => false })
        && Bool.not (String.is_empty (Providers.unknown "nope" t))

/// No file at all falls back to the built-in table -- so a fresh install
/// behaves exactly as before the table existed.
#[test]
def test_no_files_means_the_builtin_table : Bool :=
    Providers.names
        (ProviderFile.resolve Providers.default_table LoadedProviders.empty LoadedProviders.empty)
        == Providers.names tbl

/// A file that exists but lists nothing is a deliberate "no providers",
/// NOT a cue to fall back: deleting an entry has to mean it is gone.
#[test]
def test_an_empty_file_is_honoured_not_overridden : Bool :=
    let empty_doc : String := "# nothing here\n" in
    let loaded : LoadedProviders := LoadedProviders.of_text empty_doc in
    List.is_empty (Providers.names (ProviderFile.resolve Providers.default_table loaded LoadedProviders.empty))

/// A spec's table omits absent optionals rather than writing "" -- an
/// absent preferred_model means "ask the API", which is not the same as
/// an empty name.
#[test]
def test_absent_optionals_are_omitted_from_the_rendered_entry : Bool :=
    let s : ProviderSpec := { name := "bare", base_url := "https://bare.test" } in
    let rendered : String := ProviderFile.render_spec_entry s in
    String.contains rendered "base_url"
        && Bool.not (String.contains rendered "preferred_model")
        && Bool.not (String.contains rendered "context_window")

#[test]
def test_catalog_contains_and_note : Bool :=
    Catalog.contains "b" ["a", "b"]
        && Bool.not (Catalog.contains "c" ["a", "b"])
        && (match Catalog.note "mistral" ["a"] "z" {
            Option.some _ => true,
            Option.none => false,
        })
        && (match Catalog.note "mistral" ["z"] "z" {
            Option.some _ => false,
            Option.none => true,
        })

#[test]
def test_render_shows_the_list_and_the_absent_note : Bool :=
    let out : String := Catalog.render "mistral" ["mistral-large-latest", "codestral-latest"] "zai-glm-5-3" in
    String.contains out "model: zai-glm-5-3"
        && String.contains out "models (mistral): 2"
        && String.contains out "  mistral-large-latest"
        && String.contains out "is not in mistral's model list"

#[test]
def test_render_omits_the_note_for_a_listed_model : Bool :=
    let out : String := Catalog.render "mistral" ["mistral-large-latest"] "mistral-large-latest" in
    Bool.not (String.contains out "is not in")

#[partial]
def many_models (n : I64) (acc : List String) : List String :=
    if n < 1i64
    then acc
    else many_models (n - 1i64) (List.cons (String.concat "m" (I64.to_string (n - 1i64))) acc)

#[test]
def test_render_caps_a_long_list : Bool :=
    let models : List String := many_models (Catalog.max_shown + 5i64) List.empty in
    let out : String := Catalog.render "mistral" models "m0" in
    String.contains out "  ... and 5 more"
        && String.contains out "models (mistral): 205"
        && Bool.not (String.contains out "  m204")

// ── Weaver's own budget/window defaults ───────────────────────────────

/// The interactive agent floors the output budget well above shuttle's
/// 512 preset: a truncated tool call or compaction summary is a failure,
/// not a saving -- and a whole-file edit needs 16k.
#[test]
def test_default_output_budget_is_interactive : Bool :=
    Weaver.default_max_tokens == 16384i64

/// A turn is one model call; a complex task's tool loop spends hundreds.
#[test]
def test_default_turn_budget_is_interactive : Bool :=
    Weaver.default_max_turns == 500i64

/// Ollama serves smaller windows than the hosted vendors; a too-large
/// default means autocompact never fires before the provider truncates.
/// An unknown provider gets the fallback rather than an error.
#[test]
def test_default_window_is_provider_aware : Bool :=
    Weaver.default_window (spec_of "ollama") == 32768i64
        && Weaver.default_window (spec_of "anthropic") == 200000i64
        && Weaver.default_window (spec_of "mistral") == 128000i64
        && Weaver.default_window (spec_of "openrouter") == 128000i64
        && Weaver.default_window (spec_of "nebius") == 128000i64
        && Weaver.default_window (spec_of "mock") == Weaver.default_window_fallback

// ── the provider's output-budget ceiling ────────────────────────────────

#[test]
def test_output_caps_are_per_provider : Bool :=
    (match Weaver.output_cap (spec_of "anthropic") { Option.some n => n == 16384i64, Option.none => false })
        && (match Weaver.output_cap (spec_of "openrouter") { Option.some n => n == 16384i64, Option.none => false })
        && (match Weaver.output_cap (spec_of "mistral") { Option.some n => n == 16384i64, Option.none => false })
        && (match Weaver.output_cap (spec_of "nebius") { Option.some n => n == 16384i64, Option.none => false })
        && (match Weaver.output_cap (spec_of "ollama") { Option.none => true, Option.some _ => false })
        && (match Weaver.output_cap (spec_of "mock") { Option.none => true, Option.some _ => false })

/// A provider the table does not know has no cap: refusing to clamp is
/// the safe direction.
#[test]
def test_an_unknown_provider_is_never_clamped : Bool :=
    (match Weaver.output_cap_opt tbl "nope" { Option.none => true, Option.some _ => false })
        && (match Weaver.clamp_cfg Option.none "nope" {
            base_url := "x",
            model := "m",
            api_key_env := "K",
            max_tokens := 999999,
            wire := Wire.openai,
            thinking := false,
        } {
            Pair.pair c n => I64.beq c.max_tokens 999999 && (match n { Option.none => true, Option.some _ => false }),
        })

#[test]
def test_clamp_lowers_but_never_raises : Bool :=
    match Weaver.config_for tbl BTreeMap.empty "anthropic" "claude-opus-5" {
        Result.err _ => false,
        Result.ok cfg0 =>
            let high : ProviderConfig := { cfg0 with max_tokens := 65536i64 } in
            let low : ProviderConfig := { cfg0 with max_tokens := 1024i64 } in
            let a : Pair ProviderConfig (Option String) :=
                Weaver.clamp_cfg (Providers.find "anthropic" tbl) "anthropic" high in
            let b : Pair ProviderConfig (Option String) :=
                Weaver.clamp_cfg (Providers.find "anthropic" tbl) "anthropic" low in
            match a {
                Pair.pair ca na => match b {
                    Pair.pair cb nb =>
                        Bool.and (ca.max_tokens == 16384i64)
                            (Bool.and (cb.max_tokens == 1024i64)
                                (Bool.and
                                    (match na {
                                        Option.some s => String.contains s "clamped",
                                        Option.none => false,
                                    })
                                    (match nb { Option.none => true, Option.some _ => false }))),
                },
            },
    }

#[test]
def test_a_tiny_mock_budget_is_never_raised : Bool :=
    match Weaver.config_for tbl BTreeMap.empty "mock" "mock" {
        Result.err _ => false,
        Result.ok cfg0 =>
            let tiny : ProviderConfig := { cfg0 with max_tokens := 8i64 } in
            match Weaver.clamp_cfg (Providers.find "mock" tbl) "mock" tiny {
                Pair.pair c n => Bool.and (c.max_tokens == 8i64)
                    (match n { Option.none => true, Option.some _ => false }),
            },
    }

// ── the provider's named output limit ───────────────────────────────────

/// Both live 400 shapes name the limit; an unrelated 400 does not.
#[test]
def test_max_tokens_limit_names_the_provider_ceiling : Bool :=
    (match Weaver.max_tokens_limit_of
        ("anthropic: HTTP 400: max_tokens: 8192 > 4096,"
            ++ " which is the maximum allowed number of output tokens for claude-x") {
            Option.some n => n == 4096,
            Option.none => false,
        })
        && (match Weaver.max_tokens_limit_of "openai: HTTP 400: max_tokens (409600) exceeds model's maximum" {
            Option.some n => n == 8192,
            Option.none => false,
        })
        && (match Weaver.max_tokens_limit_of "openai: HTTP 400: bad request" {
            Option.none => true,
            Option.some _ => false,
        })

/// A re-clamp only ever LOWERS the budget, and only when the body names a
/// limit below it.
#[test]
def test_reclamp_lowers_only : Bool :=
    let cfg : ProviderConfig := Weaver.mock_config "m" in
    let big : ProviderConfig := { cfg with max_tokens := 16384 } in
    let small : ProviderConfig := { cfg with max_tokens := 4096 } in
    (match Weaver.max_tokens_reclamp big "max_tokens (409600) exceeds model's maximum" {
        Option.some pr => match pr { Pair.pair n _ => n == 8192 },
        Option.none => false,
    })
        && (match Weaver.max_tokens_reclamp small "max_tokens (409600) exceeds model's maximum" {
            Option.none => true,
            Option.some _ => false,
        })
        && (match Weaver.max_tokens_reclamp big "openai: HTTP 400: bad request" {
            Option.none => true,
            Option.some _ => false,
        })

/// A resumed session's weaver-chosen legacy cap is raised; a user's is not.
#[test]
def test_migrate_raises_only_weavers_legacy_cap : Bool :=
    let base : ProviderConfig := Weaver.mock_config "m" in
    let auto : ProviderConfig := { base with max_tokens := 8192, max_tokens_auto := true } in
    let chosen : ProviderConfig := { base with max_tokens := 8192, max_tokens_auto := false } in
    (match Weaver.migrate_max_tokens (Providers.find "openrouter" tbl) "openrouter" auto
        { Pair.pair c _ => I64.gt c.max_tokens 8192 })
        && (match Weaver.migrate_max_tokens (Providers.find "openrouter" tbl) "openrouter" chosen
            { Pair.pair c _ => I64.beq c.max_tokens 8192 })
