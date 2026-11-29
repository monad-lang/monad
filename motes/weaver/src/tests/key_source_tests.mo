/// The key backends: where a provider's key comes from, and the one
/// property that must never regress -- a secret never reaches argv.
///
/// The keyring itself is not exercised here: `secret-tool` is absent on
/// the machine this was written on, so `auto` degrades to env, which is
/// the designed behaviour. What IS pinned is everything that can be
/// checked without a keyring: the argv shape, the ladder's order, the
/// parse, and the fact that naming ONE backend does not fall back.
use weaver::key_source {
    KeyBackend, KeyBackend.parse, KeyBackend.text, KeyringTool, KeyringTool.read_argv,
    KeyringTool.write_argv, KeyringTool.forget_argv, KeyringTool.binary, KeyringTool.macos,
    KeyringTool.service, KeySource.resolve, ResolvedKey, KeySource.describe,
    KeySource.log_lines, KeySource.ladder, KeySource.backend_text, Keyring.max_out,
}
use std::map {BTreeMap}
use std::list {List.all, List.any}

// ── the argv shape: the property that matters most ─────────────────────

/// The write argv must not contain the secret. This is asserted on the
/// pure argv builder, so it holds without spawning anything -- and it is
/// the reason the write path uses stdin.
#[test]
def test_write_argv_never_carries_the_secret : Bool :=
    let secret : String := "sk-super-secret-value-12345" in
    let tool : KeyringTool := KeyringTool.macos in
    let argv : List String := KeyringTool.write_argv tool "mistral" in
    Bool.not (List.any (fn (a : String) => String.contains a secret) argv)

/// The write argv DOES name the provider and the service, which is what
/// makes the entry findable and what a `ps` snoop would see.
#[test]
def test_write_argv_names_the_provider_and_service : Bool :=
    let argv : List String := KeyringTool.write_argv KeyringTool.macos "mistral" in
    List.any (fn (a : String) => String.beq a "mistral") argv
        && List.any (fn (a : String) => String.beq a KeyringTool.service) argv

/// The read and forget argvs carry only the provider name, too.
#[test]
def test_read_and_forget_argv_carry_no_secret : Bool :=
    let secret : String := "sk-abcdef" in
    let r : List String := KeyringTool.read_argv KeyringTool.macos "nebius" in
    let f : List String := KeyringTool.forget_argv KeyringTool.macos "nebius" in
    Bool.not (List.any (fn (a : String) => String.contains a secret) r)
        && Bool.not (List.any (fn (a : String) => String.contains a secret) f)
        && List.any (fn (a : String) => String.beq a "nebius") r

/// The binaries are the ones the platforms actually ship.
#[test]
def test_the_tool_binaries_are_the_platform_ones : Bool :=
    String.beq (KeyringTool.binary KeyringTool.macos) "security"
        && Bool.not (String.is_empty (KeyringTool.binary KeyringTool.keyring_secret_tool))

// ── parsing the backend ────────────────────────────────────────────────

#[test]
def test_backend_names_round_trip : Bool :=
    (match KeyBackend.parse "auto" Option.none {
        Result.ok b => String.beq (KeyBackend.text b) "auto",
        Result.err _ => false,
    })
        && (match KeyBackend.parse "keyring" Option.none {
            Result.ok b => String.beq (KeyBackend.text b) "keyring",
            Result.err _ => false,
        })
        && (match KeyBackend.parse "file" Option.none {
            Result.ok b => String.beq (KeyBackend.text b) "file",
            Result.err _ => false,
        })
        && (match KeyBackend.parse "env" Option.none {
            Result.ok b => String.beq (KeyBackend.text b) "env",
            Result.err _ => false,
        })

/// `command` needs its command string: a bare `"command"` is a config
/// error worth naming, not a silent `auto`.
#[test]
def test_command_backend_requires_its_command : Bool :=
    (match KeyBackend.parse "command" Option.none {
        Result.err e => String.contains e "key_command",
        Result.ok _ => false,
    })
        && (match KeyBackend.parse "command" (Option.some "op read x") {
            Result.ok b => String.beq (KeyBackend.text b) "command",
            Result.err _ => false,
        })

/// An unknown name is refused with the alternatives listed.
#[test]
def test_an_unknown_backend_is_refused : Bool :=
    match KeyBackend.parse "vault" Option.none {
        Result.err e => String.contains e "unknown key_backend" && String.contains e "keyring",
        Result.ok _ => false,
    }

// ── the ladder ─────────────────────────────────────────────────────────

/// `file` uses the file's key and ONLY the file: a backend that names one
/// source must not silently reach for another, or a user who set
/// `key_env` to avoid plaintext would get plaintext.
#[test]
def test_a_named_backend_uses_only_that_source : IO Bool := do {
    let rk <- KeySource.resolve KeyBackend.key_file "mistral" (Option.some "from-file") "WEAVER_TEST_UNSET_VAR";
    IO.pure (match rk.key {
        Option.some k => String.beq k "from-file" && String.beq rk.source "file",
        Option.none => false,
    })
}

/// `file` with no entry is `none`, not a fallback to the env var.
#[test]
def test_file_backend_does_not_fall_back_to_env : IO Bool := do {
    let rk <- KeySource.resolve KeyBackend.key_file "mistral" Option.none "PATH";
    IO.pure (match rk.key { Option.none => true, Option.some _ => false })
}

/// `env` reads the named variable, and reports which one (so `/providers
/// keys` can say WHERE the key came from without printing it).
#[test]
def test_env_backend_reads_the_named_variable : IO Bool := do {
    let rk <- KeySource.resolve KeyBackend.key_env "mistral" Option.none "PATH";
    IO.pure (match rk.key {
        Option.some _ => String.contains rk.source "env:PATH",
        Option.none => false,
    })
}

/// `env` with no variable named is `none` -- a provider that wants no key
/// (a local server) must not fail.
#[test]
def test_env_backend_without_a_variable_is_none : IO Bool := do {
    let rk <- KeySource.resolve KeyBackend.key_env "ollama" Option.none "";
    IO.pure (match rk.key { Option.none => true, Option.some _ => false })
}

/// `auto` prefers the FILE entry: it is the more deliberate act, which is
/// Design 8's rule and the reason the ladder starts there.
#[test]
def test_auto_prefers_the_file_entry : IO Bool := do {
    let rk <- KeySource.resolve KeyBackend.key_auto "mistral" (Option.some "from-file") "PATH";
    IO.pure (match rk.key {
        Option.some k => String.beq k "from-file" && String.beq rk.source "file",
        Option.none => false,
    })
}

/// With no file entry, `auto` reaches the env var (the keyring has
/// nothing on this machine, and a missing keyring is not an error).
#[test]
def test_auto_falls_through_to_env : IO Bool := do {
    let rk <- KeySource.resolve KeyBackend.key_auto "weaver-test-nonexistent" Option.none "PATH";
    IO.pure (match rk.key {
        Option.some _ => String.contains rk.source "env:PATH",
        Option.none => false,
    })
}

/// A missing keyring is never fatal: the call returns, and answers none
/// when nothing else has the key either.
#[test]
def test_a_missing_keyring_is_not_fatal : IO Bool := do {
    let rk <- KeySource.resolve KeyBackend.key_keyring "weaver-test-nonexistent" Option.none "";
    IO.pure (match rk.key { Option.none => true, Option.some _ => false })
}

// ── the log line and the description ───────────────────────────────────

/// The startup lines name the provider and the SOURCE, never the value.
#[test]
def test_log_lines_name_the_source_not_the_value : Bool :=
    let rk : ResolvedKey := { key := Option.some "sk-secret", source := "keyring" } in
    let none_rk : ResolvedKey := { key := Option.none, source := "" } in
    let lines : List String := KeySource.log_lines [Pair.pair "mistral" rk, Pair.pair "ollama" none_rk] List.empty in
    List.length lines == 1
        && List.all (fn (l : String) => Bool.not (String.contains l "sk-secret")) lines
        && List.any (fn (l : String) => String.contains l "provider=mistral") lines
        && List.any (fn (l : String) => String.contains l "source=keyring") lines

/// A provider with no key is not logged at all (ollama and mock
/// legitimately have none).
#[test]
def test_a_keyless_provider_is_not_logged : Bool :=
    let none_rk : ResolvedKey := { key := Option.none, source := "" } in
    List.is_empty (KeySource.log_lines [Pair.pair "ollama" none_rk] List.empty)

/// `/providers keys` says where a key came from without printing it.
#[test]
def test_describe_shows_the_source_only : Bool :=
    let rk : ResolvedKey := { key := Option.some "sk-secret", source := "keyring" } in
    let d : String := KeySource.describe rk in
    String.contains d "keyring" && Bool.not (String.contains d "sk-secret")

#[test]
def test_describe_says_no_key_when_there_is_none : Bool :=
    String.beq (KeySource.describe (ResolvedKey.none)) "no key"

/// The output bound is a real bound, not a hopeful comment.
#[test]
def test_the_output_bound_is_set : Bool :=
    Keyring.max_out == 65536i64

// ── the footer text `/providers keys` prints ───────────────────────────

/// `auto` prints the ladder, in the documented order -- file first, so a
/// plaintext entry is never overridden by the keyring.
#[test]
def test_the_auto_footer_is_the_ladder : Bool :=
    String.beq (KeySource.backend_text KeyBackend.key_auto) "file -> keyring -> command -> env"

/// A NAMED backend prints exactly one source, not a ladder it will never
/// walk: `key_backend = "file"` must not claim it will reach the keyring.
#[test]
def test_a_named_backend_footer_names_one_source : Bool :=
    String.beq (KeySource.backend_text KeyBackend.key_file) "file"
        && String.beq (KeySource.backend_text KeyBackend.key_keyring) "keyring"
        && String.beq (KeySource.backend_text KeyBackend.key_env) "env"

/// `command` prints the command itself -- the part a user needs to check.
#[test]
def test_the_command_footer_shows_the_command : Bool :=
    String.beq (KeySource.backend_text (KeyBackend.key_command "op read op://x/y/z")) "command: op read op://x/y/z"
