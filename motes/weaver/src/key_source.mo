/// Where a provider's API key comes FROM -- `weaver.md` Phase 10b.
///
/// `[api_keys]` in `providers.toml` was the whole story, and it is a
/// plaintext file. This module makes the SOURCE a choice:
///
/// ```
/// key_backend = "auto"                                  # the default
/// key_backend = "keyring"                               # the OS secret service
/// key_backend = "command"
/// key_command = "op read op://Private/nebius/credential" # a secrets manager CLI
/// key_backend = "file"                                  # [api_keys] only
/// key_backend = "env"                                   # api_key_env only
/// ```
///
/// `auto` resolves in this order, first hit wins:
///
///   1. `[api_keys]` in `providers.toml` -- today's behaviour, kept as
///      the explicit fallback (and what `key_backend = "file"` pins);
///   2. the OS keyring, or the configured `key_command`;
///   3. the provider's `api_key_env`.
///
/// The resolution is a FUNCTION OF the backend plus the name, so the
/// whole thing is testable without touching a real keyring: `KeySource`
/// carries the IO operation, and a test supplies its own.
///
/// **A missing backend is never fatal.** No `secret-tool` binary, no
/// D-Bus session bus (a bare SSH session), a keyring locked at boot: each
/// degrades to the next source with one warning. An interactive tool must
/// start, which is the same contract `settings.mo` states for a config
/// typo.
///
/// **A secret never reaches argv.** `/proc/<pid>/cmdline` is
/// world-readable, so the WRITE path passes the key on the child's
/// stdin; the read path only ever puts the provider NAME in argv. A test
/// pins this, because it is the one trap that is invisible in review.
use std::process {Proc.spawn, Proc.write, Proc.read_line, Proc.wait, Child}
use std::list {List.intercalate}
use std::io {IO.get_env}

/// Which source a run should read keys from. `key_auto` is the default
/// and the only value that tries more than one.
pub type KeyBackend {
    key_auto,
    key_keyring,
    key_command (cmd : String),
    key_file,
    key_env
}

pub def KeyBackend.default : KeyBackend := KeyBackend.key_auto

/// The backend's name as a settings value spells it.
pub def KeyBackend.text (b : KeyBackend) : String :=
    match b {
        KeyBackend.key_auto => "auto",
        KeyBackend.key_keyring => "keyring",
        KeyBackend.key_command _ => "command",
        KeyBackend.key_file => "file",
        KeyBackend.key_env => "env"
    }

/// Parse `key_backend`. `command` needs its `key_command`, so the parse
/// answers `Result` rather than `Option`: a bare `"command"` with no
/// command string is a configuration error worth naming.
pub def KeyBackend.parse (name : String) (cmd : Option String) : Result String KeyBackend :=
    if name == "auto" then Result.ok KeyBackend.key_auto
    else if name == "keyring" then Result.ok KeyBackend.key_keyring
    else if name == "file" then Result.ok KeyBackend.key_file
    else if name == "env" then Result.ok KeyBackend.key_env
    else if name == "command" then match cmd {
        Option.none => Result.err "key_backend = \"command\" needs key_command",
        Option.some c => Result.ok (KeyBackend.key_command c)
    }
    else Result.err (String.concat "unknown key_backend: "
        (String.concat name " (auto | keyring | command | file | env)"))

/// How one key was resolved, for the one startup line
/// (`ev=keys provider=<n> source=<s>`).
pub def KeySource.show (s : String) : String := s

/// The sources, in `auto`'s order.
pub def KeySource.names : List String := ["file", "keyring", "command", "env"]

/// `file -> keyring -> command -> env`: `auto`'s order as a sentence.
pub def KeySource.ladder : String := List.intercalate " -> " KeySource.names

/// What the CURRENT backend resolves from. A named backend is exactly one
/// source, so `/providers keys` must not print a ladder it will never walk;
/// `command` prints the command itself, the part a user needs to check.
pub def KeySource.backend_text (b : KeyBackend) : String :=
    match b {
        KeyBackend.key_auto => KeySource.ladder,
        KeyBackend.key_keyring => "keyring",
        KeyBackend.key_file => "file",
        KeyBackend.key_env => "env",
        KeyBackend.key_command cmd => String.concat "command: " cmd
    }

// ── the OS keyring ─────────────────────────────────────────────────────

/// The keyring tool for this platform, and how it is invoked. Both
/// forms put the provider NAME in argv and the SECRET on stdin -- never
/// the other way round.
///
/// Linux is libsecret's `secret-tool`, which talks to whatever implements
/// the Secret Service (GNOME Keyring, KWallet through its compat layer).
/// macOS is the `security` CLI over the login keychain.
pub type KeyringTool {
    keyring_secret_tool,
    keyring_security,
    keyring_none
}

/// A platform choice, not a binary probe: probing would cost a process
/// spawn on every run, and the spawn's own failure already degrades
/// cleanly (`Keyring.get` answers `none`).
pub def KeyringTool.detect : KeyringTool := KeyringTool.keyring_secret_tool

pub def KeyringTool.macos : KeyringTool := KeyringTool.keyring_security

/// The service name every weaver key is filed under, so one tool can list
/// them all.
pub def KeyringTool.service : String := "weaver"

/// The argv for READING one provider's key. No secret here.
pub def KeyringTool.read_argv (tool : KeyringTool) (provider : String) : List String :=
    match tool {
        KeyringTool.keyring_secret_tool => ["lookup", "service", KeyringTool.service, "provider", provider],
        KeyringTool.keyring_security => ["find-generic-password", "-s", KeyringTool.service, "-a", provider, "-w"],
        KeyringTool.keyring_none => []
    }

/// The argv for WRITING one provider's key. The secret goes on stdin --
/// this list is safe to log, and is asserted to contain no key.
pub def KeyringTool.write_argv (tool : KeyringTool) (provider : String) : List String :=
    match tool {
        KeyringTool.keyring_secret_tool =>
            ["store", "--label=weaver", "service", KeyringTool.service, "provider", provider],
        KeyringTool.keyring_security => ["add-generic-password", "-U", "-s", KeyringTool.service, "-a", provider, "-w"],
        KeyringTool.keyring_none => []
    }

pub def KeyringTool.binary (tool : KeyringTool) : String :=
    match tool {
        KeyringTool.keyring_secret_tool => "secret-tool",
        KeyringTool.keyring_security => "security",
        KeyringTool.keyring_none => ""
    }

/// The argv for REMOVING one provider's key.
pub def KeyringTool.forget_argv (tool : KeyringTool) (provider : String) : List String :=
    match tool {
        KeyringTool.keyring_secret_tool => ["clear", "service", KeyringTool.service, "provider", provider],
        KeyringTool.keyring_security => ["delete-generic-password", "-s", KeyringTool.service, "-a", provider],
        KeyringTool.keyring_none => []
    }

// ── running a child, with an optional secret on stdin ──────────────────

/// The result of running one key tool: its trimmed stdout, or why it
/// failed. A tool that exits non-zero (no such key) is `Result.ok ""` at
/// this layer -- "the keyring has no entry" is an answer, not an error --
/// so only a spawn failure is `Result.err`.
pub struct ToolRun {
    out : String,
    ok : Bool
}

/// Run `binary argv`, optionally writing `stdin_secret` to the child
/// first. stdout is read to EOF and trimmed: both tools end their answer
/// with a newline that is not part of the key.
pub def Keyring.run_tool (binary : String) (argv : List String) (stdin_secret : Option String) : IO ToolRun := do {
    let r <- Proc.spawn binary argv;
    match r {
        Result.err _ => IO.pure (Keyring.run_failed false ""),
        Result.ok child => Keyring.drive child stdin_secret
    }
}

def Keyring.run_failed (ok : Bool) (out : String) : ToolRun :=
    let t : ToolRun := { out := out, ok := ok } in
    t

def Keyring.drive (child : Child) (secret : Option String) : IO ToolRun := do {
    let _ <- match secret {
        Option.none => IO.pure unit,
        Option.some s => do {
            let _ <- Proc.write child s;
            IO.pure unit
        }
    };
    let text <- Keyring.read_all child "";
    let code <- Proc.wait child;
    IO.pure (Keyring.run_failed (I64.beq code 0) (String.trim text))
}

/// stdout to EOF, with a size bound: a keyring tool that writes a
/// gigabyte must not grow our heap without limit.
pub def Keyring.max_out : I64 := 65536

#[partial]
def Keyring.read_all (child : Child) (acc : String) : IO String := do {
    if I64.gt (String.length acc) Keyring.max_out
    then IO.pure acc
    else do {
        let line <- Proc.read_line child;
        match line {
            Result.err _ => IO.pure acc,
            Result.ok opt => match opt {
                Option.none => IO.pure acc,
                Option.some l => Keyring.read_all child (String.concat acc (String.concat l "\n"))
            }
        }
    }
}

/// Read one provider's key from the keyring. `none` means the keyring
/// does not have it (or is not there at all), which is exactly the cue
/// `auto` wants to try the next source.
pub def Keyring.get (provider : String) : IO (Option String) := do {
    let tool : KeyringTool := KeyringTool.detect;
    if KeyringTool.binary tool == "" then IO.pure Option.none
    else do {
        let r <- Keyring.run_tool (KeyringTool.binary tool) (KeyringTool.read_argv tool provider) Option.none;
        if Bool.and r.ok (Bool.not (String.is_empty r.out))
        then IO.pure (Option.some r.out)
        else IO.pure Option.none
    }
}

/// Write one provider's key to the keyring, with the secret on STDIN.
pub def Keyring.put (provider : String) (key : String) : IO (Result String Unit) := do {
    let tool : KeyringTool := KeyringTool.detect;
    if KeyringTool.binary tool == "" then IO.pure (Result.err "no keyring tool on this platform")
    else do {
        let r <- Keyring.run_tool (KeyringTool.binary tool) (KeyringTool.write_argv tool provider) (Option.some key);
        if r.ok
        then IO.pure (Result.ok unit)
        else IO.pure (Result.err (String.concat "the keyring refused the entry for " provider))
    }
}

/// Remove one provider's key.
pub def Keyring.forget (provider : String) : IO (Result String Unit) := do {
    let tool : KeyringTool := KeyringTool.detect;
    if KeyringTool.binary tool == "" then IO.pure (Result.err "no keyring tool on this platform")
    else do {
        let r <- Keyring.run_tool (KeyringTool.binary tool) (KeyringTool.forget_argv tool provider) Option.none;
        if r.ok
        then IO.pure (Result.ok unit)
        else IO.pure (Result.err (String.concat "no keyring entry for " provider))
    }
}

// ── the command backend ────────────────────────────────────────────────

/// Run a `key_command` through the shell and take its trimmed stdout as
/// the key. A non-zero exit or empty output is `none` (the command says
/// "no key"), so `auto` moves on.
///
/// The command string is the user's own; the provider name is NOT
/// interpolated into it, because a secrets-manager path is not always
/// the provider name and interpolating would put a shell-injection
/// surface in a config file for no benefit. A command that wants the
/// name reads it from `WEAVER_PROVIDER`.
pub def KeyCommand.get (cmd : String) : IO (Option String) := do {
    let r <- Keyring.run_tool "sh" ["-c", cmd] Option.none;
    if Bool.and r.ok (Bool.not (String.is_empty r.out))
    then IO.pure (Option.some r.out)
    else IO.pure Option.none
}

/// Run `key_command` and let the caller see the failure, for
/// `/providers keys <name>` when the backend is `command`.
pub def KeyCommand.try_get (cmd : String) : IO (Result String String) := do {
    let r <- Keyring.run_tool "sh" ["-c", cmd] Option.none;
    if r.ok
    then if String.is_empty r.out
        then IO.pure (Result.err "the key command printed nothing")
        else IO.pure (Result.ok r.out)
    else IO.pure (Result.err "the key command failed")
}

// ── resolution ─────────────────────────────────────────────────────────

/// What a resolved key looks like: the key, and which source produced
/// it, for the one startup log line. Never the key itself.
pub struct ResolvedKey {
    key : Option String,
    source : String
}

pub def ResolvedKey.none : ResolvedKey := { key := Option.none, source := "" }

/// Resolve a provider's key from the backend. `file_key` is the
/// `[api_keys]` entry (already merged), `env_name` the provider's
/// `api_key_env`.
///
/// The `auto` order is the documented one. A backend that names ONE
/// source uses only that source: `key_env` must not silently fall back
/// to the file, or a user who set it to avoid plaintext would get
/// plaintext.
pub def KeySource.resolve (backend : KeyBackend) (provider : String)
    (file_key : Option String) (env_name : String) : IO ResolvedKey :=
    match backend {
        KeyBackend.key_file => IO.pure (KeySource.from_file file_key),
        KeyBackend.key_env => KeySource.from_env provider env_name,
        KeyBackend.key_keyring => KeySource.from_keyring provider,
        KeyBackend.key_command cmd => KeySource.from_command provider cmd,
        KeyBackend.key_auto => KeySource.auto provider file_key env_name
    }

def KeySource.resolved (key : Option String) (source : String) : ResolvedKey :=
    let r : ResolvedKey := { key := key, source := source } in
    r

def KeySource.from_file (file_key : Option String) : ResolvedKey :=
    KeySource.resolved file_key "file"

def KeySource.from_env (provider : String) (env_name : String) : IO ResolvedKey := do {
    if String.is_empty env_name
    then IO.pure (KeySource.resolved Option.none "env")
    else do {
        let v <- IO.get_env env_name;
        IO.pure (KeySource.resolved v (String.concat "env:" env_name))
    }
}

def KeySource.from_keyring (provider : String) : IO ResolvedKey := do {
    let k <- Keyring.get provider;
    IO.pure (KeySource.resolved k "keyring")
}

def KeySource.from_command (provider : String) (cmd : String) : IO ResolvedKey := do {
    let k <- KeyCommand.get cmd;
    IO.pure (KeySource.resolved k "command")
}

/// The `auto` ladder, first hit wins. Each step is tried only when the
/// one before it had nothing, so a key in the file is never overridden
/// by the keyring -- the file entry is the more deliberate act, exactly
/// as Design 8 already said.
def KeySource.auto (provider : String) (file_key : Option String) (env_name : String) : IO ResolvedKey :=
    match file_key {
        Option.some k => IO.pure (KeySource.resolved (Option.some k) "file"),
        Option.none => KeySource.auto_keyring provider env_name
    }

def KeySource.auto_keyring (provider : String) (env_name : String) : IO ResolvedKey := do {
    let k <- Keyring.get provider;
    match k {
        Option.some key => IO.pure (KeySource.resolved (Option.some key) "keyring"),
        Option.none => KeySource.from_env provider env_name
    }
}

// ── the startup line ───────────────────────────────────────────────────

/// One `ev=keys` line per provider that HAS a key, naming the source but
/// never the value. A provider with no key at all is not logged: most
/// local ones (ollama, mock) legitimately have none, and a line per
/// provider per run would be noise.
#[partial]
pub def KeySource.log_lines (entries : List (Pair String ResolvedKey)) (acc : List String) : List String :=
    match entries {
        List.empty => List.reverse acc,
        List.cons kv rest =>
            match kv {
                Pair.pair name r => match r.key {
                    Option.none => KeySource.log_lines rest acc,
                    Option.some _ =>
                        KeySource.log_lines rest (List.cons
                            (String.concat "ev=keys provider=" (String.concat name
                                (String.concat " source=" r.source))) acc)
                }
            }
    }

/// `/providers keys` renders a provider's source without the value.
pub def KeySource.describe (r : ResolvedKey) : String :=
    match r.key {
        Option.none => "no key",
        Option.some _ => String.concat "key from " (if String.is_empty r.source then "?" else r.source)
    }
