/// The board's only door: a bearer token, checked before any route runs.
///
/// Posture (the web plan's section 3, restated because it is the reason this
/// file is first): the listener is LOOPBACK-ONLY (main.mo's `ServerConfig`
/// pins the host) and every request must carry `Authorization: Bearer
/// <token>`, where `<token>` is the contents of `~/.weaver/web.token`
/// (`WEAVER_WEB_TOKEN_FILE` overrides the path). Multi-host is reached
/// through a TLS-terminating reverse proxy in front of that loopback
/// listener -- this app never exposes a plaintext port of its own, and there
/// is no server-side TLS in `motes/tls` to pretend otherwise.
///
/// WHY THE CHECK IS A WRAPPER AND NOT A ROUTE: `MiddlewareT.auth_bearer_ct`
/// is applied as the OUTERMOST layer of the handler handed to the server, so
/// a route added later cannot be reachable without it. A per-route check is
/// one forgetful `RouterT.get` away from an open endpoint, which is exactly
/// the failure the plan's "mounted BEFORE any route is reachable" gate
/// names.
///
/// THE COMPARE: `moon`'s `auth_bearer_ct` uses `Strings.ct_eq`, a
/// length-checked, non-early-exiting byte compare
/// (`motes/http/src/strings.mo:326`) -- the same discipline as `crypto`'s
/// `Ct.eq`, minus the OpenSSL dependency at request time. That matters
/// because `crypto` is COMPILED-ONLY (`CryptoRandom` reaches `RAND_bytes`
/// through FFI, `motes/crypto/src/random.mo:10-12`), so the only place this
/// module may touch it is MINTING, behind the seam below.
///
/// MINTING is a `Unit -> IO String` SEAM, not a direct call. Two reasons,
/// both from the tree: `Random.token CryptoRandom.new 32` cannot run under
/// the interpreter at all (OpenSSL FFI), and a test that had to mint a real
/// token could not run in the test sweep. Tests inject a fixed token; the
/// binary injects `Auth.mint_crypto`.
use init::string {}
use std::io {IO.read_file, IO.write_file, IO.file_exists, IO.get_env}
use std::path {Path, Path.of, Path.to_string, Path.join}
use std::process {exec_cmd}
use std::random {Random, RandomError, Random.token}
use crypto::random {CryptoRandom}
use json::json {
    Json, Json.parse, Json.to_string, Json.make_object_pairs, Json.make_str,
    Json.get_object, Json.get_str, Json.object_get,
}
use http::types {Response, Status.internal_server_error}
use moon::handler_t {HandlerT, HttpError}
use moon::middleware_t {MiddlewareT.auth_bearer_ct}
use moon::context {Ctx}

// ── where the token lives ───────────────────────────────────────────────

/// The token file's name inside the weaver home.
pub def Auth.token_file_name : String := "web.token"

/// The absolute path the board reads and mints: `WEAVER_WEB_TOKEN_FILE` when
/// set (tests and a sandboxed run), else `HOME/.weaver/web.token`.
///
/// `HOME` rather than `PWD`: this is a per-user secret, and a run from a
/// different directory must find the same one.
pub def Auth.token_path : IO (Option Path) := do {
    let explicit <- IO.get_env "WEAVER_WEB_TOKEN_FILE";
    match explicit {
        Option.some p =>
            let t : String := String.trim p in
            if String.is_empty t
            then IO.pure Option.none
            else IO.pure (path_or_none t),
        Option.none => do {
            let home <- IO.get_env "HOME";
            match home {
                Option.none => IO.pure Option.none,
                Option.some h =>
                    let t : String := String.trim h in
                    if String.is_empty t
                    then IO.pure Option.none
                    else IO.pure (path_or_none (String.concat t "/.weaver/web.token")),
            }
        },
    }
}

/// A non-empty path string as a `Path`, or none. `Path.of` is the checked
/// constructor -- `Path.path` is reserved for `std/src/path.mo` itself, and a
/// raw path constructor call elsewhere is a style-ratchet regression.
def path_or_none (s : String) : Option Path :=
    match Path.of s {
        Result.ok p => Option.some p,
        Result.err _ => Option.none,
    }

// ── minting ─────────────────────────────────────────────────────────────

/// A fresh 32-byte token as unpadded base64url (43 characters), from the OS
/// RNG. COMPILED ONLY: reaches OpenSSL through `CryptoRandom`.
///
/// `Random.token` answers `Result RandomError String`; a failure here is the
/// one case where refusing to start is right (an unauthenticated board is
/// worse than a board that never opened), so it is answered with "" and
/// `Auth.gate` then refuses every request.
pub def Auth.mint_crypto (_ : Unit) : IO String := do {
    let r <- Random.token CryptoRandom.new 32i64;
    match r {
        Result.ok t => IO.pure t,
        Result.err _ => IO.pure "",
    }
}

/// The token file's JSON: `{"token": "..."}`.
///
/// A record rather than a bare token so a human opening the file sees what it
/// is, and so a later field (an owner, an expiry) can be added without
/// reinterpreting the file. The READER (`Auth.parse_token_file`) also accepts
/// a hand-written bare token, because an operator rotating the secret should
/// not have to hand-build JSON.
def token_json (token : String) : String :=
    Json.to_string (Json.make_object_pairs [Pair.pair "token" (Json.make_str token)])

/// The token in a file's text: the JSON record's `token`, or -- for a file a
/// human wrote by hand -- the trimmed contents when they are not that record.
/// None when neither yields something non-empty.
pub def Auth.parse_token_file (text : String) : Option String :=
    let t : String := String.trim text in
    if String.is_empty t then Option.none
    else match Json.parse t {
        Result.err _ => Option.some t,
        Result.ok j => match Json.get_object j {
            Result.err _ => Option.some t,
            Result.ok obj => match Json.object_get "token" obj {
                Option.none => Option.some t,
                Option.some jt => match Json.get_str jt {
                    Result.err _ => Option.some t,
                    Result.ok s =>
                        let got : String := s in
                        if String.is_empty got then Option.none else Option.some got,
                },
            },
        },
    }

/// Read the token at `path`; none when the file is missing, unreadable, or
/// carries no token.
pub def Auth.read_token (path : Path) : IO (Option String) := do {
    let read <- IO.read_file path;
    match read {
        Result.err _ => IO.pure Option.none,
        Result.ok text => IO.pure (Auth.parse_token_file text),
    }
}

/// Write `token` to `path`, then narrow the file to 0600.
///
/// There is no `chmod` native: `stream_open`'s create path is 0644
/// (`runtime/src/platform_posix.c:2687`) and that is the only mode the
/// runtime offers, so the restriction is a post-create `chmod`, exactly as
/// `std`'s own tests do it (`std/src/io_file_tests.mo:118`). A `chmod` that
/// fails leaves a 0644 token, which is reported (false) rather than ignored.
pub def Auth.write_token (path : Path) (token : String) : IO Bool := do {
    let written <- IO.write_file path (token_json token);
    match written {
        Result.err _ => IO.pure false,
        Result.ok _ => do {
            let rc <- exec_cmd "chmod" ["600", Path.to_string path];
            IO.pure (rc == 0)
        },
    }
}

/// The token to serve with, minting one only when the file holds none.
///
/// `mint` is the seam (`Auth.mint_crypto` in the binary). An existing token is
/// never overwritten, so a token a user is already using survives a restart.
pub def Auth.ensure (path : Path) (mint : Unit -> IO String) : IO (Option String) := do {
    let existing <- Auth.read_token path;
    match existing {
        Option.some t => IO.pure (Option.some t),
        Option.none => do {
            let fresh <- mint unit;
            if String.is_empty fresh
            then IO.pure Option.none
            else do {
                let wrote <- Auth.write_token path fresh;
                if wrote then IO.pure (Option.some fresh) else IO.pure Option.none
            }
        },
    }
}

// ── the gate ────────────────────────────────────────────────────────────

/// `next` behind the bearer check. Applied as the outermost layer of the
/// server's handler, so every route underneath is authenticated by
/// construction.
///
/// An EMPTY `token` refuses every request rather than admitting them. This is
/// not defensive padding: `MiddlewareT.auth_bearer_ct` compares the header's
/// token against the expected string, and an empty expected value would match
/// a bare `Authorization: Bearer ` header. Failing closed here is what makes
/// "no token configured" a refusal instead of an open door.
pub def Auth.gate (token : String) (next : HandlerT IO Response) : HandlerT IO Response :=
    if String.is_empty token
    then HandlerT.mk (fn (_ : Ctx) => IO.pure (Result.ok Auth.refuse))
    else MiddlewareT.auth_bearer_ct token next

/// The response an unconfigured board answers: 500 with the operator's fix
/// named, and no hint about the plan repo.
pub def Auth.refuse : Response :=
    Response.text Status.internal_server_error "weaver_web: no auth token configured (see README)\n"

/// Whether a token file exists at all -- the health route reports this
/// without revealing the value.
pub def Auth.token_present (path : Option Path) : IO Bool :=
    match path {
        Option.none => IO.pure false,
        Option.some p => IO.file_exists p,
    }

/// A `HandlerT`'s value, for tests that drive the gate without a socket.
pub def Auth.run (h : HandlerT IO Response) (ctx : Ctx) : IO (Result HttpError Response) :=
    HandlerT.run h ctx
