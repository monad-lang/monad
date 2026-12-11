/// weaver_web: the read-only plan board (the web plan's W1).
///
/// WHAT THIS BINARY IS: one loopback HTTP listener that lists a plan repo,
/// renders one plan, and answers a health probe. It reads no project
/// settings, opens no database, starts no session and writes no file except
/// its own token. Everything it serves sits behind `Auth.gate`, applied as
/// the outermost layer, so no route can be added behind an open door.
///
/// THE LOOPBACK DECISION, which is the one place this differs from the web
/// plan's wording: the plan cites `Server.serve_concurrent` as the substrate,
/// but that entry binds `0.0.0.0:port` through `IO.tcp_listen` and takes no
/// host (`motes/moon/src/server.mo:680-690`). A board that must never be
/// exposed off-host cannot use it. This binary uses the
/// `HandlerT`/`RouterT`/`ServerConfig` trio instead --
/// `Server.start_t` with `ServerConfig.with_host "127.0.0.1"`
/// (`motes/moon/src/server.mo:435-441`, `:1409-1416`) -- which is BOTH
/// concurrent (a fiber per connection, `Server.accept_loop_with`, `:1370`)
/// and host-pinned. That correction is recorded in the plan.
///
/// THE PLAN-FILE SEAM: every plan-repo and page-rendering call goes through
/// `render.mo`, so this module names no plan-file type. That is a layering
/// choice, not a workaround: the binary's job is the HTTP surface -- the
/// routes, the port, the startup ladder -- and a `PlanDoc` or a `BoardPage`
/// in its own signatures would make it a second view layer. `render` is the
/// one module that knows both a repo and a page.
///
/// THE PORT: `WEAVER_WEB_PORT` (default 8787), parsed by hand rather than by
/// `clap` -- the board has one flag today, and `#[derive Cli]`'s
/// one-constructor form is a flags-only spec (`motes/clap/src/args.mo:774`),
/// which cannot also model a bare `--help`-only program cleanly. When W2 adds
/// verbs, this switches to a `#[derive Cli]` ADT the way `monadup` does
/// (`motes/monadup/src/command.mo`).
use init::string {}
use std::io {IO.println, IO.write_stderr, IO.get_env}
use std::path {Path, Path.to_string}
use http::types {Response, Status.ok, Status.not_found, Status.bad_request, Status.internal_server_error}
use moon::context {Ctx}
use moon::router {RouteT, RouterT.get, RouterT.route}
use moon::handler_t {HandlerT, HandlerT.lift_io, HandlerT.pure}
use moon::server {ServerConfig, ServerConfig.on, ServerConfig.with_host, ServerHandleT, Server.start_t, Server.wait_t}
use std::concurrent::fiber {FiberError, FiberError.message}
use weaver_web::auth {
    Auth.token_path, Auth.mint_crypto, Auth.ensure, Auth.gate, Auth.refuse,
    Auth.token_present, Auth.read_token,
}
use weaver_web::config {
    WvConfig.port_default, WvConfig.host_loopback, WvConfig.port_of_env,
}
use weaver_web::render {
    Render.index, Render.plan, Render.miss_page, Render.repo_label,
    Render.no_repo_text, RenderMiss,
}

// ── the routes ──────────────────────────────────────────────────────────

/// `GET /` -- the board.
///
/// Every handler here is a `HandlerT`, because that is what `RouterT.get`
/// takes (`motes/moon/src/router.mo:359`); the older `Request -> IO Response`
/// shape belongs to the `Router.*` API, which this binary does not use. The
/// request itself is never needed: the repo comes from the environment.
def index_handler : HandlerT IO Response := do {
    let page <- HandlerT.lift_io (Render.index unit);
    match page {
        Result.err text => HandlerT.pure (Response.text Status.bad_request text),
        Result.ok html => HandlerT.pure (Response.html Status.ok html),
    }
}

/// `GET /plans/:key` -- one plan.
///
/// `:key` is matched against the listing's basenames (`Render.plan` ->
/// `Board.page_by_key`), so a name that is not one of them --
/// `../../etc/passwd` included -- is a 404 and never a filesystem read.
def plan_handler : HandlerT IO Response := do {
    let ctx <- HandlerT.ask_io;
    let key : String := Option.get_or_default "" (Ctx.param "key" ctx);
    let page <- HandlerT.lift_io (Render.plan key);
    HandlerT.pure (plan_response key page)
}

/// The plan route's status/body decision, in one place: a missing repo is
/// the operator's problem (400), and a name the repo does not list is a 404.
///
/// Written as two nested one-constructor matches rather than one match with
/// `Result.err RenderMiss.no_repo` patterns: a NESTED constructor pattern
/// (`Result.err <ctor>`) is the shape this parser refuses with `expected
/// '('` at the enclosing `do`/`match`. Splitting on `Result` first and then
/// on `RenderMiss` keeps every pattern one constructor deep.
def plan_response (key : String) (page : Result RenderMiss String) : Response :=
    match page {
        Result.ok html => Response.html Status.ok html,
        Result.err miss => miss_response key miss,
    }

def miss_response (key : String) (miss : RenderMiss) : Response :=
    match miss {
        RenderMiss.no_repo => Response.text Status.bad_request Render.no_repo_text,
        RenderMiss.no_such_plan => Response.html Status.not_found (Render.miss_page key),
    }

/// `GET /healthz` -- liveness plus whether the token file exists. It answers
/// no plan data and no token VALUE, so it is safe to probe and safe to leave
/// unauthenticated; it sits BEHIND `Auth.gate` anyway, because a route that
/// is exempt from the gate is the shape that later grows a payload.
def health_handler : HandlerT IO Response := do {
    let tp <- HandlerT.lift_io Auth.token_path;
    let present <- HandlerT.lift_io (Auth.token_present tp);
    let body : String := if present then "token: present\n" else "token: missing\n";
    HandlerT.pure (Response.text Status.ok (String.concat "ok\n" body));
}

/// The routes, for `RouterT.route`. `/plans/:key` is under a literal prefix
/// and the key is a single segment, so the wildcard form is not needed.
def routes : List RouteT :=
    [RouterT.get "/" index_handler,
        RouterT.get "/plans/:key" plan_handler,
        RouterT.get "/healthz" health_handler]

// ── the handler the server gets ─────────────────────────────────────────

/// The router, wrapped in the bearer check. The order is the point: `gate`
/// takes `next` and returns a handler that runs the check FIRST, so this is
/// the only composition that exists.
pub def WvApp.of_token (token : String) : HandlerT IO Response :=
    Auth.gate token (RouterT.route routes)

/// Build the app the way `main` does: resolve the token file, then serve
/// behind it. `Option.none` is a board with no token configured, and it
/// answers 500 to EVERY request -- `Auth.refuse`, not an open door.
pub def WvApp.of_env : IO (HandlerT IO Response) := do {
    let tp <- Auth.token_path;
    match tp {
        Option.none => IO.pure (Auth.gate "" (RouterT.route routes)),
        Option.some path => do {
            let existing <- Auth.read_token path;
            match existing {
                Option.none => IO.pure (Auth.gate "" (RouterT.route routes)),
                Option.some t => IO.pure (WvApp.of_token t),
            }
        },
    }
}

// ── the startup ladder ──────────────────────────────────────────────────

/// Report a startup failure and ask for exit 1. Every rung of the ladder
/// below reports through this one spelling.
def fail (msg : String) : IO I64 := do {
    IO.write_stderr (String.concat "weaver_web: " (String.concat msg "\n"));
    IO.pure 1
}

/// Start the listener and report what it is serving. Split out of `main` so
/// the startup ladder stays one `match` deep per stage -- a five-deep nested
/// match is the shape the checker struggles with, and each stage here has its
/// own small def.
def start_server (port : U16) (token_path : Path) (app : HandlerT IO Response) : IO I64 := do {
    let shown <- Render.repo_label unit;
    let cfg : ServerConfig :=
        ServerConfig.with_host WvConfig.host_loopback (ServerConfig.on port);
    let started <- Server.start_t cfg app;
    match started {
        Result.err e => fail e,
        Result.ok h => do {
            let _ <- IO.println (String.concat "weaver_web listening on http://"
                (String.concat WvConfig.host_loopback (String.concat ":"
                    (String.concat (U16.to_string port) "/"))));
            let _ <- IO.println (String.concat "  plans: " shown);
            let _ <- IO.println (String.concat "  token: " (Path.to_string token_path));
            let _ <- IO.println "  send it as: Authorization: Bearer <token>";
            serve_wait h
        },
    }
}

/// Have a token (minting one if the file is empty), then serve.
def serve_with (port : U16) (token_path : Path) : IO I64 := do {
    let token <- Auth.ensure token_path Auth.mint_crypto;
    match token {
        Option.none => fail (String.concat "could not read or mint the token at " (Path.to_string token_path)),
        Option.some t => start_server port token_path (WvApp.of_token t),
    }
}

/// Resolve the token file, then serve.
def serve_at (port : U16) : IO I64 := do {
    let token_path <- Auth.token_path;
    match token_path {
        Option.none => fail "no HOME and no WEAVER_WEB_TOKEN_FILE: cannot place the token",
        Option.some tp => serve_with port tp,
    }
}

/// Wait for the accept loop, reporting why it ended. A shutdown closes the
/// listener, which surfaces as a cancellation or an accept failure; the
/// cancellation is a clean exit (0), and `never_started` is the server's own
/// error. Both constructors are named -- a `_` arm here would consume `e`
/// and leave the next use affine-violating.
def serve_wait (h : ServerHandleT) : IO I64 := do {
    let r <- Server.wait_t h;
    match r {
        Result.ok _ => IO.pure 0,
        Result.err e => match e {
            FiberError.cancelled => IO.pure 0,
            FiberError.never_started => fail (FiberError.message FiberError.never_started),
        },
    }
}

pub def main (_args : List String) : IO I64 := do {
    let port_r <- WvConfig.port_of_env;
    match port_r {
        Result.err msg => fail msg,
        Result.ok port => serve_at port,
    }
}
