# weaver_web

The browser face of weaver fleets — a **read-only plan board** in W1, per
`plans/implementations/2026-12-04-weaver-web.md`.

W1 serves three things:

- `GET /` — every plan in the repo the operator configured, as a table
  (key, title, status, completion, updated).
- `GET /plans/:key` — one plan: its frontmatter line, its next action, its
  body rendered as Markdown, and its changelog.
- `GET /healthz` — `ok` plus whether the token file exists. No plan data, no
  token value, and behind the gate like everything else.

Every route is behind a bearer token, and the listener is loopback-only.

## Running it

```bash
monad build weaver_web
WEAVER_PLAN_REPO=../monad-plans ./weaver_web      # or ~/.weaver/plans
```

On first run it mints `~/.weaver/web.token` (0600) and prints where it is.
Then:

```bash
curl -H "Authorization: Bearer $(jq -r .token ~/.weaver/web.token)" \
     http://127.0.0.1:8787/
```

| Variable | Meaning |
|---|---|
| `WEAVER_PLAN_REPO` | the plans repo; falls back to `~/.weaver/plans` |
| `WEAVER_WEB_TOKEN_FILE` | where the token lives; falls back to `~/.weaver/web.token` |
| `WEAVER_WEB_PORT` | listen port, default `8787`, must be `1..65535` |

## Security posture

- **Loopback only.** `ServerConfig.with_host "127.0.0.1"` is a constant in
  `main.mo`, not a flag. Multi-host means a TLS-terminating proxy in front of
  that listener; there is no server-side TLS in `motes/tls` to pretend
  otherwise.
- **Bearer token on every request**, applied as the OUTERMOST handler layer
  (`Auth.gate`), so a route added later cannot be reachable without it. The
  compare is `MiddlewareT.auth_bearer_ct`, which uses the non-early-exiting
  `Strings.ct_eq`.
- **Fails closed.** An empty/unmintable token refuses every request rather
  than admitting them.
- **Escaped output.** Plan bodies render through `Markdown.to_html` with the
  DEFAULT options (`allow_raw_html := false`, `safe_urls := true`), and every
  scalar goes through `xml_html`'s escaping serializer — a plans repo is
  someone else's text.
- **No path traversal.** `:key` is matched against the listing's basenames, so
  `../../etc/passwd` is a 404, never a file read.
- **No project settings.** W1 reads no `.weaver/config.toml`, so it needs no
  trust prompt, and it shows the operator's repo rather than a project's.

## Layout

| File | Role |
|---|---|
| `src/main.mo` | the listener, the routes, the port parse |
| `src/auth.mo` | token file, mint seam, the bearer gate |
| `src/board.mo` | the plan repo read model → rows / one page |
| `src/pages.mo` | pure HTML: index, plan, 404 |
| `src/render.mo` | plan repo → rendered strings (the seam `main` calls) |
| `src/lib.mo` | the library root: re-exports `board` and `pages` |

## The checker bug this mote found, and how it was fixed

The first draft of this mote could not typecheck its binary. A module that
imported **both** a `moon` surface (`handler_t`, `middleware_t`, `context`,
`session`, `server`) **and** anything from the `weaver` chain
(`weaver::plan_file`, `weaver::store`, `weaver::settings`, or a mote reaching
them) aborted the checker:

```
meta_eval_invoke: applying the meta-def to its TypeInfo argument failed:
ce_case_index_out_of_bounds 2
```

Two `use` lines and a dummy def reproduced it, with no value referenced, and
it reproduced in stock `motes/weaver` too — so it was a compiler bug, not
this mote's. The trigger turned out to be one line in
`motes/http/src/cookie.mo`:

```monad
pub type SameSite { lax, strict, none }
```

`lang/src/lower_core_ir.mo` resolved a point-free constructor reference by
its **bare** name alone, across every inductive in scope, taking the
lowest-sorting owner. 29 constructor names in this tree are owned by more
than one inductive, and `none` sorted below `Option`: so every `Option.none`
that lowering reached became `SameSite.none` (tag 2), and the two-constructor
`Option` match that dispatched on it raised `ce_case_index_out_of_bounds 2`.

The fix reads a **qualified** spelling's own qualifier first
(`Option.none` → `Option`), exactly as the type checker's `con_owner_name`
already does for a match scrutinee. A bare `none` keeps the old whole-scope
scan, unchanged. Regression tests:
`lang/src/tests/core_eval_lang_tests.mo`'s
`test_qualified_constructor_spelling_resolves_to_its_own_inductive` (fails
before the fix, passes after) and
`test_unqualified_constructor_spelling_keeps_the_bare_scan` (pins that the
bare spelling's behaviour did not change).

`render.mo` remains, but as layering rather than as a workaround: one module
owns "plan repo → rendered page", and the binary owns "page → response".

## Not in W1

Write paths, the session registry (`sqlite`), the Oak views, WebSocket/SSE
event streams and the MCP face are W2–W4. There is no write path in this
mote, not even a disabled one: the server becomes the single writer in W2.
