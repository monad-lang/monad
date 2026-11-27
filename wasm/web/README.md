# The web profile: loader, runtime and an Oak SPA

The `wasm32-unknown-unknown` ("web") profile produces a freestanding
`.wasm` that a browser page instantiates with a JS import object.

## Files

| File | What it is |
|---|---|
| `web.js` | **Build artifact** (gitignored), rendered by `web_wasm::Glue.loader` from `WebAbi` (`motes/web_wasm/src/web_abi.mo`) through the `jsgen` AST -- there is no `Js.Expr.raw` in it, so the loader's shape is the AST's shape. Exports `start(url, selector)`. |
| `web_runtime.js` | **Build artifact** (gitignored), rendered from `motes/web_wasm/src/runtime_js.mo`. The host behind those imports: DOM node table and reads (`nodeType`/lowercase `tagName`/form `value`/selector `query`/`elementFromPoint`/attribute read/focus), the current-event slot and its selector getters, listener specs/flags and the declarative drag/clipboard effects, window/document/frame/media listeners, async clipboard, fetch with request/response headers, presence-aware storage, console/stdin, monotonic clock, WebCrypto (random + SHA-256), window reload/navigation, the `Keep` state slot, one-shot timers, the `requestAnimationFrame` tick loop and the WebSocket socket table (queue + wake-ups). |
| `float_format.js` | **Build artifact** (gitignored), rendered by `web_wasm::float_js` from `motes/web_wasm/src/float_js.mo`: the `F64.to_string` spelling (shortest round-trip decimal, positional, Rust-compatible), shared by `web_runtime.js` and `smoke/smoke.mjs`. |

All three are written by `scripts/gen-web-js.sh`, which builds and runs three
tiny generators from `examples/gen_*_js.mo`, sanity-checks each output, and
writes them here. `build-try.sh` and the check scripts call it, so a fresh
checkout generates them on demand.

**A project never copies these.** `web_wasm::deploy`'s `WebApp.write_dist`
renders the same three files into a project's `dist/`, so a deployed directory
cannot drift from the toolchain that produced the `.wasm` beside it. See
`monadup new --template oak`.

### `smoke/`: the Node harnesses

Each `*_smoke.mjs` drives a built fixture through the real `../web.js` + `../web_runtime.js`; `scripts/check-wasm-target.sh` and `scripts/check-try.sh` run them.

| File | What it is |
|---|---|
| `stub_dom.mjs` | The stub DOM every Node harness drives the real runtime over. Its `insertBefore` detaches a moved node (as the real DOM does), which the keyed diff's `move` relies on. |
| `stub_gl.mjs` | A recording fake of WebGL2/WebGL1/no WebGL for the GL harnesses: every call becomes `[name, ...args]` with objects as stable labels and typed-array uploads as decoded values. |
| `stub_audio.mjs` | A recording fake of `AudioContext`/`AudioBuffer` (oscillators, buffer sources, gains with automation, `decodeAudioData`) plus an `HTMLMediaElement` surface on stub `<audio>`/`<video>` nodes. Modes: `full`, `none` (no Web Audio), `blocked-play` (the autoplay policy). |
| `smoke.mjs` | Node smoke test for `monad_main` (hello/wide-value fixtures). |
| `export_smoke.mjs` | Node test for `#[export "c"]`: exports, eager `IO`, the exports-only module, and the `Keep` slot. |
| `dom_smoke.mjs` | Node test driving `fixtures/wasm/web_dom.mo` through `web.js` + `web_runtime.js` over the stub DOM, including the read-only introspection report. |
| `new_surface_smoke.mjs` | Node test driving `fixtures/wasm/web_new_surface.mo`: presence-aware storage, monotonic clock, `matchMedia`, `elementFromPoint` + attribute read, `getRandomValues`, request headers, memory probes, and a two-phase SHA-256 finished through a second export. |
| `spa_smoke.mjs` | Node test driving `fixtures/wasm/oak_spa.mo` (mount → two clicks → tick → patch → reset), including the hydration root-mismatch fallback. |
| `nested_spa_smoke.mjs` | Node test driving `fixtures/wasm/oak_spa_nested.mo`: a dynamic list at patch path length 3 (the `Patch.drop_last` regression). |
| `hydrate_smoke.mjs` | Node test that seeds the nested fixture's exact SSR markup and asserts hydration adopts it by identity (0 creates), corrects attributes, trims surplus nodes, and still patches. |
| `keyed_spa_smoke.mjs` | Node test driving `fixtures/wasm/oak_spa_keyed.mo`: reverse/insert/delete keep the same DOM nodes. |
| `event_smoke.mjs` | Node test driving `fixtures/wasm/web_events.mo`: the event snapshot (coordinates, modifiers, key, form value), flag parsing (`c/d/s/o/p`), the drag payload/effects, and the empty slot outside a dispatch. |
| `clipboard_smoke.mjs` | Node test for the two-phase `navigator.clipboard` wrapper: pending, resolved, rejected (`Err` with the DOMException name), and write. |
| `oak_event_smoke.mjs` | Node test driving `fixtures/wasm/oak_events.mo`: lowered handler ids, drag-and-drop payloads reaching `update`, dragover/drop `preventDefault`, and the sync copy/paste path. |
| `subs_smoke.mjs` | Node test driving `fixtures/wasm/oak_subs.mo`: window/document subscriptions and the animation-frame hook. |
| `websocket_smoke.mjs` | Node test driving `fixtures/wasm/web_socket.mo`: `Subscription.websocket` (open/message/close reaching `update`, `Command.ws_send` on the subscribed socket) and the imperative `web_wasm` socket (drain, binary send, close), over a fake `WebSocket`. |
| `webgl_smoke.mjs` | Node test driving `fixtures/wasm/oak_webgl.mo`: `Command.after_render` setup and drawing, canvas fit, the WebGL2 → WebGL1 fallback, a compile-error log and the golden GL stream. |
| `webgl_texture_smoke.mjs` | Node test driving `fixtures/wasm/webgl_texture.mo`: two-phase image loading and texture state. |
| `webgl_triangle_smoke.mjs` | Node test driving `fixtures/wasm/webgl_triangle.mo`: `Buf F32`/`I32`/`U8` uploads, the short-buffer refusals and a missing `OES_element_index_uint`. |
| `audio_smoke.mjs` | Node test driving `fixtures/wasm/oak_sound.mo`: lazy context open, resume-on-gesture, one oscillator per `Command.beep` through an enveloped gain, a filtered noise `Command.hit`, `Command.silence` at the master gain, and `MediaCmd.play`/`pause` reaching the mounted `<audio>`. Run per environment (`full`/`none`/`blocked-play`). |
| `audio_direct_smoke.mjs` | Node test driving `fixtures/wasm/web_audio_direct.mo`: PCM from a `Buf F32` played whole at its declared rate, and a fetch -> `decodeAudioData` -> `Sound` pipeline over a body with NUL bytes in it (which the NUL-terminated `Fetch.read` would truncate). Run per outcome (`ok`/`no_body`/`decode_fail`). |
| `try_abi_smoke.mjs` | Node test for the /try staging ABI: the C-only `try_alloc` export and a `#[export "c"]` def taking a `String` parameter. |
| `try_engine_smoke.mjs` | Node test for `motes/try_engine`: takes a built /try directory, frames the served `sources/` files the way `worker.js` does, evaluates programs through `try_run(sources, source)` and asserts the rendered `value : Type`, including parse/type/lower errors and the no-sources / malformed-payload paths. |
| `try_ui_smoke.mjs` | Node test for `motes/try_ui`: the Oak page's run/poll/render/cancel loop over the stub DOM and a fake Worker. |
| `try_worker_smoke.mjs` | Node test that runs the REAL `worker.js` with its host and served sources beside it (the exact served pairing), pinning the index fetch, the `started` -> `result` protocol, and a module outside the prelude closure resolving. |

## Running an SPA

A program exposes three `#[export "c"]` thunks and calls `motes/oak_wasm`'s
runtime (`fixtures/wasm/oak_spa.mo` is the worked example):

```monad
#[export "c"]
def oak_mount : IO Unit := Runtime.mount prog

#[export "c"]
def oak_dispatch_event (handler : I64) : IO Unit := Runtime.dispatch handler

#[export "c"]
def oak_tick : IO Unit := Runtime.tick app host
```

```bash
monad build --target wasm32-unknown-unknown fixtures/wasm/oak_spa.mo -o app.wasm
```

```html
<script type="module">
  import { start } from './web.js';
  start('./app.wasm', '#app');
</script>
```

`start` sets the mount selector, instantiates the module with the generated
import object, calls `oak_mount()` and starts the tick loop. On every frame
it first dispatches an animation-frame subscription (if the app declares
one), then `oak_tick` folds queued messages, re-renders and patches the DOM;
DOM listeners registered from `data-oak-on-<event>` attributes call
`oak_dispatch_event(id)`. Handler ids come from `Oak.lower` (path + event).

## Checking

`scripts/check-wasm-target.sh` builds and runs every one of these (it needs
`WASI_SDK_PATH`, `node` and `wasmtime`), and runs in CI as the WASM target
proof. It generates `web.js` with `scripts/gen-web-js.sh` before the first
harness that imports it; a fresh checkout has no copy.

## The browser REPL (`/try`)

`https://monad-lang.org/try` runs one Monad module in the browser, using the
self-hosted compiler's own front end compiled to wasm. Two modules:

- `motes/try_engine` is DOM-free and runs in a Web Worker. Its evaluator is
  `eval::run`, the shared recipe `monad eval` and `monad repl` use; /try
  supplies the served sources and the fuel/depth policy, and never imports
  `eval::file`/`eval::session` (which would pull in the filesystem loader).
  It ships **no prelude**: the page fetches the real `init/src/*.mo` files served beside
  the wasm (`sources.json` indexes them), frames their text with
  `docs/site/static/try/sources.js`, and passes it as `try_run`'s first
  argument. `src/sources.mo` parses that payload into module identities (a
  served path names its module: `init/src/lib.mo` is `init`,
  `init/src/prelude.mo` is the ambient `prelude`, `init/src/number.mo` is
  `init.number`), so the program is checked against exactly the files the
  site ships. The engine's only browser import is `try_result`, which
  pushes the rendered result back to the host.
- `motes/try_ui` is the Oak page. It posts the scratchpad to the worker and
  polls `worker_poll` on its animation-frame subscription (a promise never
  re-enters wasm). Cancel terminates the worker, which is also the only way
  to stop a runaway loop.

`scripts/build-try.sh` builds both into `docs/site/static/try/` with the
generated host, the page shell, and the served prelude (`sources/` mirrored
at repo-relative paths plus `sources.json`, every non-test `init/src`
module); `scripts/check-try.sh` builds a temp directory and runs the
staging, worker, engine and UI harnesses. The directory is build output
(only the page shell, `worker.js` and `sources.js` are tracked), so run the
script (or `devenv`'s `docs-serve`, which does) after any checkout, and
restart `zola serve` afterwards -- it snapshots `static/` at startup. `docs/src/try.md` documents the user-facing rules
(`main`, prelude only, the two-million-step budget).
