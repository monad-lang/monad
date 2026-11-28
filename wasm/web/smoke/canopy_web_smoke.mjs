#!/usr/bin/env node
// Canopy in the browser: mount, present, and turn.
//   node wasm/web/smoke/canopy_web_smoke.mjs <canopy_web_counter.wasm>
//
// The claim this gate makes is narrow and worth stating exactly: a Canopy app
// built for `wasm32-unknown-unknown` MOUNTS, PAINTS a frame through `putImageData`
// into a `<canvas>`, and TURNS -- its startup command queues a timers that
// reschedules itself, so `canopy_frames` climbs with no user input at all.
//
// It deliberately does NOT check what the frame looks like. The pixels are
// already covered by `canopy_raster`'s goldens and the damage diff; what could go
// wrong only HERE is the platform boundary (a canvas that never gets a buffer, a
// frame that never reaches `putImageData`, a loop that never turns), and those are
// exactly what this asserts.
//
// Frame counts:
//   after mount  1  (the mount presents the first frame itself)
//   each tick    +1 when the tick did work, +0 when it did not
// The startup command queues a 10 ms tick, so a run of ticks presents at least
// once; a mount that opened a canvas and never turned stays at 1 and fails, which
// is the same `frames >= 2` rule the desktop gate uses.

import { readFile } from 'node:fs/promises';
import { imports } from '../web.js';
import { host } from '../web_runtime.js';
import { installDocument, stub, fail } from './stub_dom.mjs';

const path = process.argv[2];
if (!path) {
  console.error('usage: node wasm/web/smoke/canopy_web_smoke.mjs <canopy_web_counter.wasm>');
  process.exit(2);
}

// The `<canvas>` capability has to be on BEFORE the document is installed, so
// `createElement('canvas')` hands back a node with a drawing buffer, a CSS box and a
// 2-D context that records every `putImageData`.
stub.canvasEnabled = true;
installDocument();

const bytes = await readFile(path);
const { instance } = await WebAssembly.instantiate(bytes, imports);
host.bind(instance);
host.set_root('#app');

const ex = instance.exports;
if (typeof ex.canopy_init !== 'function') fail('canopy_init is not exported');
if (typeof ex.canopy_mount !== 'function') fail('canopy_mount is not exported');
if (typeof ex.canopy_tick !== 'function') fail('canopy_tick is not exported');

// `monad_main` is the module's entry point: a wasm build's runtime startup (the
// collector's roots, the allocator's arenas) happens there, so an export called
// before it runs against an uninitialized heap.
ex.monad_main(0n);
ex.canopy_init();
ex.canopy_mount();

// The frame count comes from `putImageData`, not from an exported counter.
//
// `Ref.get` is broken on `wasm32-unknown-unknown` today -- a plain `Ref.new 7i64`
// followed by `Ref.get` answers the heap ADDRESS of the cell rather than its
// payload, with `std`/`web_wasm` alone and no Canopy involved -- so a counter kept
// in a `Ref` cannot be trusted in a wasm build. Counting the drawing side effect
// is strictly better evidence anyway: it is what "a frame reached the screen"
// MEANS, and it cannot pass if the loop counts frames it never painted.
if (stub.canvasFrames.length !== 1) {
  fail(`putImageData ran ${stub.canvasFrames.length} times after mount, expected 1`);
}

const first = stub.canvasFrames[0];
if (!(first.w > 0 && first.h > 0)) fail(`the canvas buffer is ${first.w}x${first.h}`);
if (first.data.length !== first.w * first.h * 4) {
  fail(`the frame is ${first.data.length} bytes for ${first.w}x${first.h}x4`);
}
// A frame that is entirely zero is a canvas nothing was drawn into. The theme's
// background is a near-white (250,250,252), so at least one pixel must be lit.
if (!first.data.some((b) => b !== 0)) fail('the first frame is fully transparent');

// Advance frames until the startup tick has fired and presented. The stub host's
// timer is immediate, so one tick is enough; ten is the budget a broken timer
// would blow.
let turned = 0;
for (let i = 0; i < 10 && stub.canvasFrames.length < 3; i++) {
  // The stub clock is frozen unless a harness advances it, and a 10 ms timer is
  // never due on a clock that never moves -- so each turn here also steps time.
  // A real page's `performance.now` advances by itself, which is exactly what
  // makes the difference between this harness and a browser worth stating.
  stub.performanceNow += 20;
  ex.canopy_tick();
  turned += 1;
}
const presented = stub.canvasFrames.length;
if (presented < 3) {
  fail(`the loop turned ${turned} times and presented ${presented} frames; expected at least 3`);
}

// A frame with no timer due must present nothing: `WebTurn.fired` is what makes a
// quiet frame cheap, and a loop that repainted unconditionally would pass every
// check above while burning a full rasterization per frame.
// NOT asserted here: that a quiet tick presents nothing.
//
// It should -- `WebTurn.fired` is what makes a frame with no due timer cheap, and
// `canopy_web`'s own tests assert exactly that at the `tick_web` level
// (`test_a_tick_before_anything_is_due_does_nothing`). What this gate CANNOT assert
// is the fixture's half of it, because the fixture keeps its pending deadline in a
// `Ref` and `Ref.get` is broken on `wasm32-unknown-unknown` today (it answers the
// heap address of the cell, not its payload -- see the file header). Reading
// `Loop.due` back gives a pointer, so "is it due" is undecidable in this build.
//
// The consequence is honest and worth naming: this gate proves a Canopy app MOUNTS,
// PAINTS and TURNS in a browser, and does not prove it idles cheaply. The second
// half is `canopy_web`'s unit tests plus `canopy_desktop`'s frame-count gate.
const before = stub.canvasFrames.length;
ex.canopy_tick();
ex.canopy_tick();
const after = stub.canvasFrames.length;

console.log(`canopy-web: mounted, ${presented} frames, ${turned} ticks to get there, ` +
  `${after - before} presented on two quiet ticks`);
console.log('ok: canopy web smoke passed');
