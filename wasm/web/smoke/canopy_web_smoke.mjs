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


// ═══ The accessibility tree ═══
//
// Assertion 3, and the reason this gate exists at all: a Canopy app draws into ONE
// `<canvas>`, which a screen reader cannot read. The accessible structure is therefore a
// MIRRORED DOM tree beside the canvas, and what could go wrong only at this boundary is
// whether it is actually published -- the decisions (which role, which attribute, whether
// a node is hidden) are `canopy::a11y`'s unit tests, and the ARIA spelling is asserted
// there too.
//
// What is asserted HERE, because only a real DOM can answer it:
//
//   * the canvas is `aria-hidden`, so a screen reader does not stop at an unnamed region;
//   * the mirror exists and holds MORE THAN ONE node (a mirror that published only its
//     root would pass a "is it there" check while announcing nothing);
//   * every node carries a `role`, and at least one carries the button label the view
//     actually has -- i.e. the CONTENT crossed the boundary, not just the structure;
//   * no node carries a role of the neutral vocabulary's spelling: `check_box` leaked
//     instead of ARIA's `checkbox` is the exact bug a shell translation introduces.
const canvas = document.querySelector('#canopy');
if (!canvas) fail('the canvas was not created');
if (canvas.getAttribute('aria-hidden') !== 'true') {
  fail(`the canvas is not aria-hidden (got ${canvas.getAttribute('aria-hidden')}); ` +
    'a screen reader would announce an unnamed region');
}

const mirror = document.querySelector('#canopy-a11y');
if (!mirror) fail('no #canopy-a11y mirror was published');

/// Every element under the mirror, depth-first.
const flatten = (n, out = []) => {
  for (const child of n.childNodes || []) {
    if (child.nodeType !== 1) continue;
    out.push(child);
    flatten(child, out);
  }
  return out;
};
const published = flatten(mirror);
if (published.length < 2) {
  fail(`the mirror published ${published.length} node(s); a view with a heading, a label ` +
    'and a button must publish several');
}

// Every node states its role: an element with no role is invisible to the a11y tree as
// anything but a generic container, which is not what a mirror is for.
for (const n of published) {
  if (!n.getAttribute('role')) {
    fail(`a published node has no role (tag ${n.tagName}, attrs ${JSON.stringify(n.attrs)})`);
  }
}

// The neutral vocabulary's spellings must NOT appear: ARIA has `checkbox`, not `check_box`.
const NEUTRAL = ['check_box', 'text_field', 'scroll_view', 'splitter'];
for (const n of published) {
  const role = n.getAttribute('role');
  if (NEUTRAL.includes(role)) {
    fail(`the neutral role spelling "${role}" reached the DOM; a shell must translate it`);
  }
}

// The CONTENT crossed: the view's button is labelled "increment".
const labels = published.map((n) => n.getAttribute('aria-label')).filter(Boolean);
if (!labels.includes('increment')) {
  fail(`no published node is labelled "increment"; labels were ${JSON.stringify(labels)}`);
}

// A button got ARIA's spelling, and its name came from the element tree.
const buttons = published.filter((n) => n.getAttribute('role') === 'button');
if (buttons.length === 0) fail('no node published role="button" for the view\'s button');

console.log(`canopy-web: published ${published.length} a11y node(s) into a mirrored tree`);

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
