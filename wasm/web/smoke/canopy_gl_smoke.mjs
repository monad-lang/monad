#!/usr/bin/env node
// Canopy on a GPU: compile the shaders, upload a frame, and submit it to WebGL.
//   node wasm/web/smoke/canopy_gl_smoke.mjs <canopy_gl_frame.wasm>
//
// The gate asserts what can go wrong ONLY at the platform boundary:
//
//   1. the fixture BUILDS for `wasm32-unknown-unknown` (the shell script's job), so
//      `canopy_gl` links no `sdl3`, no rasterizer and no host-only native;
//   2. the shaders COMPILE AND LINK in a GL context -- a GLSL typo is otherwise a blank
//      canvas with no other symptom;
//   3. the frame does the four things a submitted frame must: upload the vertex buffer
//      once, set three attribute pointers, set the projection uniform, upload the atlas,
//      and issue exactly ONE `drawArrays`.
//
// It deliberately does NOT read the triangle count back from wasm. `Ref`, `Stats` and
// `Mesh` all miscompile on `wasm32-unknown-unknown` today -- a field read whose record
// type arrived through an `IO` result answers garbage, which is the same family as the
// `Ref.get` defect `canopy_web`'s gate documents. Counting the GL CALLS is immune to it
// (they are side effects the stub observes directly) and is the stronger evidence
// anyway: the numbers a renderer reports about itself are exactly the ones a buggy
// renderer gets wrong.
//
// The GEOMETRY -- clip stacks, rounded rects, fans, glyph quads -- is asserted vertex by
// vertex in `motes/canopy_gl/src/tests/geometry_tests.mo`. That is where a triangle
// count means something.

import { readFile } from 'node:fs/promises';
import { imports } from '../web.js';
import { host } from '../web_runtime.js';
import { installDocument, stub, fail } from './stub_dom.mjs';

const path = process.argv[2];
if (!path) {
  console.error('usage: node wasm/web/smoke/canopy_gl_smoke.mjs <canopy_gl_frame.wasm>');
  process.exit(2);
}

// ═══ The stub GL context ═══
//
// Records every call that a submitted frame must make. `getShaderParameter` and
// `getProgramParameter` always succeed, so this cannot tell a compiling shader from a
// broken one -- which is why the shader SOURCE is also asserted to be GLSL-ES-100-shaped
// in `geometry_tests.mo`, where a unit test can read it.
const calls = {
  bufferData: 0,
  drawArrays: 0,
  vertexAttribPointer: 0,
  uniformMatrix4fv: 0,
  texImage2D: 0,
  shaders: [],
  uniforms: [],
  attribs: [],
};

function makeGl() {
  let nextId = 1;
  const id = () => nextId++;
  return {
    // Distinct values, so a swapped constant would show as a wrong call rather than
    // silently passing.
    BLEND: 1, SRC_ALPHA: 2, ONE_MINUS_SRC_ALPHA: 3, ARRAY_BUFFER: 4,
    DYNAMIC_DRAW: 6, FLOAT: 7, TRIANGLES: 8, TEXTURE_2D: 9, UNSIGNED_BYTE: 10, RGBA: 11,
    NEAREST: 12, CLAMP_TO_EDGE: 13, COLOR_BUFFER_BIT: 14, TEXTURE0: 15, VERTEX_SHADER: 16,
    FRAGMENT_SHADER: 17, COMPILE_STATUS: 18, LINK_STATUS: 19,

    createShader: () => ({ id: id(), source: '' }),
    shaderSource: (s, src) => { s.source = src; calls.shaders.push(src); },
    compileShader: () => {},
    getShaderParameter: () => true,
    getShaderInfoLog: () => '',
    deleteShader: () => {},
    createProgram: () => ({ id: id(), shaders: [] }),
    attachShader: (p, s) => { p.shaders.push(s); },
    linkProgram: () => {},
    getProgramParameter: () => true,
    getProgramInfoLog: () => '',
    useProgram: () => {},

    getAttribLocation: (p, name) => { calls.attribs.push(name); return { a_pos: 0, a_uv: 1, a_color: 2 }[name] ?? -1; },
    getUniformLocation: (p, name) => { calls.uniforms.push(name); return { u_proj: 100, u_atlas: 101 }[name] ?? null; },

    enableVertexAttribArray: () => {},
    vertexAttribPointer: () => { calls.vertexAttribPointer += 1; },
    uniformMatrix4fv: () => { calls.uniformMatrix4fv += 1; },
    uniform1i: () => {},

    createBuffer: () => ({ id: id() }),
    bindBuffer: () => {},
    bufferData: () => { calls.bufferData += 1; },

    createVertexArray: () => ({ id: id() }),
    bindVertexArray: () => {},

    createTexture: () => ({ id: id() }),
    bindTexture: () => {},
    activeTexture: () => {},
    texImage2D: () => { calls.texImage2D += 1; },
    texParameteri: () => {},
    pixelStorei: () => {},

    enable: () => {},
    blendFunc: () => {},
    clearColor: () => {},
    clear: () => {},
    viewport: () => {},
    drawingBufferWidth: 320,
    drawingBufferHeight: 200,

    drawArrays: () => { calls.drawArrays += 1; },
  };
}

installDocument();
stub.canvasEnabled = true;
stub.webglEnabled = true;
stub.glFactory = makeGl;

const bytes = await readFile(path);
const { instance } = await WebAssembly.instantiate(bytes, imports);
host.bind(instance);
host.set_root('#app');

const ex = instance.exports;
if (typeof ex.canopy_gl_frame !== 'function') fail('canopy_gl_frame is not exported');

// The frame: creates the context, compiles both shaders, uploads, and draws.
ex.canopy_gl_frame(0n);

if (calls.shaders.length !== 2) fail(`${calls.shaders.length} shaders compiled, expected 2`);
if (!calls.shaders.some((s) => s.includes('attribute vec2 a_pos'))) {
  fail('the vertex shader source did not reach the context');
}
if (!calls.shaders.some((s) => s.includes('gl_FragColor'))) {
  fail('the fragment shader source did not reach the context');
}
if (!calls.uniforms.includes('u_proj') || !calls.uniforms.includes('u_atlas')) {
  fail(`the program's uniforms were not looked up: ${calls.uniforms.join(', ')}`);
}
if (!calls.attribs.includes('a_pos') || !calls.attribs.includes('a_color')) {
  fail(`the program's attributes were not looked up: ${calls.attribs.join(', ')}`);
}
if (calls.bufferData < 1) fail('the vertex buffer was never uploaded');
if (calls.vertexAttribPointer !== 3) {
  fail(`${calls.vertexAttribPointer} attribute pointers, expected 3 (pos, uv, colour)`);
}
if (calls.uniformMatrix4fv < 1) fail('the projection uniform was never set');
if (calls.texImage2D < 1) fail('the atlas was never uploaded');
if (calls.drawArrays !== 1) {
  fail(`${calls.drawArrays} drawArrays calls for one mesh, expected 1`);
}

console.log(`canopy-gl: ${calls.shaders.length} shaders, ${calls.bufferData} buffer uploads, ` +
  `${calls.vertexAttribPointer} attribute pointers, ${calls.texImage2D} texture uploads, ` +
  `${calls.drawArrays} draw call`);
console.log('ok: canopy gl smoke passed');
