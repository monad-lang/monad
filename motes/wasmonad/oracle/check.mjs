#!/usr/bin/env node
// The differential oracle: Node's built-in WebAssembly.
//
// usage: check.mjs validate <file> valid|invalid
//        check.mjs invoke  <file> <export> <expected> [args...]
//        check.mjs trap    <file> <export>
//        check.mjs memory  <file> <offset> <len> <hex>
//
// Exit 0 when the oracle agrees, 1 when it disagrees, 2 on a usage/load
// error. The shell script only reads the exit status (exec_cmd reports the
// status, not stdout).
import fs from "node:fs";

const [, , mode, file, ...rest] = process.argv;

function load() {
  return fs.readFileSync(file);
}

try {
  if (mode === "validate") {
    const bytes = load();
    const ok = WebAssembly.validate(bytes);
    const want = rest[0] === "valid";
    process.exit(ok === want ? 0 : 1);
  }
  if (mode === "invoke") {
    const [name, expected, ...args] = rest;
    const inst = new WebAssembly.Instance(new WebAssembly.Module(load()), {});
    const got = inst.exports[name](...args.map(Number));
    process.exit(String(got) === String(expected) ? 0 : 1);
  }
  if (mode === "trap") {
    const [name] = rest;
    const inst = new WebAssembly.Instance(new WebAssembly.Module(load()), {});
    try {
      inst.exports[name]();
      process.exit(1);
    } catch (e) {
      process.exit(e instanceof WebAssembly.RuntimeError ? 0 : 2);
    }
  }
  if (mode === "memory") {
    const [offset, len, hex] = rest;
    const inst = new WebAssembly.Instance(new WebAssembly.Module(load()), {});
    const buf = Buffer.from(inst.exports.memory.buffer);
    const got = buf.subarray(Number(offset), Number(offset) + Number(len)).toString("hex");
    process.exit(got === hex ? 0 : 1);
  }
  console.error(`unknown mode: ${mode}`);
  process.exit(2);
} catch (e) {
  console.error(String(e));
  process.exit(2);
}
