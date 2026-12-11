#!/usr/bin/env node
// The differential oracle: run a JavaScript fixture and report, as JSON, exactly what
// `canebrake run fixture.js` must agree with.
//
// usage: node run.mjs <fixture.js>
//
// Emits one JSON object on stdout:
//
//   { "stdout": "<bytes>", "exit": <code>, "node": "v24.20.0" }
//
// `exit` is 0 for a program that ran to completion and 1 for one that threw. That is
// Node's OWN convention for an uncaught exception (it prints the stack to stderr and
// exits 1), so it is the number to compare against rather than a number this file
// invents. Canebrake's exit codes are finer -- 5 for a throw, 3 for a parse error, 7
// for a deferred construct -- so `scripts/canebrake-diff.sh` maps canebrake's code onto
// this yes/no BEFORE comparing, and compares the two STREAMS separately: a diagnosis is
// not program output, and both engines keep them apart.
//
// Why JSON rather than a pipe of raw bytes: a fixture's stdout may be empty, may end
// without a newline, or may contain one, and a shell harness that tried to strip
// separators would corrupt exactly the cases worth testing.
import { spawnSync } from "node:child_process";
import fs from "node:fs";

const fixture = process.argv[2];
if (!fixture) {
  console.error("usage: run.mjs <fixture.js>");
  process.exit(2);
}

let source;
try {
  source = fs.readFileSync(fixture, "utf8");
} catch (e) {
  console.error(String(e));
  process.exit(2);
}

// `node -e` rather than `node <file>`: running the file directly would let a fixture
// read its own name from `process.argv`, which Canebrake does not expose yet, so the
// two engines would be running subtly different programs. The absolute fixture path is
// handed over as an argument instead.
const result = spawnSync(process.execPath, ["-e", source, fixture], {
  encoding: "utf8",
  timeout: 30_000,
});

if (result.error) {
  console.error(String(result.error));
  process.exit(2);
}
if (result.signal) {
  console.error(`fixture killed by signal ${result.signal}`);
  process.exit(2);
}

process.stdout.write(
  JSON.stringify({
    stdout: result.stdout ?? "",
    exit: result.status ?? 1,
    node: process.version,
  }),
);
