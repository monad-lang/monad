// Phase 4 increment 2: do-while, break, continue on the bytecode VM.
//
// Every case here uses ONLY constructs the compiler covers (while, do, if,
// blocks, unlabeled break/continue), so the whole script compiles and runs
// on the VM -- the differential is then VM-vs-node, not interpreter-vs-node.
// A case mixing in `for` or a label would fall back to the interpreter
// under the all-or-nothing rule and prove nothing about the VM.
//
// `typeof` of a block's `let` after a break is absent on purpose: the
// INTERPRETER already diverges from node there (it throws where node prints
// "undefined") -- a pre-existing divergence this increment does not own.

// ─── do-while ───

var a = 0;
do { a = a + 1; } while (a < 3);
console.log(a);

var b = 0;
do { b = b + 1; } while (false);
console.log(b);

var c = 0;
do c = c + 1; while (c < 2);
console.log(c);


// ─── break ───
var d = 0;
while (true) { d = d + 1; if (d === 3) break; }
console.log(d);

var e = 0;
while (e < 10) { e = e + 1; break; }
console.log(e);

var f = 0;
while (true) { f = f + 1; if (f === 2) break; }
console.log(f);


// ─── continue ───
var g = 0; var h = 0;
while (g < 5) { g = g + 1; if (g === 3) continue; h = h + g; }
console.log(h);

var k = 0;
do { k = k + 1; if (k === 2) continue; } while (k < 3);
console.log(k);


// ─── nested loops: break leaves only the inner ───
var n = 0; var i = 0;
while (i < 3) {
  var j = 0;
  while (j < 3) { j = j + 1; if (j === 2) break; n = n + 1; }
  i = i + 1;
}
console.log(n);


// ─── break out of a nested block ───
var p = 0;
while (true) { { let q = 7; p = p + 1; break; } }
console.log(p);


// ─── a callee returning from inside its loop, then the caller breaks ───
function r() { var m = 0; while (true) { m = m + 1; return m; } }
var s = 0;
while (true) { r(); s = s + 1; if (s === 2) break; }
console.log(s);


// ─── the loop completion value is undefined ───
function t() { var u = 0; while (u < 2) { u = u + 1; } }
console.log(t());
