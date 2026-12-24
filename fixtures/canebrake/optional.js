// Optional chaining.
//
// Every case here is checked against Node byte for byte by scripts/canebrake-diff.sh.
// The comment on each case names the wrong answer a plausible bug produces.

// ─── member ───

// A nullish receiver answers undefined instead of throwing.
var a = null;
console.log(a?.b);

// A non-nullish receiver reads normally.
var o = { b: 1 };
console.log(o?.b);

// The control: the same read WITHOUT ?. still throws, which is what makes
// the line above mean something. (Printed via try/catch so the fixture runs on.)
try { console.log(a.b); } catch (e) { console.log("threw"); }

// ─── propagation ───

// The short-circuit propagates outward through the rest of the SAME chain:
// a bug that only short-circuits the immediate node throws here.
console.log(a?.b.c);
console.log(a?.b.c.d);

// A call in the chain never happens either.
console.log(a?.b());

// ─── calls ───

// The call's own ?. short-circuits on a nullish callee or method.
var f = null;
console.log(f?.());
var m = { m: null };
console.log(m.m?.());

// The contrast: o?.m() with a non-nullish o reads the member and then calls
// undefined, which THROWS -- the ?. is on the member, not the call.
var p = {};
try { console.log(p?.m()); } catch (e) { console.log("threw"); }
console.log(p?.m?.());

// ─── evaluation is skipped ───

// A short-circuited chain evaluates neither the key nor the arguments.
var n = 0;
function g() { n = n + 1; return 1; }
var q = null;
console.log(q?.[g()]);
console.log(n);
console.log(q?.b(g()));
console.log(n);

// ─── parentheses end the chain ───

// (a?.b)() evaluates the group and then calls undefined: TypeError.
try { console.log((a?.b)()); } catch (e) { console.log("threw"); }

// ─── delete ───

// delete through a short-circuited chain answers true.
console.log(delete a?.b);
