// Default and rest parameters.
//
// Every case here is checked against Node byte for byte by scripts/canebrake-diff.sh.
// The comment on each case names the wrong answer a plausible bug produces.

// ─── defaults ───

// A missing argument takes the default; so does an explicit undefined.
function d1(a = 1) { return a; }
console.log(d1());
console.log(d1(undefined));

// Any other value -- null included -- does NOT take the default. A bug that
// tests for "no argument" instead of "undefined" prints 1 here.
function d2(a = 1) { return a; }
console.log(d2(null));
console.log(d2(0));

// The initializer sees the EARLIER parameters, which a bug that evaluates
// defaults in the caller's scope gets wrong.
function d3(a, b = a + 1) { return b; }
console.log(d3(1));
console.log(d3(1, 99));

// The initializer is an assignment expression: it stops at the comma.
function d4(a = 1, b = 2) { return a + b; }
console.log(d4());
console.log(d4(10));

// Defaults in arrows, including an arrow inside a default (which needs its own
// parentheses, exactly as in V8).
var d5 = (a = 2) => a;
console.log(d5());
var d6 = (a = (x => x + 1)) => a(1);
console.log(d6());

// ─── rest ───

// Every remaining argument, collected into an array.
function r1(...xs) { return xs.length; }
console.log(r1(1, 2, 3));

// An empty remainder is an EMPTY array, not [undefined]: a bug that binds the
// rest parameter through the ordinary missing-argument path prints 1 here.
function r2(...xs) { return xs.length; }
console.log(r2());

// Leading ordinary parameters are bound first.
function r3(a, ...xs) { return a + xs.length; }
console.log(r3(1, 2, 3));

// The collected values are the arguments themselves, in order.
function r4(...xs) { return xs[0] + xs[1]; }
console.log(r4(3, 4));

// Rest in an arrow.
var r5 = (...xs) => xs.length;
console.log(r5(1, 2));

// ─── length ───

// `length` counts the parameters BEFORE the first default or rest marker.
function L1(a, b = 1, ...c) {}
console.log(L1.length);
function L2(a, b) {}
console.log(L2.length);
function L3(...xs) {}
console.log(L3.length);
