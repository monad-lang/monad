// `for` in all three forms, and labelled statements.
//
// Every case here is checked against Node byte for byte by scripts/canebrake-diff.sh,
// so this file is what decides the semantics of the constructs -- not our reading of
// the spec. The comment on each case names the wrong answer a plausible bug produces,
// because a fixture that only shows the happy path cannot tell the two engines apart.

// ─── for (init; test; update) ───

var n = 0;
for (var i = 0; i < 3; i = i + 1) {
  n = n + 1;
}
console.log(n);

// An empty head with a break: exercises the optional test and update at once.
var m = 0;
for (;;) {
  m = m + 1;
  if (m === 3) break;
}
console.log(m);

// The initialiser and update are independently optional.
var p = 0;
var k = 0;
for (; k < 2; ) {
  p = p + 1;
  k = k + 1;
}
console.log(p);

// `continue` runs the UPDATE, which is what separates a `for` from a `while`.
// An engine that restarted the test without the update loops forever; one that
// skipped the update but kept the counter here would print 5.
var s = 0;
for (var q = 0; q < 5; q = q + 1) {
  if (q === 3) continue;
  s = s + 1;
}
console.log(s);

// Two declarators in one head.
var t = 0;
for (var a = 0, b = 3; a < b; a = a + 1) {
  t = t + 1;
}
console.log(t);

// `var` in a head is function-scoped, so it survives the loop. An engine that
// scoped it to the loop prints `undefined`.
for (var v = 0; v < 4; v = v + 1) {}
console.log(v);

// The expression form of the initialiser, with a variable declared outside.
var w = 0;
var e = 0;
for (e = 0; e < 3; e = e + 1) {
  w = w + 1;
}
console.log(w, e);

// `in` is the OPERATOR in a test position: only the initialiser of a classic head is
// `[~In]`. A parser that refuses it here reports a legal program as a syntax error.
var hasx = { x: 1 };
var testn = 0;
for (var ti = 0; "x" in hasx; ti = ti + 1) {
  testn = testn + 1;
  if (testn > 2) break;
}
console.log(testn);

// ─── for..in ───

// OWN keys, in insertion order. A stub returning no keys runs the body zero times
// and prints an empty line; sorting would print `ab` for this object but `xy` for
// the next one, so both are here.
var o = {};
o.a = 1;
o.b = 2;
var keys = "";
for (var key in o) {
  keys = keys + key;
}
console.log(keys);

var o2 = {};
o2.z = 1;
o2.y = 2;
var keys2 = "";
for (var key2 in o2) {
  keys2 = keys2 + key2;
}
console.log(keys2);

// A non-object has no keys: no throw, no iterations.
var none = 0;
for (var nk in 1) {
  none = none + 1;
}
console.log(none);

// The undeclared target form assigns to an existing binding.
var o3 = {};
o3.k = 7;
var found = "";
for (found in o3) {}
console.log(found);

// The value is the KEY, as a string.
var o4 = { x: 10 };
for (var kk in o4) {
  console.log(typeof kk, kk, o4[kk]);
}

// ─── for..of ───

var nums = "";
for (var num of [1, 2, 3]) {
  nums = nums + num;
}
console.log(nums);

// A string iterates by code unit.
var chars = "";
for (var ch of "abc") {
  chars = chars + ch;
}
console.log(chars);

var stopped = "";
for (var sv of [1, 2, 3]) {
  if (sv === 2) break;
  stopped = stopped + sv;
}
console.log(stopped);

var skipped = "";
for (var cv of "abc") {
  if (cv === "b") continue;
  skipped = skipped + cv;
}
console.log(skipped);

// `of` is contextual: a variable may be named `of`, and `for (of of of)` binds the
// variable over the array of the same name. Treating `of` as a keyword breaks this.
var of = [7, 8];
var got = "";
for (of of of) {
  got = got + of;
}
console.log(got);

// The declared form and the assignment form differ: `var` binds a fresh loop
// variable, the bare name writes the outer one.
var outerv = "";
for (var dv of ["p", "q"]) {
  outerv = outerv + dv;
}
console.log(outerv, dv);

// ─── labelled statements ───

// `break outer` leaves BOTH loops. An engine that treated the label as a no-op
// prints 3; one that scoped the label to the inner loop prints 1 here too, so the
// counter alone cannot distinguish them -- the nested output below can.
var lb = 0;
outer: for (var li = 0; li < 3; li = li + 1) {
  for (var lj = 0; lj < 3; lj = lj + 1) {
    if (lj === 1) break outer;
    lb = lb + 1;
  }
}
console.log(lb);

// `continue outer` restarts the OUTER loop, so each pass of the outer body
// contributes once and the total is the outer count.
var lc = 0;
outer2: for (var ci = 0; ci < 3; ci = ci + 1) {
  for (var cj = 0; cj < 3; cj = cj + 1) {
    if (cj === 1) continue outer2;
    lc = lc + 1;
  }
}
console.log(lc);

// A label may prefix a block, and `break` leaves it.
var blk = 0;
outerblk: {
  blk = blk + 1;
  break outerblk;
  blk = blk + 100;
}
console.log(blk);

// A label on a `while`, and on a `do`.
var lw = 0;
outerw: while (1) {
  lw = lw + 1;
  break outerw;
}
console.log(lw);

// A FALSE test with a label. An engine that runs a labelled body before its first test
// prints 1 here; node prints 0. The `while (1)` case above cannot tell the orders apart,
// which is exactly why this line exists.
var lw0 = 0;
outerw0: while (false) {
  lw0 = lw0 + 1;
}
console.log(lw0);

var ld = 0;
outerd: do {
  ld = ld + 1;
  innerd: while (1) {
    continue outerd;
  }
} while (ld < 3);
console.log(ld);

// `continue outer` from inside a `for..of`, and a `break outer` from a `for..in`:
// the iterator heads have to honour labels too.
var ofn = 0;
outerof: for (var ov of [1, 2, 3]) {
  innerof: for (var oi = 0; oi < 2; oi = oi + 1) {
    continue outerof;
  }
  ofn = ofn + 1;
}
console.log(ofn);

var ink = "";
outerin: for (var ik in { a: 1, b: 2 }) {
  innerin: for (var ii = 0; ii < 2; ii = ii + 1) {
    if (ii === 0) break outerin;
  }
  ink = ink + ik;
}
console.log(ink);

// ─── `var` scope, which the loops above depend on ───

// A `var` inside a block reaches the function scope. An engine that declared it in
// the block answers `undefined`.
function blockVar() {
  {
    var bv = 1;
  }
  return bv;
}
console.log(blockVar());

// Two calls make two scopes: the second call must not overwrite the first's
// binding. A `var_env` left pointing at the finished callee makes `a` undefined.
function mk() {
  var counter = 0;
  return function () {
    counter = counter + 1;
    return counter;
  };
}
var ca = mk();
var cb = mk();
console.log(ca(), cb(), ca(), cb());

// A `var` after a CALL still lands at the top level.
function touch() {
  var inner = 1;
  return inner;
}
touch();
var afterCall = 5;
console.log(afterCall);
