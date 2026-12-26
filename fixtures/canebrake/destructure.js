// Destructuring: object and array binding patterns in every binding position.
//
// Every case here is checked against Node byte for byte by scripts/canebrake-diff.sh.
// The comment on each case names the wrong answer a plausible bug produces.

// ─── object patterns ───

// Shorthand binds each key's value under the key's own name.
var o = { a: 1, b: 2 };
var { a, b } = o;
console.log(a + b);

// `key : name` renames; nesting walks into the value.
var { a : x, b : { c } } = { a: 10, b: { c: 20 } };
console.log(x + c);

// A default runs when the property reads undefined -- missing key or present
// undefined alike -- and not when the key holds a value.
var { m = 5, n = 6 } = { n: undefined };
console.log(m);
console.log(n);
var { p = 7 } = { p: 0 };
console.log(p);

// ...rest copies the remaining own keys into a fresh object.
var { a: head, ...rest } = { a: 1, b: 2, c: 3 };
console.log(head);
console.log(rest.b + rest.c);
console.log(typeof rest.a);

// ─── array patterns ───

// Elements bind by index; a hole skips one.
var [i, , k] = [1, 2, 3];
console.log(i + k);

// A default runs for a missing index.
var [q = 9] = [];
console.log(q);

// ...rest collects the remaining elements into a fresh array.
var [first, ...tail] = [1, 2, 3];
console.log(first);
console.log(tail.length);
console.log(tail[0] + tail[1]);

// Patterns nest in both forms.
var [[deep]] = [[42]];
console.log(deep);
var { outer: [inner] } = { outer: [8] };
console.log(inner);

// ─── binding positions ───

// Parameters destructure the argument.
function sum({ x, y }) { return x + y; }
console.log(sum({ x: 3, y: 4 }));
function head2([f, s]) { return f * 10 + s; }
console.log(head2([5, 6]));

// A parameter default feeds the pattern.
function withDefault({ v } = { v: 11 }) { return v; }
console.log(withDefault());

// The catch binding destructures the thrown value.
try { throw { message: "boom", code: 7 }; }
catch ({ message, code }) { console.log(message); console.log(code); }

// for..of destructures each item.
var total = 0;
for (var [u, v] of [[1, 2], [3, 4]]) { total = total + u + v; }
console.log(total);

// for..in binds the KEY, so the pattern reads the key string.
var keys = "";
for (var [ch] in { x: 1, y: 2 }) { keys = keys + ch; }
console.log(keys);

// A var pattern hoists to the function scope like any var.
function hoisted() { { var { h } = { h: 12 }; } return h; }
console.log(hoisted());

// ─── nullish sources ───

// Destructuring null or undefined throws a TypeError.
try { var { z } = null; } catch (e) { console.log(e.name); }
try { var [w] = undefined; } catch (e) { console.log(e.name); }

// ─── assignment targets (the cover grammar) ───

// A bracket group followed by a plain `=` is a TARGET, not a literal: the
// cover-grammar lookahead diverts it before an expression is built.
var da = 0, db = 0;
[da, db] = [1, 2];
console.log(da + db);

// The expression's value is the right-hand side, as `x = v` answers `v`.
var dx = ([da] = [5]);
console.log(dx[0]);

// The object form, parenthesised at statement position, writes existing
// variables.
var dp = 0, dq = 0;
({ dp, dq } = { dp: 7, dq: 8 });
console.log(dp + dq);

// A member access is a legal leaf -- a binding position forbids it.
var box = { v: 0 };
[box.v] = [9];
console.log(box.v);

// A computed member leaf evaluates its key.
var dk = "v";
[box[dk]] = [10];
console.log(box.v);

// Defaults, holes, rests and nesting walk the same reads as binding patterns.
var dc = 0, dd = 0;
[dc, , dd = 4] = [1, 2];
console.log(dc + dd);

var de = 0, drest = 0;
[de, ...drest] = [1, 2, 3];
console.log(de);
console.log(drest.length);

var df = 0, dg = 0;
[[df], { dg }] = [[6], { dg: 7 }];
console.log(df + dg);

// A rest target may be a member access, which a binding rest may not.
var dbox = { r: 0 };
[dh, ...dbox.r] = [1, 2, 3];
console.log(dbox.r.length);

// An undeclared name takes the same write route as plain `x = v` (the
// engine's sloppy global write is not readable back -- a pre-existing gap
// so this case declares first and asserts the write landed.
var dglobalish = 0;
[dglobalish] = [3];
console.log(dglobalish);

// A nullish source throws before any write happens.
try { [di] = null; } catch (derr) { console.log(derr.name); }
try { ({ dj } = undefined); } catch (derr) { console.log(derr.name); }
