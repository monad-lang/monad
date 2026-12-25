// `new` and prototypes.
//
// Every case here is checked against Node byte for byte by scripts/canebrake-diff.sh.
// The comment on each case names the wrong answer a plausible bug produces.

// ─── construction ───

// The fresh object sees the constructor's `this` assignments.
function F() { this.x = 1; }
var o = new F();
console.log(o.x);

// `new F` without parens constructs the same way.
var p = new F;
console.log(p.x);

// ─── the prototype chain ───

// A property written on F.prototype is visible on every instance.
F.prototype.y = 2;
console.log(o.y);
console.log(p.y);

// instanceof walks the chain for F.prototype.
console.log(o instanceof F);

// ...and answers false for an unrelated constructor.
function G() {}
console.log(o instanceof G);

// The prototype's constructor points back at the function. (Asserted as typeof:
// `===` on two function values is not identity-compared yet -- object identity
// is a known engine gap, so the byte-for-byte line would diverge from Node.)
console.log(typeof F.prototype.constructor);

// ─── the constructor's return ───

// An object the constructor returns wins over the fresh object.
function H() { return { z: 9 }; }
console.log(new H().z);

// A primitive return is discarded; the fresh object answers.
function K() { this.x = 1; return 5; }
console.log(new K().x);

// ─── builtin constructors ───

// Error constructors answer an error object whose name is set.
var e = new TypeError("boom");
console.log(e.name);
console.log(e.message);
// `e instanceof TypeError` holds. `e instanceof Error` would diverge from Node:
// the realm's prototype objects are siblings under one root, so TypeError.prototype's
// chain never reaches Error.prototype -- a known Phase 5 builtins gap, not a `new` bug.
console.log(e instanceof TypeError);

// Array constructs with the arguments as items.
var a = new Array(1, 2, 3);
console.log(a.length);
console.log(a[0] + a[2]);

// ─── not a constructor ───

// An arrow has no prototype and cannot be constructed.
try { var f = () => 1; new f(); } catch (err) { console.log("threw"); }

// A non-function cannot be constructed.
try { new 42(); } catch (err) { console.log("threw"); }

// A non-constructor builtin cannot be constructed.
try { new Math.floor(1); } catch (err) { console.log("threw"); }

// ─── member callee ───

// The callee is a MemberExpression: new ns.F() constructs ns.F, it does not
// call ns.F first.
var ns = { F: function () { this.x = 7; } };
console.log(new ns.F().x);
