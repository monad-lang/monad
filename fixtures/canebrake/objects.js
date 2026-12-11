// Objects: literal construction, property access, mutation, deletion, and the
// prototype chain.
//
// Phase 3 represents an object as ordinary property lists, so nothing here exercises
// element kinds or hidden classes -- but the SHAPE of every answer is already fixed by
// the spec, which is what this pins.

var o = { a: 1, b: 2 };
console.log(o.a);
console.log(o.b);
console.log(o.c);

// A missing property is undefined, and `typeof` says so without throwing.
console.log(typeof o.nope);

// Assignment creates or overwrites, and both are visible through the same handle.
o.c = 3;
console.log(o.c);
o.a = 10;
console.log(o.a);

// Two names for one object, which is what makes assignment observable at a distance.
var alias = o;
alias.b = 20;
console.log(o.b);

// `delete` removes an own property; the answer is a boolean.
console.log(delete o.c);
console.log(delete o.never);
console.log(typeof o.c);

// Computed keys go through ToString, so `[1]` and `["1"]` are one slot.
var computed = {};
computed[1] = "one";
console.log(computed["1"]);
console.log(computed[1]);

// The `in` operator and `hasOwnProperty` agree on an own property. A property that is
// absent from the whole chain is the case a wrong prototype walk reports as present, so
// both are asked about a name that nothing defines.
console.log("a" in o);
console.log("a" in {});
console.log(o.hasOwnProperty("a"));
console.log(o.hasOwnProperty("zzz"));

// `hasOwnProperty` and `toString` are themselves INHERITED from Object.prototype, which
// is the one chain every object has: reaching them at all is the walk working.
console.log(typeof o.hasOwnProperty);
console.log(typeof o.toString);
console.log(typeof [].push);

// Stringification of a plain object, and its `typeof`.
console.log(String({}));
console.log(typeof {});
console.log(typeof []);

// Nesting, and a method call on a nested object.
var nested = { inner: { value: 7 } };
console.log(nested.inner.value);

// An object built from computed property names in a literal.
var key = "dyn";
var lit = { [key]: 42 };
console.log(lit.dyn);

// `null` and `undefined` are not objects for `typeof`, even though `typeof null` is
// "object" -- the famous wart, which a feature test reads.
console.log(typeof null);
console.log(typeof undefined);
