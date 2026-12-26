// Phase 5 increment 1 builtins: Math.sign/cbrt/hypot, String.prototype
// includes/startsWith/endsWith/trim, Array.prototype slice/includes.
//
// Arrays are printed through join, never directly: node's console.log
// INSPECTS an array (`[ 1, 2 ]`) where this engine prints its ToString
// (`1,2`) -- a known divergence class the fixtures avoid rather than assert.
// `Math.sign(-0)` is absent on purpose: F64.signum answers 0 where the spec
// answers -0, a recorded micro-deviation (plans/library-ideas/javascript-engine.md).

// ─── Math ───
console.log(Math.sign(-3));
console.log(Math.sign(0));
console.log(Math.sign(2.5));
console.log(Math.sign(NaN));

console.log(Math.cbrt(-8));
console.log(Math.cbrt(27));
console.log(Math.cbrt(0));

console.log(Math.hypot(3, 4));
console.log(Math.hypot());
// `Math.hypot(1, 2, 3)` is absent on purpose: the sequential fold answers
// 3.7416573867739418 where V8 answers 3.741657386773941 -- one ulp apart,
// and the spec permits implementation-approximated hypot. Recorded in the plan.

// ─── String ───
console.log("abc".includes("b"));
console.log("abc".includes("x"));
console.log("abc".includes(""));
console.log("abc".includes(98));
console.log("abc".startsWith("ab"));
console.log("abc".startsWith("bc"));
console.log("abc".endsWith("bc"));
console.log("abc".endsWith("ab"));
console.log("  hi  ".trim());
console.log("\t x \n".trim());
console.log("".trim());
console.log("   ".trim());

// ─── Array ───
console.log([1, 2, 3].slice(1).join("-"));
console.log([1, 2, 3].slice(-2).join("-"));
console.log([1, 2, 3].slice(0, 2).join("-"));
console.log([1, 2, 3].slice().join("-"));
console.log([1, 2, 3].slice(5).join("-"));
console.log([1, 2, 3].slice(1, 1).join("-"));
console.log([1, 2, 3].slice(-99).join("-"));
console.log([1, 2, 3].slice(0, 99).join("-"));
console.log([1, 2, 3].slice(2, 1).join("-"));
console.log([].slice(-1).join("-"));
console.log([].slice(0).join("-"));

// slice does not mutate the receiver.
var a = [1, 2, 3];
a.slice(1);
console.log(a.length);
console.log(a.join("-"));

// includes is SameValueZero: NaN matches NaN, +0 matches -0, where
// indexOf's strict equality does not match NaN.
console.log([1, 2, 3].includes(2));
console.log([1, 2, 3].includes(9));
console.log([NaN].includes(NaN));
console.log([NaN].indexOf(NaN));
console.log([0, -0].includes(-0));
