// Phase 5 increment 2 builtins: parseFloat, String.prototype
// charCodeAt/split/substring, Array.prototype concat/lastIndexOf/reverse --
// plus the ToNumber exponent fix (Number("1e") is NaN, not 1).
//
// Arrays are printed through join, never directly (node INSPECTS them).
// `parseFloat("-0")` is absent on purpose: the engine renders -0 as "0"
// where node prints "-0" -- a PRE-EXISTING rendering deviation (the literal
// -0 prints "0" too), recorded in the plan, not specific to parseFloat.
// `split` takes a string separator only (a regex separator waits for the
// regex value surface); `lastIndexOf` ignores `fromIndex`, the same
// recorded deviation `indexOf` carries.

// ─── parseFloat: the longest-valid-prefix grammar ───

console.log(parseFloat("3.14"));
console.log(parseFloat("  42  "));
console.log(parseFloat("42px"));
console.log(parseFloat("abc"));
console.log(parseFloat(""));
console.log(parseFloat("1e"));
console.log(parseFloat("1e+"));
console.log(parseFloat("1e5"));
console.log(parseFloat("1e+5"));
console.log(parseFloat("1e-2"));
console.log(parseFloat("1.5e3x"));
console.log(parseFloat(".5"));
console.log(parseFloat("5."));
console.log(parseFloat("."));
console.log(parseFloat("-.5e2"));
console.log(parseFloat("0x10"));
console.log(parseFloat("Infinity"));
console.log(parseFloat("-Infinity"));
console.log(parseFloat("Infinityx"));
console.log(parseFloat("Infinity0"));
console.log(parseFloat("inf"));
console.log(parseFloat("1.2.3"));
console.log(parseFloat("007"));
console.log(parseFloat("1e999"));
console.log(parseFloat("1e-999"));
console.log(parseFloat(123));
console.log(parseFloat(null));
console.log(parseFloat("  -12.5e-1xyz"));

// ─── the ToNumber exponent fix ───
console.log(Number("1e"));
console.log(Number("1e5x"));
console.log(Number("1e+"));
console.log(Number("1e5"));

// ─── charCodeAt ───
console.log("abc".charCodeAt(0));
console.log("abc".charCodeAt(2));
console.log("abc".charCodeAt(9));
console.log("abc".charCodeAt(-1));
console.log("abc".charCodeAt());
console.log("abc".charCodeAt(1.9));

// ─── split ───
console.log("a,b,c".split(",").join("-"));
console.log("abc".split("").join("-"));
console.log("".split("").length);
console.log("".split(",").join("-"));
console.log("a,b,".split(",").join("-"));
console.log("a,b,c".split(",", 2).join("-"));
console.log("a,b,c".split(",", 0).length);
console.log("abc".split().join("-"));
console.log("aaa".split("aa").join("-"));

// ─── substring ───
console.log("abcdef".substring(1, 3));
console.log("abcdef".substring(3, 1));
console.log("abcdef".substring(-2));
console.log("abcdef".substring(2));
console.log("abcdef".substring(0, 99));
console.log("abcdef".substring(NaN, 2));

// ─── concat ───
console.log([1, 2].concat([3], 4).join("-"));
console.log([1].concat().join("-"));
console.log([1, 2].concat([]).join("-"));
console.log([[1], [2]].concat([[3]]).length);

// ─── lastIndexOf ───
console.log([1, 2, 1].lastIndexOf(1));
console.log([1, 2, 3].lastIndexOf(9));
console.log([NaN].lastIndexOf(NaN));
console.log([].lastIndexOf(1));

// ─── reverse ───
var ra = [1, 2, 3];
console.log(ra.reverse().join("-"));
console.log(ra.join("-"));
console.log([1, 2].reverse().join("-"));
