// Strings: length, indexing, the method surface, and coercion to text.
//
// Length and indexing are UTF-16 CODE UNITS, which is the §4.1 decision: `"💩".length`
// is 2, not 1. Every case below is one an engine can get wrong quietly.

console.log("abc".length);
console.log("".length);

// Index access, and a miss.
console.log("abc"[0]);
console.log("abc"[2]);
console.log("abc"[3]);

// A non-canonical index is NOT an index: `"01"` is an ordinary property name.
console.log("abc"["01"]);

// The methods that exist today.
console.log("abc".charAt(0));
console.log("abc".charAt(9));
console.log("abc".indexOf("b"));
console.log("abcabc".indexOf("ca"));
console.log("abc".indexOf("z"));
console.log("abc".indexOf(""));

console.log("Hello".toUpperCase());
console.log("Hello".toLowerCase());

console.log("abcdef".slice(1));
console.log("abcdef".slice(1, 3));
console.log("abcdef".slice(-2));

// Concatenation, and the coercion the `+` operator does.
console.log("a" + "b");
console.log("n=" + 1);
console.log("t=" + true);
console.log("u=" + undefined);
console.log("nil=" + null);

// `String(v)` is ToString, which is not the same function as `+`.
console.log(String(123));
console.log(String(true));
console.log(String(null));
console.log(String(undefined));

// The empty string is FALSY, and every other string is truthy -- including "0".
console.log(!!"", !!"0", !!"false");

// Comparison is lexicographic by code unit, not by length or by locale.
console.log("a" < "b");
console.log("abc" < "abd");
console.log("B" < "a");
console.log("10" < "9");
