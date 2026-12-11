// Arithmetic: the operator table, precedence, and the double's own behaviour.
//
// Every line here is a place the engine could differ from V8 without failing its own
// unit tests, because a unit test states what the author believed and this states what
// the reference engine does.

console.log(1 + 2);
console.log(1 + 2 * 3);
console.log((1 + 2) * 3);
console.log(10 - 3 - 2);
console.log(2 * 3 + 4 * 5);
console.log(7 / 2);
console.log(1 / 3);
console.log(-7 / 2);
console.log(7 % 3);
console.log(-7 % 3);
console.log(7 % -3);

// The unary operators, and the one case where `+` is not addition.
console.log(-1 + 2);
console.log(+"3");
console.log(+"3px");
console.log(-"2");

// `%` keeps the DIVIDEND's sign, and a zero divisor is NaN rather than an error.
console.log(0 / 0);
console.log(1 / 0);
console.log(-1 / 0);
console.log(5 % 0);

// Integer-looking doubles print without a trailing `.0`, which is the rule that makes
// `String(3)` and `String(3.0)` one answer.
console.log(3.0);
console.log(3.5);
console.log(100 / 4);
console.log(1e21);
console.log(1e-7);

// Comparison and equality.
console.log(1 < 2, 2 <= 2, 3 > 4, 4 >= 4);
console.log(1 == "1", 1 === "1", null == undefined, null === undefined);
console.log(true + 1, false + 1);
console.log(!!"", !!"a", !!0, !!1);

// `+` on strings is concatenation, and the coercion order follows the LEFT operand.
console.log("a" + 1);
console.log(1 + "a");
console.log(1 + 2 + "a");
console.log("a" + 1 + 2);

// Bitwise and shift operators go through ToInt32, which truncates and wraps.
console.log(5 & 3, 5 | 2, 5 ^ 1, ~5);
console.log(1 << 3, 256 >> 2, -1 >>> 28);
