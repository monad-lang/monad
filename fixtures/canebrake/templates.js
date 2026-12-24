// Template literals, tagged and untagged.
//
// Every case here is checked against Node byte for byte by scripts/canebrake-diff.sh.
// The comment on each case names the wrong answer a plausible bug produces.

// ─── untagged ───

// Quasis and values splice in order.
console.log(`a${1}b${2}c`);

// A substitution is any expression, commas included.
console.log(`${1 + 1}`);
var q = "Q";
console.log(`a${q}b`);

// ToString of a number formats the way String(n) does.
console.log(`${1.5}`);

// Templates nest.
console.log(`a${`b${1}c`}d`);

// A substitution-free template is an ordinary string.
console.log(`plain`);

// ─── tagged ───

// The tag receives the cooked-quasis array first, then the values.
function t1(s, v) { return s[0] + v + s[1]; }
console.log(t1`a${1}b`);

// The quasis array is a real array: length and indexing work.
function t2(s) { return s[0] + s.length; }
console.log(t2`a${1}b`);

// A tagged template without substitutions passes one quasi and no values.
function t3(s) { return s[0] + ":" + s.length; }
console.log(t3`abc`);

// A newline before the backtick does NOT break the tagged template; a bug
// that treats it as ASI prints "undefined" or throws here.
var r = t3
`xy`;
console.log(r);

// Postfix suffixes still apply to the whole literal.
console.log(`a${1}`.length);

// Substitution side effects happen left to right, after the tag is evaluated.
var order = "";
function mark(n) { order = order + n; return n; }
function t4(s, a, b) { return order; }
console.log(t4`${mark("x")}${mark("y")}`);
