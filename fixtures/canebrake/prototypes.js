// Prototypes: the methods every value inherits, and `instanceof`.
//
// Phase 3 builds one realm with Object/Array/Function/String/Number/Error prototypes.
// The point of these cases is that a method reached through the chain is the SAME
// function on every receiver, and that a prototype method on a primitive works -- which
// is the box-then-look-up step an engine can forget.

console.log(typeof ({}).toString);
console.log(typeof ({}).valueOf);
console.log(typeof ({}).hasOwnProperty);

// The array surface.
var a = [1, 2, 3];
console.log(a.length);
console.log(a.join("-"));
console.log(a.join());
console.log(a.indexOf(2));
console.log(a.indexOf(99));
console.log(a.toString());
a.push(4);
console.log(a.length);
console.log(a.join(","));
console.log(a.pop());
console.log(a.length);
console.log(a.join(","));

// An empty array joins to the empty string, and its toString is the same.
console.log([].join("-"));
console.log("[" + [].toString() + "]");
console.log([1, [2, 3]].join(";"));
console.log([null, undefined, 1].join(","));

// The string surface, through the prototype, on a PRIMITIVE receiver.
console.log("abc".charAt(1));
console.log("abc".length);
console.log("abc".toUpperCase());
console.log("ABC".toLowerCase());
console.log("abcabc".indexOf("bc"));

// The number surface.
console.log((255).toString(16));
console.log((1.005).toFixed(2));
console.log((2.5).toFixed(0));

// `Math`, reached as one object with function members.
console.log(Math.floor(1.9));
console.log(Math.ceil(1.1));
console.log(Math.round(2.5));
console.log(Math.abs(-3));
console.log(Math.max(1, 5, 3));
console.log(Math.min(1, 5, 3));
console.log(Math.pow(2, 10));
console.log(Math.sqrt(16));
console.log(Math.trunc(-1.7));

// `instanceof` walks the prototype chain. These are the two the realm can answer today.
console.log([] instanceof Array);
console.log({} instanceof Object);

// Every function inherits from Function.prototype, so a method call on one works.
// `toString` is installed; `call`/`apply`/`bind` are NOT, and a fixture must not pretend
// they are -- that is Phase 5's builtin surface. Asking for `typeof f.call` here would
// pin `undefined` as if it were correct, so the fixture asserts only what is implemented.
function f() {}
console.log(typeof f.toString);
console.log(typeof f.name);
console.log(typeof f.length);
