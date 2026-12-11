// Closures: lexical scope, captured variables, recursion, and the `this` an arrow keeps.
//
// The cases that catch a wrong environment model are the counter (a closure mutating a
// binding it does not own) and the loop-free "two closures over one binding", because
// an engine that captured a COPY answers the same for both and the spec says otherwise.

function makeCounter() {
  var n = 0;
  return function () {
    n = n + 1;
    return n;
  };
}
var c = makeCounter();
console.log(c());
console.log(c());
console.log(c());

// Two counters are independent, which a shared environment would break.
var c2 = makeCounter();
console.log(c2());
console.log(c());

// A closure reads a binding that changes after the closure was created.
function readLater() {
  return function () {
    return value;
  };
}
var value = 1;
var reader = readLater();
console.log(reader());
value = 2;
console.log(reader());

// Recursion, including a hoisted call before the declaration.
function fact(n) {
  if (n < 2) return 1;
  return n * fact(n - 1);
}
console.log(fact(5));
console.log(fact(10));

console.log(hoisted());
function hoisted() {
  return "hoisted";
}

// A function's parameters are its own bindings; reassigning one does not leak out.
function shadow(x) {
  x = x + 1;
  return x;
}
var x = 10;
console.log(shadow(x));
console.log(x);

// `arguments` is not implemented yet, so the arity cases use parameters only: a missing
// argument is `undefined`, and an extra one is ignored by a body that does not name it.
function arity(a, b) {
  return typeof b;
}
console.log(arity(1));
console.log(arity(1, 2));
console.log(arity(1, 2, 3));

// A function as a value: assigned, passed, and returned.
var holder = { run: fact };
console.log(holder.run(3));

function apply(f, v) {
  return f(v);
}
console.log(apply(fact, 4));

// Nested closures over two levels, which is where a captured environment that is not
// itself a chain gives the wrong answer.
function outer(a) {
  return function (b) {
    return function (c) {
      return a + b + c;
    };
  };
}
console.log(outer(1)(2)(3));

// An arrow keeps the `this` of its DEFINITION site; a plain function takes the call's.
var obj = {
  tag: "obj",
  arrowTag: function () {
    var f = () => this.tag;
    return f();
  },
};
console.log(obj.arrowTag());
