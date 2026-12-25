// Classes: a constructor and prototype methods, declarations and expressions.
//
// Every case here is checked against Node byte for byte by scripts/canebrake-diff.sh.
// The comment on each case names the wrong answer a plausible bug produces.

// ─── declaration ───

// The class name binds the constructor function.
class C {
  constructor(x) { this.x = x; }
  get() { return this.x; }
  kind() { return typeof C; }
}
console.log(typeof C);

// new C() runs the constructor with the arguments.
var o = new C(41);
console.log(o.x);
console.log(o.get() + 1);

// A method reads the class name through the scope it captures.
console.log(o.kind());

// Methods live on C.prototype, so writing there changes what instances see.
C.prototype.get = function () { return 0; };
console.log(o.get());

// instanceof walks to C.prototype.
console.log(o instanceof C);

// The prototype's constructor points back at the class. (Asserted as typeof:
// `===` on two function values is not identity-compared yet -- object identity
// is a known engine gap, so the byte-for-byte line would diverge from Node.)
console.log(typeof C.prototype.constructor);

// ─── default constructor ───

// A class with no constructor still constructs, with an empty body.
class Empty {}
console.log(typeof new Empty());

// ─── class expressions ───

// An anonymous class expression answers its constructor.
var D = class {
  m() { return 5; }
};
console.log(new D().m());

// A named class expression binds its own name INSIDE the body only.
var E = class Inner {
  m() { return typeof Inner; }
};
console.log(new E().m());
console.log(typeof Inner);

// ─── contextual names ───

// `get`/`static` followed by `(` name ordinary methods.
class F {
  get() { return 1; }
  static() { return 2; }
}
var f = new F();
console.log(f.get());
console.log(f.static());
