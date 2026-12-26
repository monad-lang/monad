/// The `/try` page's example programs, in one place so the UI
/// (`motes/try_ui/src/app.mo`) and the engine's end-to-end tests
/// (`motes/try_engine/src/tests/pipeline_tests.mo`) cannot drift: the tests
/// evaluate every source below through the real pipeline on every sweep.
///
/// Each source is a complete module for the scratchpad contract: a zero-arg,
/// pure `main`, no `std`/`lib::` imports, no floats, and small enough for the
/// engine's 2,000,000-step / depth-200 budget. `use init::…` is allowed.
///
/// Sources are RAW strings (`r#"…"#`): what you see is what the page runs,
/// so an example is edited in place, with no `\n` escaping to decode.
pub struct TryExample {
    name : String,
    source : String
}

def example (name : String) (source : String) : TryExample :=
    { name := name, source := source }

pub def try_examples : List TryExample := [
    example "Hello" r#"def main : String :=
    "Hello, " ++ "Monad!"
"#,
    example "Arithmetic" r#"def main : I64 := 6 * 7 + 8 / 2
"#,
    example "Lists" r#"def twice (x : I64) : I64 := x * 2

def main : List I64 :=
    List.map twice [1, 2, 3, 4]
"#,
    example "Option" r#"def describe (o : Option I64) : String :=
    match o {
        some x => "got " ++ I64.to_string x,
        none => "nothing",
    }

def main : String := describe (Option.some 42)
"#,
    example "Types" r#"type Shape {
    circle (r : I64),
    square (s : I64),
}

def area (s : Shape) : I64 :=
    match s {
        circle r => 3 * r * r,
        square x => x * x,
    }

def main : I64 := area (Shape.circle 2)
"#,
    example "Pipes" r#"def double (x : I64) : I64 := x * 2

def inc (x : I64) : I64 := x + 1

def main : I64 := 5 |> double |> inc
"#,
    example "Records" r#"struct Point {
    x : I64,
    y : I64,
}

def bump (p : Point) : Point := { p with x := p.x + 1 }

def main : I64 :=
    let p : Point := { x := 1, y := 2 } in
    let q : Point := bump p in
    q.x
"#,
    example "Folds" r#"use init::foldable {Foldable}

def main : I64 :=
    Foldable.foldl (fn (acc : I64) => fn (x : I64) => acc + x) 0 [1, 2, 3, 4]
"#,
    example "Recursion" r#"#[partial]
def fact (n : I64) : I64 :=
    if n == 0
    then 1
    else n * fact (n - 1)

def main : I64 := fact 6
"#,
    example "Strings" r#"def main : String :=
    String.to_lowercase ("MONAD " ++ I64.to_string 42)
"#,
    example "Classes" r#"class Twice A {
    def twice (a : A) : A
}

instance Twice I64 {
    def twice (a : I64) : I64 := a * 2
}

def main : I64 := Twice.twice 21
"#,
    // Dependent types. Verified through the engine before landing: a match
    // must still write one arm per constructor TAG -- the interpreter
    // indexes its case table by tag, so `vhead`'s single cons arm (accepted
    // by the checker, since `nil` cannot have type `Vec (Nat.succ n) A`)
    // traps with `ce_case_index_out_of_bounds` here.
    example "Vec" r#"// `Vec n A` carries its length in the TYPE: `vmap` keeps the
// index, so mapping can never change a vector's length.
def vmap {n : Nat} {A : Type} {B : Type} (f : A -> B) (v : Vec n A) : Vec n B :=
    match v {
        Vec.nil => Vec.nil,
        Vec.cons h t => Vec.cons (f h) (vmap f t),
    }

def vsum {n : Nat} (v : Vec n I64) : I64 :=
    match v {
        Vec.nil => 0,
        Vec.cons h t => h + vsum t,
    }

def main : I64 :=
    let v : Vec 2 I64 := Vec.cons 7 (Vec.cons 8 Vec.nil) in
    vsum (vmap (fn (x : I64) => x * 10) v)
"#,
    example "Vec append" r#"// `vappend`'s result type ADDS the lengths: `Vec (Nat.add m n) A`.
// Each match arm checks because `Nat.add` reduces on the index chain.
def vappend {m : Nat} {n : Nat} {A : Type} (v : Vec m A) (w : Vec n A) : Vec (Nat.add m n) A :=
    match v {
        Vec.nil => w,
        Vec.cons h t => Vec.cons h (vappend t w),
    }

def vlength {n : Nat} {A : Type} (v : Vec n A) : I64 :=
    match v {
        Vec.nil => 0,
        Vec.cons _ t => 1 + vlength t,
    }

def main : I64 :=
    let a : Vec 1 I64 := Vec.cons 1 Vec.nil in
    let b : Vec 2 I64 := Vec.cons 2 (Vec.cons 3 Vec.nil) in
    vlength (vappend a b)
"#,
    example "Sigma" r#"// A dependent pair whose second component is a PROOF (a Prop): a
// Nat paired with a proof that it is greater than 2. `Lt a b` is the
// prelude's proposition `a < b`, proved by constructor chains:
// `Lt.lt_zero b` proves `0 < succ b`, and `Lt.lt_succ a b p` lifts
// `a < b` to `succ a < succ b`. No chain proves `Lt 2 2`, so the
// first slot could not hold `2`.
def twoLtThree : Lt 2 3 :=
    Lt.lt_succ 1 2 (Lt.lt_succ 0 1 (Lt.lt_zero 0))

def main : I64 :=
    let p : Sigma Nat (fn (n : Nat) => Lt 2 n) := Sigma.dpair 3 twoLtThree in
    Nat.to_i64 (Sigma.fst p)
"#
]
