#![mote { name := "factorial" }]

open IO {println}

// The countdown descends by I64 arithmetic, which no structural measure can
// state, so the loop is #[partial] rather than a written measure.
#[partial]
def factorial (n : I64) : I64 :=
    if n == 0
    then 1
    else n * factorial (n - 1)

def main (args : List String) : IO Unit :=
    println <| ToString.to_string (factorial 5)
