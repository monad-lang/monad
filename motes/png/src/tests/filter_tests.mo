// The reverse filters, against hand-computed rows. Each case is small enough
// that the arithmetic is written out in the doc comment, so a wrong predictor
// fails the one test that names it.
use zlib {buf_to_list, list_to_buf}
use lib::filter {paeth, unfilter_all}

#[terminating]
def bytes_eq (a : List U8) (b : List U8) : Bool :=
    match a {
        List.empty => match b {
            List.empty => true,
            List.cons _ _ => false,
        },
        List.cons x xs => match b {
            List.empty => false,
            List.cons y ys => U8.beq x y && bytes_eq xs ys,
        },
    }

/// Unfilter `xs` and answer the whole buffer (filter bytes included).
def run (xs : List U8) (height : I64) (row_bytes : I64) (bpp : I64)
    : IO (Result String (List U8)) := do {
    let shared : Shared (List U8) := Shared.of xs;
    let b <- list_to_buf (Shared.get shared);
    let r <- unfilter_all b height row_bytes bpp;
    match r {
        Result.err e => IO.pure (Result.err e),
        Result.ok _ => do {
            let ys <- buf_to_list b;
            IO.pure (Result.ok ys)
        },
    }
}

def ok_bytes (r : Result String (List U8)) (want : List U8) : Bool :=
    match r {
        Result.err _ => false,
        Result.ok xs => bytes_eq xs want,
    }

/// Filter 0 leaves the payload untouched.
#[test]
def test_none : IO Bool := do {
    let r <- run [0u8, 1u8, 2u8, 3u8] 1i64 3i64 1i64;
    return (ok_bytes r [0u8, 1u8, 2u8, 3u8])
}

/// Sub (bpp=1): 10 + 0 = 10, 20 + 10 = 30, 30 + 30 = 60.
#[test]
def test_sub : IO Bool := do {
    let r <- run [1u8, 10u8, 20u8, 30u8] 1i64 3i64 1i64;
    return (ok_bytes r [1u8, 10u8, 30u8, 60u8])
}

/// Up (row 1): 5 + 10 = 15, 5 + 20 = 25.
#[test]
def test_up : IO Bool := do {
    let r <- run [0u8, 10u8, 20u8, 2u8, 5u8, 5u8] 2i64 2i64 1i64;
    return (ok_bytes r [0u8, 10u8, 20u8, 2u8, 15u8, 25u8])
}

/// Average (row 1): x0 10 + floor((0+10)/2)=15; x1 20 + floor((15+20)/2)=37.
#[test]
def test_average : IO Bool := do {
    let r <- run [0u8, 10u8, 20u8, 3u8, 10u8, 20u8] 2i64 2i64 1i64;
    return (ok_bytes r [0u8, 10u8, 20u8, 3u8, 15u8, 37u8])
}

/// Paeth (row 1): x0 left=0,up=10,upleft=0 -> p=10, pa=10,pb=0,pc=10 -> up=10,
/// so 7+10=17. x1 left=17,up=20,upleft=10 -> p=27, pa=10,pb=7,pc=17 -> pb<=pc,
/// so up=20, 7+20=27.
#[test]
def test_paeth : IO Bool := do {
    let r <- run [0u8, 10u8, 20u8, 4u8, 7u8, 7u8] 2i64 2i64 1i64;
    return (ok_bytes r [0u8, 10u8, 20u8, 4u8, 17u8, 27u8])
}

/// bpp=3 (RGB): the first triple is unchanged; later bytes add the byte three
/// positions back: 4+1=5, 5+2=7, 6+3=9.
#[test]
def test_sub_bpp3 : IO Bool := do {
    let r <- run [1u8, 1u8, 2u8, 3u8, 4u8, 5u8, 6u8] 1i64 6i64 3i64;
    return (ok_bytes r [1u8, 1u8, 2u8, 3u8, 5u8, 7u8, 9u8])
}

#[test]
def test_invalid_filter_rejected : IO Bool := do {
    let r <- run [5u8, 1u8, 2u8, 3u8] 1i64 3i64 1i64;
    match r {
        Result.err _ => return true,
        Result.ok _ => return false,
    }
}

/// The Paeth tie-break cases from the test comments above.
#[test]
def test_paeth_predictor : Bool :=
    I64.beq (paeth 0i64 10i64 0i64) 10i64
        && I64.beq (paeth 17i64 20i64 10i64) 20i64
        && I64.beq (paeth 10i64 10i64 0i64) 10i64
