/// Runtime tests for `std/src/rc.mo`'s `Rc`.
///
/// The point of reference counting is the count's ARITHMETIC and the drop's
/// ONCE-ONLY guarantee, so these pin both: `Rc.dup` bumps, `Rc.release`
/// decrements, and the caller's `drop` closure runs exactly once -- when the
/// count reaches zero, not when any particular handle goes.
///
/// Every `Rc` operation consumes the handle and returns what survives
/// (there is no `Copy (Rc A)`), so `Rc.dup` hands back BOTH handles and each
/// step below is threaded on.
use std::ref {Ref}
use lib::rc {Rc}

/// A `Ref I64` counts how many times a drop closure actually ran, which is
/// the only observable the once-only guarantee has.
def drop_counter (n : Ref I64) : I64 -> IO Unit :=
    fn (_v : I64) => do {
        let _ <- Ref.add_i64 n 1i64;
        IO.pure Unit.unit
    }

/// Start a handle whose drop bumps `hits`, then take a second one.
def rc_new_and_dup (hits : Ref I64) : IO (Pair (Rc I64) (Rc I64)) := do {
    let r <- Rc.new 7i64 (drop_counter hits);
    Rc.dup r
}

#[test]
def test_rc_new_starts_at_one : IO Bool := do {
    let hits <- Ref.new 0i64;
    let r <- Rc.new 42i64 (drop_counter hits);
    let p <- Rc.count r;
    match p {
        Pair.pair n r1 => do {
            let q <- Rc.get r1;
            match q {
                Pair.pair v r2 => do {
                    Rc.release r2;
                    let ran <- Ref.get hits;
                    return (I64.beq n 1i64 && I64.beq v 42i64 && I64.beq ran 1i64)
                },
            }
        },
    }
}

#[test]
def test_rc_dup_bumps_the_count : IO Bool := do {
    let hits <- Ref.new 0i64;
    let p <- rc_new_and_dup hits;
    match p {
        Pair.pair a b => do {
            // Read the count BEFORE releasing: two handles are live here.
            let q <- Rc.count b;
            match q {
                Pair.pair n b1 => do {
                    Rc.release a;
                    Rc.release b1;
                    let ran <- Ref.get hits;
                    return (I64.beq n 2i64 && I64.beq ran 1i64)
                },
            }
        },
    }
}

/// The drop runs at ZERO: releasing the first of two leaves nothing freed,
/// and the last one frees exactly once.
#[test]
def test_rc_drop_runs_exactly_once_at_zero : IO Bool := do {
    let hits <- Ref.new 0i64;
    let p <- rc_new_and_dup hits;
    match p {
        Pair.pair a b => do {
            Rc.release a;
            let early <- Ref.get hits;
            Rc.release b;
            let late <- Ref.get hits;
            return (I64.beq early 0i64 && I64.beq late 1i64)
        },
    }
}

/// Both handles see the SAME payload, which is what makes it shared rather
/// than a copy.
#[test]
def test_rc_handles_share_the_payload : IO Bool := do {
    let hits <- Ref.new 0i64;
    let p <- rc_new_and_dup hits;
    match p {
        Pair.pair a b => do {
            let b1 <- Rc.set b 99i64;
            let q <- Rc.get a;
            match q {
                Pair.pair seen a1 => do {
                    Rc.release a1;
                    Rc.release b1;
                    let ran <- Ref.get hits;
                    return (I64.beq seen 99i64 && I64.beq ran 1i64)
                },
            }
        },
    }
}
