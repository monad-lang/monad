/// Reference counting: a shared payload freed by the drop of its last handle.
///
/// `Ref` (`std/src/ref.mo`) shares a slot that outlives every holder -- there
/// is nothing to free, which is why a `Ref` has no destructor. `Rc` is the
/// other shape: a shared payload with a DEFINED owner, released exactly once,
/// when the last handle drops. It is built from `Ref` alone, so it needs no
/// native.
///
/// ## Why the count is a `Ref I64` and not a `Cell I64`
///
/// `Ref` is the SHARED slot: `Rc.dup` hands out a second handle to the same
/// count, and the bump must be atomic (`Ref.add_i64` is a compare-and-swap).
/// A `Cell I64` is linear -- exactly one owner -- so it could not be bumped
/// from two handles at all.
///
/// ## The destructor is a closure held in a `Ref`
///
/// A payload is released by the caller-supplied `drop`, not by a generated
/// destructor: there is no implicit free for an opaque type (AGENTS.md), and
/// `Rc` cannot synthesize one because it does not know how to release `A`.
/// This is the deliberate shape -- an ordinary consuming operation named at
/// the call site, exactly like `Db.close` or `ByteBuf.free`.
///
/// It is stored in a `Ref` rather than as a bare field because `Rc.dup` must
/// produce two handles sharing ONE destructor, and a value with a bare
/// `A -> IO Unit` field cannot be duplicated: a function type has no `Copy`, so
/// no clone can buy the second owner. `Ref A` is unconditionally `Copy`, so the
/// field lives there and duplicating the handle never touches the closure.
///
/// ## Rules
///
/// - `Rc.get` needs `[Copy A]`: it is `Ref.get`, so it duplicates the payload
///   out of a shared slot.
/// - `Rc.release` is the ONLY consumer of a handle. There is no `Copy
///   (Rc A)` -- a copy would alias the count without bumping it -- so
///   duplication goes through `Rc.dup`, which bumps.
use init::copy {Copy}
use init::io {IO}
use lib::ref {Ref}

/// A reference-counted handle: the shared count, the shared payload, and how
/// to release the payload when the count reaches zero.
///
/// A `type`, not an `#[opaque]` one: an opaque type is native-backed with no
/// fields, and this is pure Monad over `Ref`.
pub type Rc (A : Type) {
    rc (count : Ref I64) (payload : Ref A) (drop : Ref (A -> IO Unit))
}

/// Start the count at one -- the handle being returned.
pub def Rc.new (payload : A) (drop : A -> IO Unit) : IO (Rc A) := do {
    let count <- Ref.new 1i64;
    let cell <- Ref.new payload;
    // The destructor lives in a `Ref` like the payload does: `Rc.dup` must hand
    // out two handles that share ONE destructor, and a bare `A -> IO Unit` field
    // cannot be duplicated (a function type has no `Copy`, and a linear type
    // with such a field cannot be `Copy` either). `Ref A` is unconditionally
    // `Copy`, so holding it there is what makes the handle shareable at all.
    let d <- Ref.new drop;
    IO.pure (rc_build count cell d)
}

/// The constructor applied POSITIONALLY: a bare struct literal in return
/// position is a known checker gap (AGENTS.md's gotchas), and the applied form
/// carries the type parameter the literal loses.
def rc_build {A : Type} (count : Ref I64) (payload : Ref A) (drop : Ref (A -> IO Unit)) : Rc A :=
    Rc.rc count payload drop

/// A second handle to the same payload, with the count bumped.
///
/// Returns BOTH handles: the input is consumed (no `Copy (Rc A)`), so handing
/// back only the new one would drop the caller's -- the same reason
/// `Cell.swap` returns both. This is the sanctioned way to get two owners.
pub def Rc.dup (r : Rc A) : IO (Pair (Rc A) (Rc A)) :=
    match r {
        Rc.rc count payload drop => rc_dup_bump count payload drop,
    }

def rc_dup_bump (count : Ref I64) (payload : Ref A) (drop : Ref (A -> IO Unit))
    : IO (Pair (Rc A) (Rc A)) := do {
    let _n <- Ref.add_i64 count 1i64;
    // `Pair.pair` here would move `drop` twice; the MATCH binds the fields
    // once, so both handles share the one closure -- which is the point: the
    // destructor must be reachable from whichever handle drops last.
    let made : Rc A := rc_build count payload drop;
    let both : Pair (Rc A) (Rc A) :=
        match made {
            Rc.rc c p d => Pair.pair (rc_build c p d) (rc_build c p d),
        };
    IO.pure both
}

// Reads CONSUME AND RETURN the handle (view-types P2, the same shape
// `Cell`/`Buf` use): `Rc` has no `Copy` instance, so a bare `Rc A` parameter
// cannot be read twice. A `Pair` threads it on.

/// The current count, with the handle returned.
pub def Rc.count (r : Rc A) : IO (Pair I64 (Rc A)) :=
    match r {
        Rc.rc count payload drop => rc_read_count count payload drop,
    }

def rc_read_count (count : Ref I64) (payload : Ref A) (drop : Ref (A -> IO Unit))
    : IO (Pair I64 (Rc A)) := do {
    let n <- Ref.get count;
    IO.pure (Pair.pair n (rc_build count payload drop))
}

/// Duplicate the payload out. Needs `[Copy A]` -- see this file's header.
pub def Rc.get [Copy A] (r : Rc A) : IO (Pair A (Rc A)) :=
    match r {
        Rc.rc count payload drop => rc_read_payload count payload drop,
    }

def rc_read_payload [Copy A] (count : Ref I64) (payload : Ref A) (drop : Ref (A -> IO Unit))
    : IO (Pair A (Rc A)) := do {
    let v <- Ref.get payload;
    IO.pure (Pair.pair v (rc_build count payload drop))
}

/// Overwrite the payload. Any type moves in; no `Copy` needed.
pub def Rc.set (r : Rc A) (v : A) : IO (Rc A) :=
    match r {
        Rc.rc count payload drop => rc_write_payload count payload drop v,
    }

def rc_write_payload (count : Ref I64) (payload : Ref A) (drop : Ref (A -> IO Unit)) (v : A)
    : IO (Rc A) := do {
    Ref.set payload v;
    IO.pure (rc_build count payload drop)
}

/// Drop one handle. The payload is released with the closure given to
/// `Rc.new` when the count reaches zero, and that closure runs EXACTLY once no
/// matter how many handles were taken.
///
/// This is the handle's ONE consuming use.
pub def Rc.release (r : Rc A) : IO Unit :=
    match r {
        Rc.rc count payload drop => rc_release_count count payload drop,
    }

def rc_release_count (count : Ref I64) (payload : Ref A) (drop : Ref (A -> IO Unit))
    : IO Unit := do {
    let left <- Ref.add_i64 count (0i64 - 1i64);
    if I64.beq left 0i64 then do {
        let v <- Ref.get payload;
        let f <- Ref.get drop;
        f v
    } else IO.pure Unit.unit
}
