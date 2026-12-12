/// `CString.read`'s NULL guard, and `Ptr.is_null` itself.
///
/// A separate file because `cstring.mo` is not on `std/src/lib.mo`'s
/// re-export hub, and a `#[test]` inside a hub module is never attributed
/// to a target and is silently skipped.
///
/// The bug these pin was latent for as long as the module existed:
/// `CString.read_shared` ran `cstring_strlen` BEFORE any guard, so
/// `CString.read Ptr.null` was a SIGSEGV. That is not a hypothetical
/// input — `dlerror` returns NULL whenever there is no error, and `dlsym`
/// returns NULL on a miss, so EVERY loader call site hits it. Measured
/// while proving `plans/implementations/dynamic-loading.md`'s handshake by
/// hand; `plans/implementations/pure-libdl.md` Phase 0 lists it as a hard
/// prerequisite.
///
/// `Ptr` has no `BEq`, so `p == Ptr.null` is a type error (`no instance of
/// BEq for Ptr`) and `memcmp(p, q, 0)` is not a substitute — it returns 0
/// for ANY two pointers, so it would answer "equal" for every non-NULL
/// pointer too. `Ptr.is_null` is the only honest test, which is why these
/// tests exercise it directly as well as through `CString.read`.
use std::cstring {CString.read, CString.read_n, CString.bytes}

/// The primitive itself: `Ptr.null` is null, and a real address is not.
///
/// The non-NULL half needs a genuine pointer, and the only ones Monad code
/// can produce without forging an address are the fixed sentinels. `-1` is
/// as non-NULL as an address gets, and `Ptr.minus_one` is the one such
/// constant the prelude already exposes.
#[test]
def test_ptr_is_null_on_null : Bool :=
    Ptr.is_null Ptr.null

#[test]
def test_ptr_is_null_on_a_sentinel : Bool :=
    Bool.not (Ptr.is_null Ptr.minus_one)

/// The fix proper: reading NULL is `""`, not a crash. Before the guard
/// this test did not fail — the driver died.
#[test]
def test_cstring_read_null_is_empty : IO Bool := do {
    let s <- CString.read Ptr.null;
    return String.is_empty s
}

/// `read_n` and `bytes` carry the same hazard (`memcpy` from NULL), so the
/// same guard, and `n = 0` stays the empty answer it always was rather
/// than becoming an error.
#[test]
def test_cstring_read_n_null_is_empty : IO Bool := do {
    let s <- CString.read_n Ptr.null 16;
    return String.is_empty s
}

#[test]
def test_cstring_read_n_zero_length_is_empty : IO Bool := do {
    let s <- CString.read_n Ptr.null 0;
    return String.is_empty s
}

#[test]
def test_cstring_bytes_null_is_empty : IO Bool := do {
    let xs <- CString.bytes Ptr.null 16;
    return List.is_empty xs
}
