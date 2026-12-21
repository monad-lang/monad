/// `Clone` in the presence of mutable state.
///
/// A pure `clone` cannot allocate a fresh cell, so an instance for a type
/// that holds a `Ref` has to decide: share it, or do nothing. This test pins
/// the shared behaviour, which is why `Ref` itself has no `Clone` instance —
/// a caller who wants a fresh cell says so at the type.
///
/// (Independence of cloned *pure* storage is guaranteed by construction but
/// unobservable without a mutable cell, so it is documented in
/// `init/src/clone.mo` rather than asserted here.)
use std::ref {Ref}

// Named `RefCell`, not `Cell`: a target module's own decl may not bare-name
// collide with a loaded-closure decl -- `init::view::Cell` is in every
// closure now that `init::shared` imports `init::view`, and the build/test
// re-elaboration scope resolves the collision to "unknown type 'Cell'"
// while `monad check` stays green. Rename back once the scope builder
// gives the target module's own decls precedence.
struct RefCell {
    value : Ref I64
}

instance Clone RefCell {
    // `clone : A -> Pair A A` (memory-rules M3): duplicate the cell, returning
    // both owners. The `Ref` field is shared by design, so both halves may read
    // and write it -- that is what the test asserts.
    def clone (c : RefCell) : Pair RefCell RefCell :=
        // Destructure rather than `c.value`: a field read via dot counts as a
        // use of `c`, so two of them would be a double use. The pattern binder
        // is the field, and `Ref` is `Copy`, so it may appear twice. The
        // literals bind to annotated locals first -- a bare struct literal in
        // argument position is a shape the Rust host mis-resolves (AGENTS.md's
        // "Bare struct literals in argument/return position" gotcha).
        match c {
            { value } =>
                let c1 : RefCell := { value := value } in
                let c2 : RefCell := { value := value } in
                Pair.pair c1 c2,
        }
}

#[test]
def test_clone_of_mutable_state_shares_the_cell : IO Bool := do {
    let r <- Ref.new 1;
    let c : RefCell := { value := r };
    // `Clone.clone` hands back BOTH owners, so both halves are available here.
    match Clone.clone c {
        Pair.pair c1 c2 => do {
            let dv : Ref I64 := c2.value;
            let cv : Ref I64 := c1.value;
            let _ <- Ref.set dv 2;
            let v <- Ref.get cv;
            return (I64.beq v 2)
        },
    }
}
