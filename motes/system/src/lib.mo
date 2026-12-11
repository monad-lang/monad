/// The re-export hub for the `system` mote (bare `system` resolves here).
///
/// The same shape as `sys/src/lib.mo` and `std/src/lib.mo`: the hub names
/// every module whose declarations a caller may spell. `mon` writes
/// `use system::proc {Process, Proc.list}` against this hub, so a module
/// missing here is a name that does not resolve at all.
///
/// `text` stays public because a caller parsing a /proc-adjacent file of its
/// own (a tool reading `/proc/<pid>/sched`, say) should reuse the cursor
/// rather than write a fourth splitter. Its namespace is `Split`, not
/// `Text`, so it composes with `sys::text`'s `Text.*` instead of colliding.
pub use lib::text {*}
pub use lib::proc {*}
