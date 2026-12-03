// `ByteBuf` lives in `init/` -- it is portable memory, not an OS side effect
// (AGENTS.md, "init vs std"). This file re-exports it so the existing
// `use std::bytebuf { ... }` call sites keep resolving while they migrate to
// `use init::bytebuf`; delete the shim once every caller names `init`.
//
// Listed explicitly rather than globbed, for the reason `std/src/buf.mo`
// gives: a brace import resolves against a module's declared names and a
// glob re-export declares none.
pub use init::bytebuf {
    ByteBuf, ByteBuf.alloc, ByteBuf.alloc_own, ByteBuf.copy_into,
    ByteBuf.copy_into_own, ByteBuf.free, ByteBuf.free_own, ByteBuf.length,
    ByteBuf.length_own, ByteBuf.of_list, ByteBuf.of_list_own, ByteBuf.of_string,
    ByteBuf.of_string_own, ByteBuf.ptr, ByteBuf.take_ptr, ByteBuf.to_list,
    ByteBuf.to_list_own, ByteBuf.to_string, ByteBuf.to_string_own,
    ByteBuf.truncate, ByteBuf.truncate_own,
}
