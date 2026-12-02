// `ByteBuf` lives in `init/` -- it is portable memory, not an OS side effect
// (AGENTS.md, "init vs std"). This file re-exports it so the existing
// `use std::bytebuf { ... }` call sites keep resolving while they migrate to
// `use init::bytebuf`; delete the shim once every caller names `init`.
//
// Listed explicitly rather than globbed, for the reason `std/src/buf.mo`
// gives: a brace import resolves against a module's declared names and a
// glob re-export declares none.
pub use init::bytebuf {
    ByteBuf, ByteBuf.alloc, ByteBuf.copy_into, ByteBuf.free, ByteBuf.length,
    ByteBuf.of_list, ByteBuf.of_string, ByteBuf.ptr, ByteBuf.take_ptr,
    ByteBuf.to_list, ByteBuf.to_string, ByteBuf.truncate,
}
