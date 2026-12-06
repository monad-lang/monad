// `Buf E` lives in `init/` -- it is portable memory, not an OS side effect
// (AGENTS.md, "init vs std"). This file re-exports it so the existing
// `use std::buf { ... }` call sites keep resolving while they migrate to
// `use init::buf`; delete the shim once every caller names `init`.
//
// The names are listed EXPLICITLY, not globbed: `use M {n}` resolves against
// the names a module declares, and the loader does not enumerate a glob
// re-export (`declared_names_of`'s `use_item_declared_names` skips `{*}`),
// so `pub use init::buf {*}` would leave every brace import failing
// "declares no `Buf`". Add a name here when `init/src/buf.mo` gains one the
// corpus imports through `std`.
pub use init::buf {
    Buf, Buf.blend_mask, Buf.copy_into, Buf.copy_into_own, Buf.elem_kind, Buf.elem_kind_own,
    Buf.free_own, Buf.from_list_f32, Buf.get_f32, Buf.get_f32_own, Buf.get_f64,
    Buf.get_f64_own, Buf.get_i32, Buf.get_i32_own, Buf.get_i64, Buf.get_i64_own,
    Buf.get_u8, Buf.get_u8_own, Buf.length, Buf.length_own, Buf.new_f32,
    Buf.new_f32_own, Buf.new_i32, Buf.new_i32_own, Buf.new_i64, Buf.new_i64_own,
    Buf.new_u8, Buf.new_u8_own, Buf.of_bytebuf_own, Buf.of_list_own, Buf.set_f32,
    Buf.set_f32_own, Buf.set_i32, Buf.set_i32_own, Buf.set_i64, Buf.set_i64_own,
    Buf.set_u8, Buf.set_u8_own, Buf.to_list_f32, Buf.with_ptr,
}

// Gated with the constructors themselves (`init/buf`): enable the two
// features together (`MONAD_FEATURES=init/buf,std/buf`).
#[cfg {feature := "buf"}]
pub use init::buf {Buf.of_bytebuf, Buf.of_list}
