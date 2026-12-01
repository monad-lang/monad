// The zlib mote's library root -- bare `use zlib` resolves here.
//
// The public surface only. `crc` and `bufs` are re-exported wholesale because
// they are small, self-contained utility modules; `inflate` and `deflate`
// expose their entry points and are reached explicitly when a caller wants a
// lower-level primitive (`zlib::inflate::inflate_into`).
pub use lib::crc {
    crc32_table, crc32_start, crc32_finish, crc32_byte,
    crc32_list, crc32_range, crc32_buf,
    adler32_list, adler32_buf,
}
pub use lib::bufs {list_to_buf, buf_to_list}
pub use lib::deflate {zlib_stored, zlib_compress_stored, zlib_stored_size}
pub use lib::inflate {inflate_into, zlib_uncompress}
