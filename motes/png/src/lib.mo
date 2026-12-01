// The png mote's library root -- bare `use png` resolves here.
//
// The image value, its editing methods, and decode/encode plus file helpers.
// The chunk types and grammar live in `png::chunk`; import them explicitly
// (`use png::chunk {PngHeader, PngChunk}`), the same way `parsec::binary` is
// reached by its submodule path. The filter and color modules are
// implementation detail, reached the same way from a test.
pub use lib::png {
    PngImage, PngPixel,
    PngImage.width, PngImage.height, PngImage.pixels, PngImage.is_empty,
    PngImage.index, PngImage.pixel, PngImage.set_pixel, PngImage.fill,
    PngImage.new, PngImage.of_parts,
    inspect, inspect_buf, parse_error_message,
    decode, decode_buf, decode_bytes, decode_file,
    encode_buf, encode_bytes, encode_file,
}

pub use lib::ppm {ppm_header, ppm_bytes, write_ppm}
