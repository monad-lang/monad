#!/usr/bin/env python3
"""Convert Canopy snapshots (P6 PPM or BMP) to PNG for visual inspection.

Why this exists: the renderer writes PPM because a pixel golden must not depend
on an image encoder, and SDL saves BMP because that is the one file format its
surface can be written to without a codec. Neither format is readable in the
tools a reviewer actually uses, so this script turns them into PNG with only the
Python standard library (zlib + struct). It is a development/inspection tool;
the golden gate compares the PPM/BMP bytes directly.

Usage: ppm-to-png.py FILE [FILE...]
Each FILE is written beside itself as FILE-with-.png.
"""

import os
import struct
import sys
import zlib


def read_ppm(path):
    with open(path, "rb") as f:
        data = f.read()
    pos = 0

    def token():
        nonlocal pos
        while pos < len(data):
            if data[pos : pos + 1] == b"#":
                while pos < len(data) and data[pos] not in b"\r\n":
                    pos += 1
            elif data[pos : pos + 1].isspace():
                pos += 1
            else:
                break
        start = pos
        while pos < len(data) and not data[pos : pos + 1].isspace():
            pos += 1
        return data[start:pos]

    magic = token()
    if magic != b"P6":
        raise ValueError(f"{path}: not a P6 PPM (magic {magic!r})")
    width = int(token())
    height = int(token())
    maxval = int(token())
    if maxval != 255:
        raise ValueError(f"{path}: only 8-bit PPM is supported (maxval {maxval})")
    # Exactly one whitespace byte separates the header from the payload.
    if pos < len(data) and data[pos : pos + 1].isspace():
        pos += 1
    need = width * height * 3
    payload = data[pos : pos + need]
    if len(payload) != need:
        raise ValueError(f"{path}: short payload ({len(payload)} of {need})")
    return width, height, payload


def read_bmp(path):
    with open(path, "rb") as f:
        data = f.read()
    if data[0:2] != b"BM":
        raise ValueError(f"{path}: not a BMP")
    pixel_offset = struct.unpack_from("<I", data, 10)[0]
    header_size = struct.unpack_from("<I", data, 14)[0]
    if header_size < 40:
        raise ValueError(f"{path}: unsupported BMP header size {header_size}")
    width = struct.unpack_from("<i", data, 18)[0]
    raw_height = struct.unpack_from("<i", data, 22)[0]
    bpp = struct.unpack_from("<H", data, 28)[0]
    compression = struct.unpack_from("<I", data, 30)[0]
    if compression != 0:
        raise ValueError(f"{path}: compressed BMP is not supported")
    if bpp not in (24, 32):
        raise ValueError(f"{path}: only 24/32-bit BMP is supported (got {bpp})")
    top_down = raw_height < 0
    height = abs(raw_height)
    stride = ((width * bpp + 31) // 32) * 4
    out = bytearray(width * height * 3)
    for row in range(height):
        src_row = row if top_down else height - 1 - row
        base = pixel_offset + src_row * stride
        dst = row * width * 3
        for x in range(width):
            b = data[base + x * (bpp // 8) + 0]
            g = data[base + x * (bpp // 8) + 1]
            r = data[base + x * (bpp // 8) + 2]
            out[dst + x * 3 : dst + x * 3 + 3] = bytes((r, g, b))
    return width, height, bytes(out)


def write_png(path, width, height, rgb):
    def chunk(kind, body):
        return (
            struct.pack(">I", len(body))
            + kind
            + body
            + struct.pack(">I", zlib.crc32(kind + body) & 0xFFFFFFFF)
        )

    rows = bytearray()
    stride = width * 3
    for y in range(height):
        rows.append(0)  # filter: none
        rows += rgb[y * stride : (y + 1) * stride]
    png = b"\x89PNG\r\n\x1a\n"
    png += chunk(b"IHDR", struct.pack(">IIBBBBB", width, height, 8, 2, 0, 0, 0))
    png += chunk(b"IDAT", zlib.compress(bytes(rows), 9))
    png += chunk(b"IEND", b"")
    with open(path, "wb") as f:
        f.write(png)


def convert(path):
    lower = path.lower()
    if lower.endswith(".ppm"):
        width, height, rgb = read_ppm(path)
    elif lower.endswith(".bmp"):
        width, height, rgb = read_bmp(path)
    else:
        raise ValueError(f"{path}: expected .ppm or .bmp")
    out = os.path.splitext(path)[0] + ".png"
    write_png(out, width, height, rgb)
    return out


def main(argv):
    if not argv:
        print(__doc__.strip(), file=sys.stderr)
        return 2
    for path in argv:
        out = convert(path)
        print(out)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
