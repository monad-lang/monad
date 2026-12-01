/// `pnginfo`: describe a PNG file -- the IHDR fields and the chunk table --
/// and optionally export a P6 PPM of the decoded pixels.
///
/// The parsing/decoding lives in the `png` mote; this binary is the thin I/O
/// shell, mirroring `motes/elf`'s `elfinfo`. It uses `IO.read_file_bytes` and
/// the mote's ungated helpers, so it needs no feature flag.
use clap::parse {Cli.run}
use clap::spec {
    Cli.CommandSpec, Cli.Parsed, Cli.command, Cli.option_optional, Cli.option_value,
    Cli.positional, Cli.positional_values, Cli.with_args, Cli.with_name, Cli.with_version,
}
use std::buf {Buf}
use std::io {IO.write_stderr}
use std::path {Path, PathError}
use std::stream {StreamError}
use parsec::core {ParseError}
use zlib {list_to_buf}
use lib::chunk {PngHeader, PngChunk}
use png {
    PngImage, PngImage.width, PngImage.height,
    inspect_buf, decode_buf, parse_error_message,
}
use lib::ppm {write_ppm}

def spec : Cli.CommandSpec :=
    Cli.with_version "0.1.0"
        (Cli.with_name "pnginfo"
            (Cli.with_args
                [
                    Cli.positional "file" "the PNG file to describe",
                    Cli.option_optional "ppm" "p" "path" "write a P6 PPM of the decoded image",
                ]
                (Cli.command "pnginfo" "Describe a PNG file")))

pub struct Args {
    file : String,
    ppm : String,
}

instance Copy Args {
    def copy (a : Args) : Pair Args Args :=
        match a {
            { file, ppm } =>
                let x : Args := { file := file, ppm := ppm } in
                let y : Args := { file := file, ppm := ppm } in
                Pair.pair x y,
        }
}

def first_or_empty (xs : List String) : String :=
    match xs {
        List.empty => "",
        List.cons x _ => x,
    }

def decode_args (p : Cli.Parsed) : Result String Args :=
    let file : String := first_or_empty (Cli.positional_values 0i64 p) in
    let ppm : String :=
        match Cli.option_value "ppm" p {
            Option.some s => s,
            Option.none => "",
        } in
    let a : Args := { file := file, ppm := ppm } in
    Result.ok a

def color_name (ct : I64) : String :=
    if I64.beq ct 0i64 then "gray"
    else if I64.beq ct 2i64 then "rgb"
    else if I64.beq ct 3i64 then "palette"
    else if I64.beq ct 4i64 then "gray+alpha"
    else if I64.beq ct 6i64 then "rgba"
    else "unknown"

def interlace_name (im : I64) : String :=
    if I64.beq im 0i64 then "none" else "Adam7"

def print_header (h : PngHeader) : IO Unit := do {
    let _ <- IO.println "PNG Header:";
    let _ <- IO.println (String.concat "  width: " (I64.to_string h.width));
    let _ <- IO.println (String.concat "  height: " (I64.to_string h.height));
    let _ <- IO.println (String.concat "  bit depth: " (I64.to_string h.bit_depth));
    let _ <- IO.println (String.concat "  color type: "
        (String.concat (color_name h.color_type)
            (String.concat " (" (String.concat (I64.to_string h.color_type) ")"))));
    let _ <- IO.println (String.concat "  compression: " (I64.to_string h.compression_method));
    let _ <- IO.println (String.concat "  filter: " (I64.to_string h.filter_method));
    IO.println (String.concat "  interlace: " (interlace_name h.interlace_method))
}

#[terminating]
def print_chunk (c : PngChunk) (rest : List PngChunk) : IO Unit := do {
    let line : String :=
        String.concat "  "
            (String.concat c.kind
                (String.concat " length="
                    (String.concat (I64.to_string c.length)
                        (String.concat " crc=" (U32.to_string c.crc)))));
    let _ <- IO.println line;
    print_chunks rest
}

#[terminating]
def print_chunks (cs : List PngChunk) : IO Unit :=
    match cs {
        List.empty => IO.pure Unit.unit,
        List.cons c rest => print_chunk c rest,
    }

def fail_msg (s : String) : IO I64 := do {
    let _ <- IO.write_stderr s;
    IO.pure 1i64
}

def write_out_to (a : Args) (img : PngImage) (path : Path) : IO I64 := do {
    let r <- write_ppm img path;
    match r {
        Result.err e => fail_msg (String.concat "pnginfo: " (String.concat e "\n")),
        Result.ok _ => do {
            let _ <- IO.println (String.concat "wrote "
                (String.concat a.ppm
                    (String.concat " ("
                        (String.concat (I64.to_string (PngImage.width img))
                            (String.concat "x"
                                (String.concat (I64.to_string (PngImage.height img)) ")"))))));
            IO.pure 0i64
        },
    }
}

def write_out (a : Args) (img : PngImage) : IO I64 :=
    match Path.of a.ppm {
        Result.err e =>
            fail_msg (String.concat "pnginfo: "
                (String.concat (PathError.to_string e) "\n")),
        Result.ok path => write_out_to a img path,
    }

def export_ppm (a : Args) (b : Shared (Buf U8)) : IO I64 := do {
    let d <- decode_buf b;
    match d {
        Result.err e => fail_msg (String.concat "pnginfo: " (String.concat e "\n")),
        Result.ok img => write_out a img,
    }
}

def report_parts (a : Args) (b : Shared (Buf U8)) (h : PngHeader) (cs : List PngChunk)
    : IO I64 := do {
    let _ <- print_header h;
    let _ <- IO.println "Chunks:";
    let _ <- print_chunks cs;
    if String.is_empty a.ppm
    then IO.pure 0i64
    else export_ppm a b
}

def report (a : Args) (b : Shared (Buf U8)) (pair : Pair PngHeader (List PngChunk))
    : IO I64 :=
    match pair {
        Pair.pair h cs => report_parts a b h cs,
    }

def report_bad (e : ParseError) : IO I64 :=
    fail_msg (String.concat "pnginfo: bad PNG: "
        (String.concat (parse_error_message e)
            (String.concat " at byte "
                (String.concat (I64.to_string (ParseError.error_offset e)) "\n"))))

def report_inspect (a : Args) (b : Shared (Buf U8))
    (r : Result ParseError (Pair PngHeader (List PngChunk))) : IO I64 :=
    match r {
        Result.err e => report_bad e,
        Result.ok pair => report a b pair,
    }

def load (a : Args) (xs : List U8) : IO I64 := do {
    let b <- list_to_buf xs;
    report_inspect a b (inspect_buf b)
}

def run_read (a : Args) (read : Result StreamError (List U8)) : IO I64 :=
    match read {
        Result.err e =>
            fail_msg (String.concat "pnginfo: " (String.concat a.file
                (String.concat ": " (String.concat e.message "\n")))),
        Result.ok xs => load a xs,
    }

def run_path (a : Args) (path : Path) : IO I64 := do {
    let read <- IO.read_file_bytes path;
    run_read a read
}

def run (a : Args) : IO I64 :=
    if String.is_empty a.file
    then do {
        let _ <- IO.write_stderr "usage: pnginfo <file> [--ppm out.ppm]\n";
        IO.pure 2i64
    }
    else
        match Path.of a.file {
            Result.err e =>
                fail_msg (String.concat "pnginfo: "
                    (String.concat (PathError.to_string e) "\n")),
            Result.ok path => run_path a path,
        }

def main (args : List String) : IO I64 := Cli.run spec args decode_args run
