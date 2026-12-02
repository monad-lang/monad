/// Extract the PTX assembly from a lowered GPU module.
///
/// `gpu-module-to-binary{format=isa}` prints each serialized module as
/// `#gpu.object<#nvvm.target<…>, properties = {…}, assembly = "…">`. Only
/// the ASSEMBLY is deterministic (the `LLVMIRToISATimeInMs` property is
/// not), and only it is what `cuModuleLoadData` takes -- so this is the one
/// piece of the printed module `kernel/build.mo` reads.
///
/// ## The closing quote is the first plain `"` after the opening one
///
/// MLIR escapes every byte that is not printable ASCII, plus `"` and `\`
/// themselves, as `\XX`. An interior quote is therefore always `\22` and an
/// interior backslash always `\5C`, so "scan to the next `"`" is exact --
/// there is no escape state to track beyond the opening delimiter. This is
/// what `scripts/check-mlir-ptx.sh`'s awk does with `sub(/">\]$/, "", line)`;
/// decoding every `\XX` generically (rather than the four sequences the
/// pinned printer happens to emit) keeps this agreeing with that script on
/// any byte an LLVM bump might introduce.
///
/// Pure and toolchain-free, so it is tested without MLIR installed.

/// The PTX text inside the first `assembly = "…"` in `text`, decoded.
pub def extract_assembly (text : String) : Option String :=
    match String.index_of text "assembly = \"" {
        Option.none => Option.none,
        Option.some i =>
            let start : I64 := i + 12 in
            match closing_quote text (String.length text) start {
                Option.none => Option.none,
                Option.some stop =>
                    Option.some (decode_escapes (String.slice text start (stop - start))),
            },
    }

/// Index of the first `"` at or after `i`.
#[terminating]
def closing_quote (text : String) (len : I64) (i : I64) : Option I64 :=
    if I64.lt i len then
        if String.beq (String.slice text i 1) "\"" then Option.some i
        else closing_quote text len (i + 1)
    else Option.none

/// Decode MLIR's `\XX` byte escapes. A `\` that is not followed by two hex
/// digits is copied literally: the pinned printer never emits one, and a
/// decode that dropped text would corrupt a PTX body rather than fail loudly.
def decode_escapes (s : String) : String :=
    String.from_list (List.reverse (decode_go s (String.length s) 0 0 List.empty))

#[terminating]
def decode_go (s : String) (len : I64) (i : I64) (run : I64) (acc : List U8) : List U8 :=
    if I64.lt i len then
        if String.beq (String.slice s i 1) "\\" then
            match hex_byte_at s len (i + 1) {
                Option.some b =>
                    decode_go s len (i + 3) (i + 3) (List.cons b (copy_run s run i acc)),
                Option.none => decode_go s len (i + 1) run acc,
            }
        else decode_go s len (i + 1) run acc
    else copy_run s run len acc

/// Bytes `[from, upto)` consed onto `acc` (which is reversed at the end).
#[terminating]
def copy_run (s : String) (from : I64) (upto : I64) (acc : List U8) : List U8 :=
    if I64.lt from upto then
        match String.get s from {
            Option.some b => copy_run s (from + 1) upto (List.cons b acc),
            Option.none => acc,
        }
    else acc

/// The byte spelled by the two hex digits at `i`, or `none`.
def hex_byte_at (s : String) (len : I64) (i : I64) : Option U8 :=
    if I64.lt (i + 1) len then
        match String.get s i {
            Option.some hi => match String.get s (i + 1) {
                Option.some lo => match hex_digit hi {
                    Option.some h => match hex_digit lo {
                        Option.some l =>
                            Option.some (U32.to_u8 (I64.to_u32 ((h * 16) + l))),
                        Option.none => Option.none,
                    },
                    Option.none => Option.none,
                },
                Option.none => Option.none,
            },
            Option.none => Option.none,
        }
    else Option.none

/// A hex digit's value, or `none`. Byte-oriented for the reason
/// `String.get` is: `Char` has no operations and its index is a character
/// offset, not a byte offset (`init/src/string.mo`'s `get_char`).
def hex_digit (b : U8) : Option I64 :=
    let n : I64 := U8.to_i64 b in
    if I64.lt n 48 then Option.none
    else if I64.lt n 58 then Option.some (n - 48)
    else if I64.lt n 65 then Option.none
    else if I64.lt n 71 then Option.some (n - 55)
    else if I64.lt n 97 then Option.none
    else if I64.lt n 103 then Option.some (n - 87)
    else Option.none
