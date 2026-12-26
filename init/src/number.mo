/// Number types and operations

// I8

#[native i8_add]
def I8.add (a b : I8) : I8

#[native i8_sub]
pub def I8.sub (a b : I8) : I8

#[native i8_mul]
def I8.mul (a b : I8) : I8

#[native i8_div]
def I8.div (a b : I8) : I8

#[native i8_eq]
pub def I8.beq (a b : I8) : Bool

#[native i8_lt]
def I8.lt (a b : I8) : Bool

#[native i8_gt]
pub def I8.gt (a b : I8) : Bool

#[native i8_to_string]
pub def I8.to_string (a : I8) : String

pub instance Add I8 {
    def add (a b : I8) : I8 := I8.add a b
}

pub instance Sub I8 {
    def sub (a b : I8) : I8 := I8.sub a b
}

pub instance Mul I8 {
    def mul (a b : I8) : I8 := I8.mul a b
}

pub instance Div I8 {
    def div (a b : I8) : I8 := I8.div a b
}

pub instance BEq I8 {
    def beq (a b : I8) : Bool := I8.beq a b
}

pub instance BOrd I8 {
    def lt (a b : I8) : Bool := I8.lt a b
    def gt (a b : I8) : Bool := I8.gt a b
    def lte (a b : I8) : Bool := Bool.not (I8.gt a b)
    def gte (a b : I8) : Bool := Bool.not (I8.lt a b)
}

pub instance ToString I8 {
    def to_string (a : I8) : String := I8.to_string a
}

// I16

#[native i16_add]
def I16.add (a b : I16) : I16

#[native i16_sub]
pub def I16.sub (a b : I16) : I16

#[native i16_mul]
def I16.mul (a b : I16) : I16

#[native i16_div]
def I16.div (a b : I16) : I16

#[native i16_eq]
pub def I16.beq (a b : I16) : Bool

#[native i16_lt]
def I16.lt (a b : I16) : Bool

#[native i16_gt]
pub def I16.gt (a b : I16) : Bool

#[native i16_to_string]
pub def I16.to_string (a : I16) : String

pub instance Add I16 {
    def add (a b : I16) : I16 := I16.add a b
}

pub instance Sub I16 {
    def sub (a b : I16) : I16 := I16.sub a b
}

pub instance Mul I16 {
    def mul (a b : I16) : I16 := I16.mul a b
}

pub instance Div I16 {
    def div (a b : I16) : I16 := I16.div a b
}

pub instance BEq I16 {
    def beq (a b : I16) : Bool := I16.beq a b
}

pub instance BOrd I16 {
    def lt (a b : I16) : Bool := I16.lt a b
    def gt (a b : I16) : Bool := I16.gt a b
    def lte (a b : I16) : Bool := Bool.not (I16.gt a b)
    def gte (a b : I16) : Bool := Bool.not (I16.lt a b)
}

pub instance ToString I16 {
    def to_string (a : I16) : String := I16.to_string a
}

// I32

#[native i32_add]
def I32.add (a b : I32) : I32

#[native i32_sub]
pub def I32.sub (a b : I32) : I32

#[native i32_mul]
def I32.mul (a b : I32) : I32

#[native i32_div]
def I32.div (a b : I32) : I32

#[native i32_eq]
pub def I32.beq (a b : I32) : Bool

#[native i32_lt]
def I32.lt (a b : I32) : Bool

#[native i32_gt]
pub def I32.gt (a b : I32) : Bool

#[native i32_to_string]
pub def I32.to_string (a : I32) : String

#[native i32_to_i64]
pub def I32.to_i64 (a : I32) : I64

pub instance Add I32 {
    def add (a b : I32) : I32 := I32.add a b
}

pub instance Sub I32 {
    def sub (a b : I32) : I32 := I32.sub a b
}

pub instance Mul I32 {
    def mul (a b : I32) : I32 := I32.mul a b
}

pub instance Div I32 {
    def div (a b : I32) : I32 := I32.div a b
}

pub instance BEq I32 {
    def beq (a b : I32) : Bool := I32.beq a b
}

pub instance BOrd I32 {
    def lt (a b : I32) : Bool := I32.lt a b
    def gt (a b : I32) : Bool := I32.gt a b
    def lte (a b : I32) : Bool := Bool.not (I32.gt a b)
    def gte (a b : I32) : Bool := Bool.not (I32.lt a b)
}

pub instance ToString I32 {
    def to_string (a : I32) : String := I32.to_string a
}

// I64

#[native i64_add]
pub def I64.add (a b : I64) : I64

#[native i64_sub]
pub def I64.sub (a b : I64) : I64

#[native i64_mul]
pub def I64.mul (a b : I64) : I64

#[native i64_div]
pub def I64.div (a b : I64) : I64

/// Signed remainder. A zero divisor yields 0, matching `I64.div`.
#[native i64_rem]
pub def I64.rem (a b : I64) : I64

/// The `mod` spelling of `I64.rem` (truncated division, like Rust's `%`).
pub def I64.mod (a b : I64) : I64 := I64.rem a b

#[native i64_and]
pub def I64.and (a b : I64) : I64

#[native i64_or]
pub def I64.or (a b : I64) : I64

#[native i64_xor]
pub def I64.xor (a b : I64) : I64

#[native i64_shl]
pub def I64.shl (a b : I64) : I64

/// Arithmetic (sign-propagating) shift, like Rust's `>>` on `i64`.
#[native i64_shr]
pub def I64.shr (a b : I64) : I64

pub def I64.not (a : I64) : I64 := I64.xor a (0 - 1)

#[native i64_lt]
pub def I64.lt (a b : I64) : Bool

#[native i64_gt]
pub def I64.gt (a b : I64) : Bool

#[native i64_to_u64]
pub def I64.to_u64 (a : I64) : U64

/// For FFI calls that take a C `int` (`SSL_set_fd` in motes/tls takes
/// the socket's descriptor). Identity at the payload level; no
/// truncation is applied, matching the reference's `int_to_int`.
#[native i64_to_i32]
pub def I64.to_i32 (a : I64) : I32

#[native i64_to_u32]
pub def I64.to_u32 (a : I64) : U32

#[native i64_eq]
pub def I64.beq (a b : I64) : Bool

#[native i64_to_string]
pub def I64.to_string (a : I64) : String

/// Arithmetic negation. Canonical home for what `lang/json.mo` and
/// `lang/toml.mo` each had as their own `neg_i64`/`Toml.neg_i64`
/// (duplicated only because top-level names are not file-scoped).
pub def I64.neg (n : I64) : I64 := 0 - n

pub instance Add I64 {
    def add (a b : I64) : I64 := I64.add a b
}

pub instance Sub I64 {
    // `I64.sub`, NOT `a - b`: `infix (-) := HSub.sub`
    // (init/prelude.mo) dispatches the operator through the
    // `[Sub A] HSub A A A` bridge back to THIS instance, so the
    // operator spelling would make it call itself.
    def sub (a b : I64) : I64 := I64.sub a b
}

pub instance Mul I64 {
    def mul (a b : I64) : I64 := I64.mul a b
}

pub instance Div I64 {
    def div (a b : I64) : I64 := I64.div a b
}

pub instance BEq I64 {
    def beq (a b : I64) : Bool := I64.beq a b
}

pub instance BOrd I64 {
    def lt (a b : I64) : Bool := I64.lt a b
    def gt (a b : I64) : Bool := I64.gt a b
    def lte (a b : I64) : Bool := Bool.not (I64.gt a b)
    def gte (a b : I64) : Bool := Bool.not (I64.lt a b)
}

pub instance ToString I64 {
    def to_string (a : I64) : String := I64.to_string a
}

pub instance Hashable I64 {
    def hash (a : I64) : U64 := I64.to_u64 a
}

// U8

#[native u8_add]
pub def U8.add (a b : U8) : U8

#[native u8_sub]
pub def U8.sub (a b : U8) : U8

#[native u8_mul]
pub def U8.mul (a b : U8) : U8

#[native u8_div]
pub def U8.div (a b : U8) : U8

#[native u8_eq]
pub def U8.beq (a b : U8) : Bool

#[native u8_to_u64]
def U8.to_u64 (a : U8) : U64

/// Payload identity, like every `uN_to_*` conversion in this backend (a
/// `U8` is an i64 whose high bits are zero). Exists so Monad-level code
/// can take a byte back to `I64` without a second native family; the
/// evaluator's `String.to_list`/`String.get` bridge is the first caller.
#[native u8_to_i64]
pub def U8.to_i64 (a : U8) : I64

#[native u8_to_u32]
pub def U8.to_u32 (a : U8) : U32

#[native u8_lt]
pub def U8.lt (a b : U8) : Bool

#[native u8_gt]
pub def U8.gt (a b : U8) : Bool

#[native u8_to_string]
pub def U8.to_string (a : U8) : String

pub instance Add U8 {
    def add (a b : U8) : U8 := U8.add a b
}

pub instance Sub U8 {
    def sub (a b : U8) : U8 := U8.sub a b
}

pub instance Mul U8 {
    def mul (a b : U8) : U8 := U8.mul a b
}

pub instance Div U8 {
    def div (a b : U8) : U8 := U8.div a b
}

pub instance BEq U8 {
    def beq (a b : U8) : Bool := U8.beq a b
}

pub instance BOrd U8 {
    def lt (a b : U8) : Bool := U8.lt a b
    def gt (a b : U8) : Bool := U8.gt a b
    def lte (a b : U8) : Bool := Bool.not (U8.gt a b)
    def gte (a b : U8) : Bool := Bool.not (U8.lt a b)
}

pub instance ToString U8 {
    def to_string (a : U8) : String := U8.to_string a
}

// U16

#[native u16_add]
pub def U16.add (a b : U16) : U16

#[native u16_sub]
pub def U16.sub (a b : U16) : U16

#[native u16_mul]
pub def U16.mul (a b : U16) : U16

#[native u16_div]
def U16.div (a b : U16) : U16

#[native u16_eq]
pub def U16.beq (a b : U16) : Bool

#[native u16_lt]
def U16.lt (a b : U16) : Bool

#[native u16_gt]
pub def U16.gt (a b : U16) : Bool

#[native u16_to_string]
pub def U16.to_string (a : U16) : String

#[native u16_to_i64]
pub def U16.to_i64 (a : U16) : I64

pub instance Add U16 {
    def add (a b : U16) : U16 := U16.add a b
}

pub instance Sub U16 {
    def sub (a b : U16) : U16 := U16.sub a b
}

pub instance Mul U16 {
    def mul (a b : U16) : U16 := U16.mul a b
}

pub instance Div U16 {
    def div (a b : U16) : U16 := U16.div a b
}

pub instance BEq U16 {
    def beq (a b : U16) : Bool := U16.beq a b
}

pub instance BOrd U16 {
    def lt (a b : U16) : Bool := U16.lt a b
    def gt (a b : U16) : Bool := U16.gt a b
    def lte (a b : U16) : Bool := Bool.not (U16.gt a b)
    def gte (a b : U16) : Bool := Bool.not (U16.lt a b)
}

pub instance ToString U16 {
    def to_string (a : U16) : String := U16.to_string a
}

// U32

#[native u32_add]
pub def U32.add (a b : U32) : U32

#[native u32_sub]
pub def U32.sub (a b : U32) : U32

#[native u32_mul]
pub def U32.mul (a b : U32) : U32

#[native u32_div]
pub def U32.div (a b : U32) : U32

/// Remainder in `[0, b)`; a zero divisor yields 0, matching `U32.div`.
#[native u32_rem]
pub def U32.rem (a b : U32) : U32

pub def U32.mod (a b : U32) : U32 := U32.rem a b

#[native u32_eq]
pub def U32.beq (a b : U32) : Bool

#[native u32_lt]
pub def U32.lt (a b : U32) : Bool

#[native u32_gt]
pub def U32.gt (a b : U32) : Bool

#[native u32_to_string]
pub def U32.to_string (a : U32) : String

#[native u32_to_i64]
pub def U32.to_i64 (a : U32) : I64

pub instance Add U32 {
    def add (a b : U32) : U32 := U32.add a b
}

pub instance Sub U32 {
    def sub (a b : U32) : U32 := U32.sub a b
}

pub instance Mul U32 {
    def mul (a b : U32) : U32 := U32.mul a b
}

pub instance Div U32 {
    def div (a b : U32) : U32 := U32.div a b
}

pub instance BEq U32 {
    def beq (a b : U32) : Bool := U32.beq a b
}

pub instance BOrd U32 {
    def lt (a b : U32) : Bool := U32.lt a b
    def gt (a b : U32) : Bool := U32.gt a b
    def lte (a b : U32) : Bool := Bool.not (U32.gt a b)
    def gte (a b : U32) : Bool := Bool.not (U32.lt a b)
}

pub instance ToString U32 {
    def to_string (a : U32) : String := U32.to_string a
}

#[native u32_and]
pub def U32.and (a b : U32) : U32

#[native u32_or]
pub def U32.or (a b : U32) : U32

#[native u32_xor]
pub def U32.xor (a b : U32) : U32

#[native u32_shl]
pub def U32.shl (a b : U32) : U32

#[native u32_shr]
pub def U32.shr (a b : U32) : U32

#[native u32_to_u8]
pub def U32.to_u8 (a : U32) : U8

pub def U32.not (a : U32) : U32 := U32.xor a 0xFFFFFFFFu32

pub def U32.rotr (a n : U32) : U32 :=
    U32.or (U32.shr a n) (U32.shl a (U32.sub 32u32 n))

// U64

#[native u64_add]
pub def U64.add (a b : U64) : U64

#[native u64_sub]
pub def U64.sub (a b : U64) : U64

#[native u64_mul]
pub def U64.mul (a b : U64) : U64

#[native u64_div]
pub def U64.div (a b : U64) : U64

#[native u64_mod]
pub def U64.mod (a b : U64) : U64

#[native u64_xor]
pub def U64.xor (a b : U64) : U64

#[native u64_and]
pub def U64.and (a b : U64) : U64

#[native u64_or]
pub def U64.or (a b : U64) : U64

#[native u64_shl]
pub def U64.shl (a b : U64) : U64

/// Logical (zero-filling) shift, the unsigned counterpart of `I64.shr`.
#[native u64_shr]
pub def U64.shr (a b : U64) : U64

pub def U64.not (a : U64) : U64 := U64.xor a 0xFFFFFFFFFFFFFFFFu64

#[native u64_eq]
pub def U64.beq (a b : U64) : Bool

#[native u64_lt]
pub def U64.lt (a b : U64) : Bool

#[native u64_gt]
pub def U64.gt (a b : U64) : Bool

#[native u64_to_string]
pub def U64.to_string (a : U64) : String

#[native u64_to_i64]
pub def U64.to_i64 (a : U64) : I64

/// The exact decimal parse for a u64: digit text in, its u64 bit
/// pattern as an `I64` out. `U64.to_string` is the inverse — the same
/// text/bits pair `F64.bits_of_string`/`F64.to_string` already form for
/// floats. The digits parse into exactly the bits a `u64` literal of
/// the same text has, on every backend (`u64::from_str` on the Rust
/// host, `strtoull` in the C runtime, the evaluator's digit fold); the
/// compiler itself never calls it (the self-hosted parser's u64 gate
/// reuses its own digit fold, which keeps the native off the
/// bootstrap surface). Leading zeros are accepted.
/// Strict decimal digits only, 0 on anything else: a prefix parse of
/// `"12a4"` would leave the three backends disagreeing on the same
/// text, and 0 is already the out-of-range answer.
#[native string_to_u64_bits]
pub def U64.bits_of_string (text : String) : I64

pub instance Add U64 {
    def add (a b : U64) : U64 := U64.add a b
}

pub instance Sub U64 {
    def sub (a b : U64) : U64 := U64.sub a b
}

pub instance Mul U64 {
    def mul (a b : U64) : U64 := U64.mul a b
}

pub instance Div U64 {
    def div (a b : U64) : U64 := U64.div a b
}

pub instance Hashable U64 {
    def hash (a : U64) : U64 := a
}

pub instance BEq U64 {
    def beq (a b : U64) : Bool := U64.beq a b
}

pub instance BOrd U64 {
    def lt (a b : U64) : Bool := U64.lt a b
    def gt (a b : U64) : Bool := U64.gt a b
    def lte (a b : U64) : Bool := Bool.not (U64.gt a b)
    def gte (a b : U64) : Bool := Bool.not (U64.lt a b)
}

pub instance ToString U64 {
    def to_string (a : U64) : String := U64.to_string a
}

// F32

#[native f32_add]
pub def F32.add (a b : F32) : F32

#[native f32_sub]
pub def F32.sub (a b : F32) : F32

#[native f32_mul]
pub def F32.mul (a b : F32) : F32

#[native f32_div]
pub def F32.div (a b : F32) : F32

#[native f32_eq]
pub def F32.beq (a b : F32) : Bool

#[native f32_lt]
pub def F32.lt (a b : F32) : Bool

#[native f32_gt]
pub def F32.gt (a b : F32) : Bool

#[native f32_to_string]
pub def F32.to_string (a : F32) : String

/// Round to the nearest single-precision value (IEEE round-to-nearest;
/// out-of-range magnitudes become infinities).
#[native f64_to_f32]
pub def F64.to_f32 (a : F64) : F32

/// Widen exactly: every `F32` is representable as an `F64`.
#[native f32_to_f64]
pub def F32.to_f64 (a : F32) : F64

/// The nearest `F64` (exact for magnitudes up to 2^53).
#[native i64_to_f64]
pub def I64.to_f64 (a : I64) : F64

/// Truncate toward zero. NaN is 0; values beyond I64's range saturate to
/// its bounds.
#[native f64_to_i64]
pub def F64.to_i64 (a : F64) : I64

/// The f32 IEEE-754 bit pattern of the value, as a `U32`.
///
/// **Not a view of the payload's low four bytes.** An `F32` value here is the
/// f32-ROUNDED value held in a double (the uniform-storage invariant,
/// `plans/implementations/true-numeric-types.md` 3.1), so the pattern has to
/// come from the `float` the value narrows to. `1.0f32`'s payload double is
/// `1.0` (`0x3FF0000000000000`), whose low four bytes are `00000000` -- not
/// the `0x3F800000` this returns. `U32` rather than `I64` because a 4-byte
/// little-endian encoder wants the complete `and`/`or`/`xor`/`shl`/`shr`/`not`
/// surface, and it makes the width explicit.
#[native f32_to_bits]
pub def F32.to_bits (a : F32) : U32

/// The `F32` with f32 bit pattern `bits`.
///
/// The inverse of `F32.to_bits` on canonical patterns: `of_bits (to_bits x)`
/// restores `x` exactly. A signaling NaN may be quieted by the hardware
/// conversion, which the tests document rather than assert bit for bit.
#[native f32_of_bits]
pub def F32.of_bits (bits : U32) : F32

pub instance Add F32 {
    def add (a b : F32) : F32 := F32.add a b
}

pub instance Sub F32 {
    def sub (a b : F32) : F32 := F32.sub a b
}

pub instance Mul F32 {
    def mul (a b : F32) : F32 := F32.mul a b
}

pub instance Div F32 {
    def div (a b : F32) : F32 := F32.div a b
}

pub instance BEq F32 {
    def beq (a b : F32) : Bool := F32.beq a b
}

pub instance BOrd F32 {
    def lt (a b : F32) : Bool := F32.lt a b
    def gt (a b : F32) : Bool := F32.gt a b
    def lte (a b : F32) : Bool := Bool.not (F32.gt a b)
    def gte (a b : F32) : Bool := Bool.not (F32.lt a b)
}

pub instance ToString F32 {
    def to_string (a : F32) : String := F32.to_string a
}

// F64

#[native f64_add]
pub def F64.add (a b : F64) : F64

#[native f64_sub]
pub def F64.sub (a b : F64) : F64

#[native f64_mul]
pub def F64.mul (a b : F64) : F64

#[native f64_div]
pub def F64.div (a b : F64) : F64

#[native f64_eq]
pub def F64.beq (a b : F64) : Bool

#[native f64_lt]
pub def F64.lt (a b : F64) : Bool

#[native f64_gt]
pub def F64.gt (a b : F64) : Bool

#[native f64_to_string]
pub def F64.to_string (a : F64) : String

/// Text -> the double's own bit pattern: the decimal parser this backend
/// needs to lower a FLOAT LITERAL, since `Literal.flt` carries a
/// literal's source text rather than a value (`lang/types.mo`: there is
/// no native bridge from a decimal string to a float bit pattern on the
/// self-hosted side, which is why the literal keeps its text at all).
/// `lang/codegen/emit.mo`'s `compile_lit_ir` calls this to turn `5.0`
/// into the constant it emits, so the route is the ordinary one:
/// a `#[native]` def, wired like the rest of this family.
///
/// `I64`, not `F64`, because the result IS the bit pattern and an `F64`
/// is nothing else here -- a codegen caller wants it as the integer it
/// has to emit, with no further conversion in between. The C side is
/// `strtod` (`runtime/src/runtime.c`) and the Rust host's equivalent is
/// `f64::from_str` (`rust/core/src/core_native.rs`), which agree on every
/// spelling the number parser can produce; text that parses to nothing
/// gives 0.0 rather than failing, so a malformed literal is a wrong
/// constant instead of a compiler crash.
#[native f64_of_string]
pub def F64.bits_of_string (text : String) : I64

/// The value's IEEE-754 bit pattern, as the `I64` the payload already is.
///
/// `to_bits`/`of_bits` are total and mutually inverse on EVERY 64-bit
/// pattern -- `of_bits (to_bits x)` is `x` bit for bit, NaN payloads
/// included, because the payload IS the pattern and neither direction
/// computes anything.
///
/// `I64` rather than `U64`, matching `F64.bits_of_string` above and the
/// canonical one-word payload; a caller that wants shifts or masks splits it
/// with `I64.to_u64`.
#[native f64_to_bits]
pub def F64.to_bits (x : F64) : I64

/// The `F64` whose IEEE-754 bit pattern is `bits`.
#[native f64_of_bits]
pub def F64.of_bits (bits : I64) : F64

pub instance Add F64 {
    def add (a b : F64) : F64 := F64.add a b
}

pub instance Sub F64 {
    def sub (a b : F64) : F64 := F64.sub a b
}

pub instance Mul F64 {
    def mul (a b : F64) : F64 := F64.mul a b
}

pub instance Div F64 {
    def div (a b : F64) : F64 := F64.div a b
}

pub instance BEq F64 {
    def beq (a b : F64) : Bool := F64.beq a b
}

pub instance BOrd F64 {
    def lt (a b : F64) : Bool := F64.lt a b
    def gt (a b : F64) : Bool := F64.gt a b
    def lte (a b : F64) : Bool := Bool.not (F64.gt a b)
    def gte (a b : F64) : Bool := Bool.not (F64.lt a b)
}

pub instance ToString F64 {
    def to_string (a : F64) : String := F64.to_string a
}

/// A `Nat` as its `I64` payload -- O(n) over the unary representation, the
/// same walk `Nat.of_i64` takes in reverse. This is the bridge a
/// type-level index crosses to reach a runtime primitive: `Slice`'s
/// operations take an `I64` offset and convert a `Nat` index here.
#[partial]
pub def Nat.to_i64 (n : Nat) : I64 :=
    match n {
        zero => 0,
        succ m => I64.add 1 (Nat.to_i64 m)
    }

/// Build a `Nat` from an `I64` payload, the elaboration rewrite target
/// for context-only Nat literals (`(3 : Nat)` becomes `Nat.of_i64 3`;
/// `plans/implementations/true-numeric-types.md` §5, Phase 3.1). The
/// walk is O(n) over the unary representation -- the `#[repr(BigInt)]`
/// compact repr (Phase 5) makes this O(1) over the compact word and
/// this def stays the rewrite target unchanged. A negative payload
/// clamps to `Nat.zero`: a Nat cannot hold it, and the literal
/// elaboration rejects a negative literal at a `Nat`-expected position
/// anyway, so the clamp is unreachable from literals and only guards
/// direct calls.
#[partial]
pub def Nat.of_i64 (n : I64) : Nat :=
    if I64.lt n 0 then Nat.zero else nat_of_i64_walk n

/// The non-negative half of `Nat.of_i64`, split out so the clamp and
/// the walk each get one small def (the nested-`match`-inside-`if`
/// shape the checker handles worst). `#[partial]` lives on the public
/// entry point; this helper is reached only from there.
#[partial]
def nat_of_i64_walk (n : I64) : Nat :=
    match I64.beq n 0 {
        true => Nat.zero,
        false => Nat.succ (nat_of_i64_walk (I64.sub n 1))
    }

pub def Nat.to_string (n : Nat) : String := I64.to_string (Nat.to_i64 n)

pub instance ToString Nat {
    def to_string (n : Nat) : String := Nat.to_string n
}
