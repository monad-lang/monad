/// The listener's configuration: which port, and which host.
///
/// A module of its own rather than part of `main.mo` because `main.mo` is a
/// `[[bin]]` target, and a binary target is not importable -- the port parse
/// is the one piece of startup logic worth pinning in a test, and a test
/// cannot reach a name declared in the bin.
///
/// The HOST is a constant, not a setting. W1 binds loopback and nothing else:
/// a board that must never be exposed off-host cannot have a flag for where
/// it listens.
use init::string {}
use std::io {IO.get_env}

/// The port to listen on when `WEAVER_WEB_PORT` says nothing.
pub def WvConfig.port_default : U16 := 8787u16

/// The host the listener binds. Never configurable in W1.
pub def WvConfig.host_loopback : String := "127.0.0.1"

/// The digit `d` (0..9) as `U16`. There is no `U16.of_i64`, so the list is
/// the lookup `motes/moon/src/static_cli.mo:35-42` uses.
#[terminating]
def digit_u16 (i : I64) (ds : List U16) : U16 :=
    match ds {
        List.empty => 0u16,
        List.cons d rest => if I64.beq i 0 then d else digit_u16 (I64.sub i 1) rest,
    }

pub def WvConfig.digits_u16 : List U16 := [0u16, 1u16, 2u16, 3u16, 4u16, 5u16, 6u16, 7u16, 8u16, 9u16]

/// A port in 1..65535. The I64 shadow catches overflow before the `U16`
/// wraps, which is why the accumulation is checked in `I64` and only then
/// narrowed -- the same shape `static_cli.mo` uses.
#[terminating]
def parse_port_go (bytes : List U8) (acc : U16) (wide : I64) : Result String U16 :=
    match bytes {
        List.empty =>
            if I64.lt 0 wide
            then Result.ok acc
            else Result.err "weaver_web: WEAVER_WEB_PORT must be in 1..65535",
        List.cons b rest =>
            let d : I64 := I64.sub (U8.to_i64 b) 48 in
            if Bool.or (I64.lt d 0) (I64.gt d 9)
            then Result.err "weaver_web: WEAVER_WEB_PORT is not a decimal port"
            else
                let next_wide : I64 := I64.add (I64.mul wide 10) d in
                if I64.gt next_wide 65535
                then Result.err "weaver_web: WEAVER_WEB_PORT must be in 1..65535"
                else parse_port_go rest (U16.add (U16.mul acc 10u16) (digit_u16 d WvConfig.digits_u16)) next_wide,
    }

/// Parse and range-check. Done by hand rather than through `parsec::number`
/// so this mote's manifest stays at the dependencies W1 uses: a port is a
/// decimal string, and the range check happens in `I64` where it cannot wrap.
///
/// A value that is not a port is REFUSED by name rather than silently
/// replaced, because a board that listens somewhere unexpected is exactly the
/// failure the auth posture exists to prevent.
pub def WvConfig.parse_port (s : String) : Result String U16 :=
    if String.is_empty s
    then Result.err "weaver_web: WEAVER_WEB_PORT is empty"
    else parse_port_go (String.to_list s) 0u16 0

/// The port to listen on: `WEAVER_WEB_PORT`, else `WvConfig.port_default`.
/// An empty or whitespace-only value is the default; anything else is parsed
/// and range-checked, and a bad value is an ERROR rather than a silent
/// fallback (see `WvConfig.parse_port`).
pub def WvConfig.port_of_env : IO (Result String U16) := do {
    let got <- IO.get_env "WEAVER_WEB_PORT";
    match got {
        Option.none => IO.pure (Result.ok WvConfig.port_default),
        Option.some raw => do {
            let s : String := String.trim raw;
            if String.is_empty s
            then IO.pure (Result.ok WvConfig.port_default)
            else IO.pure (WvConfig.parse_port s)
        },
    }
}
