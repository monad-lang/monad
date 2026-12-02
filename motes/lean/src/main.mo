/// `monad-lean`: replay a stream of declarations exported from Lean and
/// re-check every one with the Monad kernel.
///
/// The body arrives with the codec and the kernel; this file exists so the
/// mote has a target and the build has a name to hang the binary on.
use std::process {exec_cmd}
use lib::kernel::level {Level}

def placeholder : Level := Level.zero

def main : IO Unit := do {
    IO.println ("monad-lean: kernel under construction (" ++ Level.to_string placeholder ++ ")")
}
