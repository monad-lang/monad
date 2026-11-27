#![mote { name := "gen_web_runtime_js", deps := [jsgen, web_wasm, web_event] }]

use std::io {IO.write_stdout}
use web_wasm::runtime_js {RuntimeJs.source}

def main : IO Unit := IO.write_stdout RuntimeJs.source
