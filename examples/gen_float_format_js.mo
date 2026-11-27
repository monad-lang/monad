#![mote { name := "gen_float_format_js", deps := [jsgen, web_wasm, web_event] }]

use std::io {IO.write_stdout}
use web_wasm::float_js {FloatJs.source}

def main : IO Unit := IO.write_stdout FloatJs.source
