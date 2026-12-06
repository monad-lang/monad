// The json mote's library root -- bare `use json` resolves here.
//
// Three modules: `json` (the value type, its error, the writer, the accessors
// and the serde classes), `json/parser` (a single-pass parser over `String`),
// and `serde_backend` (the `Serializer`/`Deserializer` instances for `Json`).
// Every consumer in this repo imports `Json` and nothing else -- `motes/toolkit`
// and `motes/lsp` build JSON with `Json.make_*` and read it with `Json.get_*`,
// which they reach by naming the module (`use json::json {...}`), exactly as
// they always have.
//
// `Parser` is exported because `Json.escape_string` needs the same UTF-8 width
// rule the parser uses; nothing else outside this mote should want it.
//
// No `{*}` globs.

pub use lib::json {Json, Json.ParseError, Json.parse, Json.to_string}
pub use json::parser {Parser.parse, Parser.char_width}
