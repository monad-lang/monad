/// `ReadTool`/`WriteTool`/`EditTool`'s `ToolSpec`/`ToolImpl` values --
/// split from `file.mo` for the same reason `message_types.mo` is
/// split from `message.mo`: a bare `{ field := val }` struct literal
/// at the top level of a file that ALSO has a `reflect_type_info!`
/// invocation (`file.mo` derives `ReadArgs`/`WriteArgs`/`EditArgs`)
/// fails macro-expansion's capture pass with "cannot infer the type
/// of `{ .. }`", even with an explicit `def x : T := { .. }`
/// annotation right there.
use shuttle::tool {ToolSpec, ToolImpl}
use shuttle::gate {Capability}
use shuttle::tools::file {read_run, write_run, edit_run}
use json::json {Json}
use std::map {Map, BTreeMap}

/// A JSON-Schema object for one string parameter. The three tools'
/// implementations deserialize their arguments via
/// `ReadArgs`/`WriteArgs`/`EditArgs` (`file_args.mo`), so the schema
/// must declare exactly those keys -- with `schema := Json.null` the
/// model has no contract to follow and guesses (live-verified against
/// Ollama: `file_path` instead of `path`).
pub def str_param (name : String) (desc : String) : Pair String Json :=
    Pair.pair name (Json.make_object (Map.insert "type" (Json.make_str "string") (Map.insert "description" (Json.make_str desc) BTreeMap.empty)))

/// `{"type":"object","properties":{...},"required":[...]}` for a
/// flat all-string-parameters tool.
pub def params_schema (params : List (Pair String Json)) : Json :=
    let props := Json.make_object (params_to_map params BTreeMap.empty) in
    Json.make_object (Map.insert "type" (Json.make_str "object") (Map.insert "properties" props (Map.insert "required" (Json.make_array (List.map pair_fst params)) BTreeMap.empty)))

#[partial]
def params_to_map (params : List (Pair String Json)) (acc : BTreeMap String Json) : BTreeMap String Json :=
    match params {
        List.empty => acc,
        List.cons p rest => match p { Pair.pair k v => params_to_map rest (Map.insert k v acc) },
    }

def pair_fst (p : Pair String Json) : Json := Json.make_str (match p { Pair.pair k _ => k })

def int_prop (name : String) (desc : String) : Pair String Json :=
    Pair.pair name (Json.make_object (Map.insert "type" (Json.make_str "integer") (Map.insert "description" (Json.make_str desc) BTreeMap.empty)))

/// One boolean parameter, for a tool that reads it from the raw JSON
/// (an optional argument does not ride the all-required derive).
pub def bool_param (name : String) (desc : String) : Pair String Json :=
    Pair.pair name (Json.make_object (Map.insert "type" (Json.make_str "boolean") (Map.insert "description" (Json.make_str desc) BTreeMap.empty)))

def read_params : List (Pair String Json) :=
    [str_param "path" "Absolute path of the file to read",
        int_prop "offset" "First line to show, 1-based (default 1).",
        int_prop "limit" "How many lines to show (default 2000). Page a large file instead of reading it whole."]

/// `path` is the only required field; `offset`/`limit` are optional.
def read_schema : Json :=
    Json.make_object (Map.insert "type" (Json.make_str "object")
        (Map.insert "properties" (Json.make_object (params_to_map read_params BTreeMap.empty))
            (Map.insert "required" (Json.make_array (List.cons (Json.make_str "path") List.empty)) BTreeMap.empty)))

def write_params : List (Pair String Json) :=
    [str_param "path" "Absolute path of the file to write", str_param "content" "Full contents to write"]

/// `edit`'s two forms. The SNIPPET form is the one to reach for: it names
/// the text to replace, so a three-line change costs three lines instead of
/// the whole file, and the match itself proves the caller read the current
/// content. Only `path` is required by `edit_run` (the forms are sniffed
/// from the raw JSON), so the schema marks just that one.
def edit_params : List (Pair String Json) :=
    [
        str_param "path" "Absolute path of the file to edit",
        str_param "old_string" "Snippet form: the exact text to replace (include enough surrounding lines to be unique)",
        str_param "new_string" "Snippet form: the replacement text",
        bool_param "replace_all" "Snippet form: replace every occurrence of old_string (default false, which refuses an ambiguous match)",
        str_param "expected_content" "Whole-file form: the file content as of your last read",
        str_param "new_content" "Whole-file form: the new full contents",
    ]

def edit_schema : Json :=
    Json.make_object (Map.insert "type" (Json.make_str "object")
        (Map.insert "properties" (Json.make_object (params_to_map edit_params BTreeMap.empty))
            (Map.insert "required" (Json.make_array (List.cons (Json.make_str "path") List.empty)) BTreeMap.empty)))

pub def ReadTool.spec : ToolSpec :=
    { name := "read", description := "Read a file's contents with line numbers. Page a large file with offset (1-based first line) and limit (lines, default 2000).", schema := read_schema }

pub def ReadTool.impl : ToolImpl :=
    { spec := ReadTool.spec, cap := Capability.read, run := read_run }

pub def WriteTool.spec : ToolSpec :=
    { name := "write", description := "Write a file's full contents.", schema := params_schema write_params }

pub def WriteTool.impl : ToolImpl :=
    { spec := WriteTool.spec, cap := Capability.write, run := write_run }

pub def EditTool.spec : ToolSpec :=
    { name := "edit",
        description := "Replace text in a file. Prefer the snippet form: pass old_string (an exact, unique snippet you read) and new_string, and only that text is rewritten -- the whole file is not resent and an unrelated concurrent change does not invalidate the edit. An absent or ambiguous (multiple-match) snippet is refused with the reason, and replace_all: true opts into every match. The whole-file form (expected_content plus new_content) remains for rewriting a file outright.",
        schema := edit_schema }

pub def EditTool.impl : ToolImpl :=
    { spec := EditTool.spec, cap := Capability.write, run := edit_run }
