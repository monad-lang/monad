/// `GrepTool`/`GlobTool`'s `ToolSpec`/`ToolImpl` values -- split from
/// `search.mo` for the same reason `file_tools.mo` is split from
/// `file.mo`.
use shuttle::tool {ToolSpec, ToolImpl}
use shuttle::gate {Capability}
use shuttle::tools::search {grep_run, glob_run}
use shuttle::tools::search_args {GrepArgs, GlobArgs}
use shale::schema {Shale.to_json}
use json::json {Json}

/// Both tools declare their `{pattern, path}` arguments for real:
/// `schema := Json.null` sends `"parameters":null`, which lenient
/// servers tolerate but strict ones refuse -- Mistral's pydantic
/// validation (measured live 2026-10-18) requires `parameters` to be
/// a dict and 422s the whole request over a null one. The declared
/// keys are also the model's contract: with `Json.null` it guesses
/// argument names (live-verified against Ollama, see `file_tools.mo`).

/// The schema is now REFLECTED from `GrepArgs`/`GlobArgs` themselves
/// (`search_args.mo`'s `JsonSchema!`), so the keys the model sees are the keys
/// the decoder accepts by construction rather than by two lists agreeing.
///
/// `follow_links` is why `GrepArgs` carries an `Option Bool` it never reads
/// from the struct: the schema must mention the parameter (the walk follows
/// symlinked directories by default, and `false` is a real mode), while
/// `search.mo` reads it off the raw JSON with a default of `true`. An
/// `Option` field is exactly the derive's "present and well-typed, or absent"
/// rule, so the struct can declare it without changing the decoder.

pub def GrepTool.spec : ToolSpec :=
    { name := "grep",
        description := "Search file contents recursively for a pattern. Follows symlinked directories by default, within a bounded depth and with loops detected, so a search under a linked path (e.g. a `plans/` symlink) reaches its files; pass follow_links=false to stay on real paths.",
        schema := Shale.to_json GrepArgs.json_schema }

pub def GrepTool.impl : ToolImpl :=
    { spec := GrepTool.spec, cap := Capability.read, run := grep_run }

pub def GlobTool.spec : ToolSpec :=
    { name := "glob",
        description := "Find files by name pattern. Arguments: pattern (a glob for file names), path (absolute directory), follow_links (optional boolean, default true -- the walk is depth-bounded and loop-safe; false sees only real files and directories).",
        schema := Shale.to_json GlobArgs.json_schema }

pub def GlobTool.impl : ToolImpl :=
    { spec := GlobTool.spec, cap := Capability.read, run := glob_run }
