/// `ShellTool`'s `ToolSpec`/`ToolImpl` values -- split from `shell.mo` for
/// the same reason `file_tools.mo` is split from `file.mo`: a bare
/// `{ field := val }` struct literal at the top level of a file that ALSO
/// has a `reflect_type_info!` invocation (`shell.mo` derives `ShellArgs`)
/// fails macro-expansion's capture pass with "cannot infer the type of
/// `{ .. }`".
///
/// THE SCHEMA IS REFLECTED, so this file no longer needs `file_tools.mo`'s
/// `params_schema` helpers at all -- which is how phase 4 deletes the copies:
/// there is no schema vocabulary here to keep in step with the decoder, only
/// `ShellArgs`, which `shell.mo` already decodes.
use shuttle::tool {ToolSpec, ToolImpl}
use shuttle::gate {Capability}
use shuttle::tools::shell {shell_run}
use shuttle::tools::shell_args {ShellArgs}
use shale::schema {Shale.to_json}
use json::json {Json}

pub def ShellTool.spec : ToolSpec :=
    { name := "shell",
        description := "Run a shell command and return its merged output. Arguments: command (stdout and stderr are merged; output beyond 200 lines is truncated and the command killed).",
        schema := Shale.to_json ShellArgs.json_schema }

pub def ShellTool.impl : ToolImpl :=
    { spec := ShellTool.spec, cap := Capability.exec, run := shell_run }
