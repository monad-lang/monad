/// A kernel symbol's portable spelling.
///
/// A leaf module because three callers need it and none should drag the
/// compiler-driver (or the GPU renderer) in to get it: `build.mo` names the
/// CPU artifacts, `cli/src/main.mo` names the probe files, and
/// `gpu.mo` names the `gpu.func` entry point. The last is a CORRECTNESS
/// requirement, not a file-name convenience: the NVPTX printer aborts with
/// `LLVM ERROR: Symbol name with unsupported characters` on an entry point
/// named `@"main::saxpy"`, so the GPU symbol must be the sanitized form.
#[partial]
pub def file_stem (name : String) : String := match String.index_of name "::" {
    Option.none => name,
    Option.some i =>
        String.concat_all [String.slice name 0 i, "__",
            file_stem (String.slice name (i + 2) (String.length name - i - 2))],
}
