/// The compiler's command line, declared once and parsed by `#[derive Cli]`.
///
/// Kept out of `main.mo` for two reasons. The derive's capture re-checks and
/// lowers every def in the module being expanded before the generated decls
/// exist, so a same-module consumer fails with "unbound variable
/// `spec_command`" (motes/monadup/src/command.mo documents the same shape).
/// And `main.mo` stays free of macro/attribute syntax: it is the entry point
/// the self-hosted parse/scope/typecheck suites re-parse.
///
/// Field types are the derive's supported set: `Bool` (a flag), `String`,
/// `I64`, `Option String`, `Option I64`, `List String`. `Path` is deliberately
/// not used here -- dispatch converts the validated strings at the point
/// where a path is required.
use clap::args {*}

#[derive Cli]
pub type Command {
    /// Compile a `.mo` source file, or a mote directory, to a native binary.
    build
        (#[pos {help := "a .mo source file or a mote directory"}] file : Option String)
        (#[pos {help := "output name (legacy positional form of --output)"}] name : Option String)
        (#[arg {short := "v", help := "print each module as it loads and one line per stage"}] verbose : Bool)
        (#[arg {short := "g", help := "emit DWARF debug info"}] debug : Bool)
        (#[arg {short := "", help := "build without debug info"}] release : Bool)
        (#[arg {short := "", help := "compile for real, reading and writing no store entry"}] no_cache : Bool)
        (#[arg {short := "", help := "recompile kernels instead of reusing cached objects"}] no_kernel_cache : Bool)
        (#[arg {short := "", help := "fail when a dependency's pin no longer matches mote.lock"}] locked : Bool)
        (#[opt {value_name := "DIR", help := "where the store lives"}] target_dir : Option String)
        (#[opt {short := "", value_name := "NAME", help := "pick one [[bin]] target"}] bin : Option String)
        (#[opt {short := "", value_name := "TRIPLE", help := "build for another target"}] target : Option String)
        (#[opt {short := "", value_name := "KIND", help := "produce a `cdylib` instead of a program"}]
            crate_type : Option String)
        (#[opt {short := "", value_name := "CHIP", help := "compile GPU-ready kernels for an NVIDIA chip (e.g. sm_75); same as MONAD_GPU_CHIP"}] gpu_chip : Option String)
        (#[arg {short := "", help := "accepted and ignored: build never uses the network"}] offline : Bool)
        (#[opt {short := "o", value_name := "NAME", help := "output name"}] output : Option String),
    /// Build a release binary and install it atomically under `$MONAD_HOME/bin`.
    install
        (#[pos {help := "a .mo source file or a mote directory"}] file : Option String)
        (#[opt {short := "o", value_name := "NAME", help := "installed name (required for a source file)"}] output : Option String)
        (#[opt {short := "", value_name := "NAME", help := "pick one [[bin]] target"}] bin : Option String)
        (#[arg {short := "v", help := "print each module as it loads"}] verbose : Bool)
        (#[arg {short := "", help := "compile for real, reading and writing no store entry"}] no_cache : Bool)
        (#[opt {short := "", value_name := "TRIPLE", help := "build for another target"}] target : Option String),
    /// Compile and execute a source file; everything after `--` is its argv.
    run
        (#[pos {help := "a .mo source file or a mote directory"}] file : String)
        (#[pos {help := "the program's own arguments (put flag-like ones after `--`)"}] args : List String)
        (#[arg {short := "v", help := "print each module as it loads"}] verbose : Bool)
        (#[arg {short := "g", help := "emit DWARF debug info"}] debug : Bool)
        (#[arg {short := "", help := "build without debug info"}] release : Bool),
    /// Build and run a named `[[script]]` from the nearest manifest.
    script
        (#[pos {help := "script name (use --list to see them)"}] name : Option String)
        (#[pos {help := "the program's own arguments (put flag-like ones after `--`)"}] args : List String)
        (#[arg {short := "v", help := "print each module as it loads"}] verbose : Bool)
        (#[arg {short := "g", help := "emit DWARF debug info"}] debug : Bool)
        (#[arg {short := "", help := "build without debug info"}] release : Bool)
        (#[arg {short := "", help := "compile for real, reading and writing no store entry"}] no_cache : Bool)
        (#[arg {short := "w", help := "search every mote in the enclosing workspace"}] workspace : Bool)
        (#[arg {short := "", help := "rebuild and rerun whenever a file in the script's tree changes"}] watch : Bool)
        (#[arg {short := "", help := "list scripts instead of running one"}] list : Bool)
        (#[opt {value_name := "DIR", help := "where the store lives"}] target_dir : Option String)
        (#[opt {short := "", value_name := "NAME", help := "use this mote's closure (default: the script's manifest)"}] mote : Option String),
    /// Generate or fetch a declared `[[asset]]`, addressed by its inputs.
    ///
    /// An asset is content the toolchain produces or fetches rather than
    /// compiles -- the web profile's generated JavaScript, a pinned font.
    /// Its key is a hash of its INPUTS (or of its pinned content), so a
    /// second build of unchanged inputs is a store hit that runs nothing.
    asset
        (#[pos {help := "asset name (omit to list them)"}] name : Option String)
        (#[arg {help := "list the declared assets instead of building one"}] list : Bool)
        (#[arg {help := "print the key and outputs, writing nothing"}] dry_run : Bool)
        (#[arg {help := "run the generator even on a store hit"}] force : Bool)
        (#[arg {help := "verify each present entry instead of building"}] verify : Bool)
        (#[opt {value_name := "DIR", help := "where the store lives"}] target_dir : Option String)
        (#[opt {value_name := "NAME", help := "read this mote's manifest"}] mote : Option String),
    /// Evaluate a source file with the built-in interpreter (pure programs).
    eval
        (#[pos {help := "a .mo source file"}] file : String)
        (#[arg {short := "v", help := "print each module as it loads"}] verbose : Bool),
    /// Interactive read-eval-print loop on stdin/stdout.
    repl,
    /// Parse and pretty-print a source file.
    pretty (#[pos {help := "a .mo source file"}] file : String),
    /// Format source files in place, or verify them with --check.
    fmt
        (#[pos {help := "files or directories; omitted means the current mote"}] files : List String)
        (#[arg {short := "", help := "exit 1 if any file would change"}] check : Bool)
        (#[arg {short := "", help := "print a diff instead of writing"}] diff : Bool)
        (#[arg {short := "", help := "read stdin, write stdout"}] stdin : Bool)
        (#[arg {short := "w", help := "format every mote in the enclosing workspace"}] workspace : Bool)
        (#[arg {short := "v", help := "print each changed file"}] verbose : Bool),
    /// Report style and hygiene findings in source files.
    /// Gated by the `linter` feature: without it the arm says so.
    lint
        (#[pos {help := "files or directories; omitted means the current mote"}] files : List String)
        (#[arg {short := "w", help := "lint every mote in the enclosing workspace"}] workspace : Bool)
        (#[arg {short := "q", help := "report nothing; the exit code is the answer"}] quiet : Bool)
        (#[opt {short := "", value_name := "RULE", help := "promote a rule to an error (repeatable, comma-separated)"}] deny : Option String)
        (#[opt {short := "", value_name := "RULE", help := "silence a rule (repeatable, comma-separated)"}] allow : Option String)
        (#[arg {short := "", help := "print the rule registry and exit"}] list_rules : Bool)
        (#[arg {short := "v", help := "print each file as it is linted"}] verbose : Bool),
    /// Parse and typecheck source files, with no execution.
    check
        (#[pos {help := "files or directories; omitted means the current mote"}] files : List String)
        (#[arg {short := "v", help := "print a per-declaration progress trace"}] verbose : Bool)
        (#[arg {short := "w", help := "check every mote in the enclosing workspace"}] workspace : Bool)
        (#[arg {short := "", help := "skip the check cache"}] no_cache : Bool)
        (#[arg {short := "", help := "fail when a dependency's pin no longer matches mote.lock"}] locked : Bool)
        (#[opt {short := "", value_name := "DIR", help := "where the check cache lives"}] target_dir : Option String)
        (#[arg {short := "", help := "accepted and ignored: check never uses the network"}] offline : Bool),
    /// Compile and run each file's own `#[test]` defs.
    test
        (#[pos {help := "files or directories; omitted means the current mote"}] files : List String)
        (#[arg {short := "v", help := "print per-file timing and cache statistics"}] verbose : Bool)
        (#[arg {short := "w", help := "test every mote in the enclosing workspace"}] workspace : Bool)
        (#[arg {short := "", help := "fail when a dependency's pin no longer matches mote.lock"}] locked : Bool)
        (#[arg {short := "", help := "skip the test cache"}] no_cache : Bool)
        (#[opt {short := "", value_name := "DIR", help := "where the test cache lives"}] target_dir : Option String)
        (#[opt {short := "j", value_name := "N", help := "files in flight (default 4; 1 is serial)"}] jobs : Option I64)
        (#[arg {short := "", help := "accepted and ignored: test never uses the network"}] offline : Bool),
    /// Remove build output, keeping the store.
    clean
        (#[arg {short := "", help := "remove the target directory itself, store included"}] all : Bool)
        (#[opt {short := "", value_name := "DIR", help := "the target directory to clean"}] target_dir : Option String),
    /// Remove store entries the named files cannot reach.
    gc
        (#[pos {help := "files or directories; omitted means the current mote"}] files : List String)
        (#[arg {short := "w", help := "consider every mote in the enclosing workspace"}] workspace : Bool)
        (#[arg {short := "", help := "remove the entries (dry run by default)"}] apply : Bool)
        (#[opt {short := "", value_name := "DIR", help := "where the store lives"}] target_dir : Option String),
    /// List the store, or check its entries.
    store
        (#[pos {help := "ls or verify"}] sub : String)
        (#[opt {short := "", value_name := "DIR", help := "where the store lives"}] target_dir : Option String),
    /// Resolve git dependencies into the cache and write `mote.lock`.
    fetch
        (#[pos {help := "the mote directory (default: .)"}] dir : Option String)
        (#[arg {short := "", help := "use only what is already cached"}] offline : Bool),
    /// Re-resolve every git pin, then write `mote.lock`.
    update
        (#[pos {help := "the mote directory (default: .)"}] dir : Option String)
        (#[arg {short := "", help := "use only what is already cached"}] offline : Bool),
    /// Generate an API reference for the named motes from their sources.
    doc
        (#[pos {help := "mote directories to document (default: the enclosing mote)"}] motes : List String)
        (#[opt {short := "o", value_name := "DIR", help := "the output root (default: target/docs)"}] output : Option String)
        (#[arg {short := "", help := "include package-private declarations too"}] include_private : Bool),
    /// List each `#[kernel]`: its MLIR signature, C ABI, and whether it compiles as one.
    kernels
        (#[pos {help := "a .mo source file or a mote directory"}] file : String)
        (#[arg {short := "v", help := "print each module as it loads"}] verbose : Bool)
        (#[opt {short := "", value_name := "DIR", help := "write <stem>.probe.mlir per ready kernel"}] probe_dir : Option String)
        (#[opt {short := "", value_name := "DIR", help := "write <stem>.gpu.mlir per kernel"}] gpu_dir : Option String),
    /// Read, render or check a compiled artifact's `monad_contract_v1`.
    ///
    /// The artifact form `dlopen`s the `.so` and calls its entry point, so this
    /// answers "what does this build actually export" rather than "what does the
    /// source say it should" -- the two can differ and only the first is what a
    /// loader will compare against.
    contract
        (#[pos {help := "a contract file, or a .so to read the contract out of"}] path : String)
        (#[arg {short := "", help := "expect a .so; refuse a path that is not one"}] artifact : Bool)
        (#[opt {short := "", value_name := "FILE", help := "compare against this contract and exit 1 on a mismatch"}] expect : Option String)
        (#[arg {short := "", help := "print the parsed fields rather than the canonical text"}] explain : Bool),
    /// List the triples `--target` accepts and what this llc can build for.
    print_targets,
    /// Speak the Language Server Protocol on stdin/stdout.
    lsp,
    /// Print the git commit this binary was built from.
    version,
    /// Print usage.
    help,
}
