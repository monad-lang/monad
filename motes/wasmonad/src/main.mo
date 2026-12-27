/// `wasmonad (run|validate) FILE [--fuel N] [--invoke NAME]`.
///
/// Exit codes: 0 success, 1 usage, 2 decode error, 3 validation error,
/// 4 link error, 5 trap, 6 out of fuel. That table is the runner's contract
/// for a shell script and for CI.
use std::list {}
use std::io {IO.read_file_bytes, IO.write_stdout, IO.write_stderr}
use std::path {Path}

use lib::error {WvDecodeError, WvValidateError, WvLinkError, WvTrap}
use lib::module {wv_decode_module}
use lib::validate {wv_validate_module}
use lib::store {WvInstance, wv_instantiate}
use lib::host {WvHostConfig, WvHostModel, WvHostModel.stdout_bytes}
use lib::exec {WvRunResult, WvRunError, wv_run_export, wv_run_entry}
use lib::types {WvVal, WvModule}

def wv_usage : IO I64 := do {
    IO.write_stderr
        "usage: wasmonad (run|validate) FILE [--fuel N] [--invoke NAME]\n";
    return 1i64
}

def wv_emit_bytes (bytes : List U8) : IO Unit :=
    IO.write_stdout (String.from_list bytes)

def wv_emit_str (s : String) : IO Unit :=
    IO.write_stderr (String.concat s "\n")

/// The CLI options, parsed in one pass so the argument list is walked once.
struct WvCmdArgs {
    fuel : I64,
    stats : Bool,
    invoke : Option String,
}

def wv_parse_args (args : List String) : WvCmdArgs :=
    wv_parse_args_go args 100000000i64 false Option.none false false

def wv_parse_args_go (args : List String) (fuel : I64) (stats : Bool) (invoke : Option String)
    (fuel_done : Bool) (invoke_done : Bool) : WvCmdArgs :=
    match args {
        List.empty => { fuel := fuel, stats := stats, invoke := invoke },
        List.cons a rest =>
            if String.beq a "--stats" then
                wv_parse_args_go rest fuel true invoke fuel_done invoke_done
            else if Bool.and (String.beq a "--fuel") (Bool.not fuel_done) then
                match rest {
                    List.cons v r2 => wv_parse_args_go r2 (wv_parse_i64 v) stats invoke true invoke_done,
                    List.empty => { fuel := fuel, stats := stats, invoke := invoke },
                }
            else if Bool.and (String.beq a "--invoke") (Bool.not invoke_done) then
                match rest {
                    List.cons v r2 => wv_parse_args_go r2 fuel stats (Option.some v) fuel_done true,
                    List.empty => { fuel := fuel, stats := stats, invoke := Option.none },
                }
            else wv_parse_args_go rest fuel stats invoke fuel_done invoke_done,
    }

/// A small decimal parser: the CLI takes `--fuel N` and nothing richer.
def wv_parse_i64 (s : String) : I64 :=
    wv_parse_i64_go (String.to_list s) 0i64 0i64

def wv_parse_i64_go (bytes : List U8) (i : I64) (acc : I64) : I64 :=
    match bytes {
        List.empty => acc,
        List.cons b rest =>
            wv_parse_i64_go rest (I64.add i 1i64)
                (I64.add (I64.mul acc 10i64) (I64.sub (U8.to_i64 b) 48i64)),
    }

def wv_wasi_config (argv : List String) : WvHostConfig :=
    WvHostConfig.wv_host_wasi argv List.empty 12345i64

pub def wv_run_file (cmd : String) (path : String) (extra : List String) : IO I64 :=
    match Path.of path {
        Result.err _ => do {
            wv_emit_str (String.concat "wasmonad: invalid path " path);
            return 2i64
        },
        Result.ok p => wv_run_bytes cmd path extra p,
    }

def wv_run_bytes (cmd : String) (path : String) (extra : List String) (p : Path)
    : IO I64 := do {
    let res <- IO.read_file_bytes p;
    match res {
        Result.err _ => do {
            wv_emit_str (String.concat "wasmonad: cannot read " path);
            return 2i64
        },
        Result.ok bytes =>
            match wv_decode_module bytes {
                Result.err e => do {
                    wv_emit_str (WvDecodeError.render e);
                    return 2i64
                },
                Result.ok m0 =>
                    let m : WvModule := m0 in
                    match wv_validate_module m {
                        Result.err e => do {
                            wv_emit_str (WvValidateError.text e);
                            return 3i64
                        },
                        Result.ok _ =>
                            if String.beq cmd "validate" then do {
                                wv_emit_str (String.concat "ok: " path);
                                return 0i64
                            }
                            else do {
                                let inst_res <- IO.pure (wv_instantiate (wv_wasi_config [path]) m);
                                match inst_res {
                                    Result.err e => do {
                                        wv_emit_str (WvLinkError.text e);
                                        return 4i64
                                    },
                                    Result.ok inst => wv_run_instance inst extra
                                }
                            }
                    }
            }
    }
}

def wv_run_instance (inst : WvInstance) (extra : List String) : IO I64 :=
    match wv_parse_args extra {
        { fuel, stats, invoke } =>
            match invoke {
                Option.some name =>
                    wv_report (wv_run_export inst name List.empty fuel) fuel stats,
                Option.none => wv_report (wv_run_entry inst fuel) fuel stats,
            },
    }

def wv_report (r : Result WvRunError WvRunResult) (budget : I64) (stats : Bool) : IO I64 :=
    match r {
        Result.err e => wv_report_error e,
        Result.ok result => wv_report_ok result budget stats,
    }

def wv_report_error (e : WvRunError) : IO I64 :=
    match e {
        WvRunError.wv_run_trap t => do {
            wv_emit_str (WvTrap.text t);
            return 5i64
        },
        WvRunError.wv_run_fuel => do {
            wv_emit_str "out of fuel";
            return 6i64
        },
        WvRunError.wv_run_no_export name => do {
            wv_emit_str (String.concat "no export named " name);
            return 1i64
        },
    }

def wv_first_i64 (values : List WvVal) : Option I64 :=
    match values {
        List.empty => Option.none,
        List.cons v _ =>
            match v {
                WvVal.wv_val_i32 x => Option.some x,
                WvVal.wv_val_i64 x => Option.some x,
                _ => Option.none,
            },
    }

def wv_report_ok (result : WvRunResult) (budget : I64) (stats : Bool) : IO I64 :=
    match result {
        { values, exit_code, host, fuel_left } =>
            let steps : I64 := I64.sub budget fuel_left in
            let report_stats : IO Unit :=
                if stats
                then wv_emit_str (String.concat "steps: " (I64.to_string steps))
                else IO.pure Unit.unit in
            match exit_code {
                Option.some code => do {
                    wv_emit_bytes (WvHostModel.stdout_bytes host);
                    report_stats;
                    return code
                },
                Option.none =>
                    match wv_first_i64 values {
                        Option.some v => do {
                            wv_emit_bytes (WvHostModel.stdout_bytes host);
                            wv_emit_str (I64.to_string v);
                            report_stats;
                            return 0i64
                        },
                        Option.none => do {
                            wv_emit_bytes (WvHostModel.stdout_bytes host);
                            report_stats;
                            return 0i64
                        },
                    },
            },
    }

pub def main (args : List String) : IO I64 :=
    // `args` excludes argv[0] (`monad_build_args(argc - 1, argv + 1)`).
    match args {
        List.cons cmd rest =>
            match rest {
                List.cons path extra => wv_run_file cmd path extra,
                List.empty => wv_usage,
            },
        List.empty => wv_usage,
    }
