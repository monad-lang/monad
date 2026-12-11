// The weaver_web mote's library root -- bare `use weaver_web` resolves here.
//
// Re-exported BY NAME, no `{*}` globs (the `motes/json/src/lib.mo` convention).
//
// LAYERING: `board` and `pages` are the plan read model and its pure
// renderer, so both belong in the library. `render` and `main` are the HTTP
// face and deliberately stay out: a consumer of this mote wants the board,
// not a server, and `main` is a binary target rather than a library module.
//
// `auth` stays out for the same reason `main` does -- it is the binary's own
// token seam. It is not that importing `moon` and the `weaver` chain together
// breaks anything (it used to abort the checker with
// `meta_eval_invoke: ... ce_case_index_out_of_bounds 2`; that was a real
// lowering bug -- a qualified constructor spelled `Option.none` resolved to
// whatever inductive owned the lowest-sorting `none`, e.g. `SameSite` -- and
// it is fixed in `lang/src/lower_core_ir.mo`, with a regression test in
// `lang/src/tests/core_eval_lang_tests.mo`).

pub use lib::board {
    Board.resolve, Board.plans, Board.key, Board.title, Board.status,
    Board.completion, Board.updated, Board.next_action, BoardParts, Board.parts,
    Board.find_in, Board.find, Board.load, WebBoardRow, Board.row, Board.rows,
    Board.filter_all, Board.filter_status, Board.repo_root, Board.listing,
    Board.page, Board.page_by_key, BoardPage,
}
pub use lib::pages {
    index_page, plan_page, rows_json, not_found_page,
}
pub use lib::config {
    WvConfig.port_default, WvConfig.host_loopback, WvConfig.parse_port,
    WvConfig.port_of_env, WvConfig.digits_u16,
}
