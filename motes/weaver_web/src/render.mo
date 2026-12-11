/// The seam between the plan repo and the HTTP surface: every function here
/// answers a STRING (a rendered page) or an enum, never a plan-file type.
///
/// WHY THIS MODULE EXISTS: `main.mo` is the HTTP surface -- the routes, the
/// port, the startup ladder -- and everything the board knows about plans
/// lives behind this seam. That keeps one module owning "plan repo -> page",
/// and the binary owning "page -> response".
///
/// The dependency direction is `main` -> `render` -> {`board`, `pages`}, so
/// exactly one module knows both a plan repo and a page.
use init::string {}
use weaver_web::board {Board.listing, Board.repo_root, Board.page_by_key, WebBoardRow}
use weaver_web::pages {index_page, plan_page, not_found_page}

/// The sentence a run with no configured repo answers with. One definition,
/// used by both the index and the plan route, so the two cannot drift.
pub def Render.no_repo_text : String :=
    "weaver_web: no plan repo. Set WEAVER_PLAN_REPO, or put plans in ~/.weaver/plans.\n"

/// The index page, or `Err reason` when there is no repo.
pub def Render.index (_ : Unit) : IO (Result String String) := do {
    let rows <- Board.listing unit;
    match rows {
        Option.none => IO.pure (Result.err Render.no_repo_text),
        Option.some rs => do {
            let root <- Board.repo_root;
            let label : String := match root {
                Option.none => Render.no_repo_text,
                Option.some r => r,
            };
            IO.pure (Result.ok (index_page label rs))
        },
    }
}

/// Why a plan page could not be produced. The two cases answer different HTTP
/// statuses, so they are not collapsed into one `Option`.
pub type RenderMiss {
    /// No plan repo is configured at all -- the operator's problem (400).
    no_repo,
    /// The repo is fine; there is no plan with that basename (404).
    no_such_plan
}

/// The plan page for `key`: its rendered HTML, or why there is none.
///
/// `Board.page` answers `Option`, so a missing repo and a missing plan look
/// alike from here; `Board.repo_root` is what tells them apart, and the two
/// answer different HTTP statuses (400 vs 404).
pub def Render.plan (key : String) : IO (Result RenderMiss String) := do {
    let page <- Board.page_by_key key;
    match page {
        Option.none => do {
            let root <- Board.repo_root;
            match root {
                Option.none => IO.pure (Result.err RenderMiss.no_repo),
                Option.some _ => IO.pure (Result.err RenderMiss.no_such_plan),
            }
        },
        Option.some p => IO.pure (Result.ok (plan_page p)),
    }
}

/// The 404 body for a name the repo does not have.
pub def Render.miss_page (key : String) : String :=
    not_found_page (String.concat "No plan named " key)

/// The repo root, for the startup banner: the path, or the label saying there
/// is none.
pub def Render.repo_label (_ : Unit) : IO String := do {
    let root <- Board.repo_root;
    match root {
        Option.none => IO.pure "(no plan repo configured)",
        Option.some r => IO.pure r,
    }
}
