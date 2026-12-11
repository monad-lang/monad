/// The board: the plan repo, read.
///
/// W1 is READ-ONLY. This module is the whole read model -- it resolves the
/// plan repo the same way weaver does, lists it through `PlanRepo.list_all`,
/// and renders one plan -- and it contains no write path at all, not even a
/// disabled one. The web plan's section 1 makes the SERVER the single writer
/// from W2 on; until that queue exists, the absence of writes here is the
/// guarantee, so a later phase adds `board` writes deliberately rather than
/// discovering them.
///
/// WHY IT RESOLVES THE REPO ITSELF: a plan repo is `WEAVER_PLAN_REPO` ->
/// the `[plans] repo` setting -> `~/.weaver/plans`, and weaver's
/// `PlanRepo.resolve` takes the three inputs rather than reading them. Doing
/// the env read here keeps `weaver_web` free of the settings loader (which is
/// trust-gated, and W1 has no trust prompt): the board shows the repo the
/// OPERATOR configured, and a project-level `.weaver/config.toml` is not read
/// at all in W1. That is a deliberate limitation, recorded in the plan.
///
/// PLAN PATHS: a listed plan is rendered by its BASENAME inside the repo, not
/// by its filesystem path, so a request can never name a path outside the
/// repo. `Board.find` resolves a basename by searching the listing, which is
/// also why a traversing name (`../../etc/passwd`) simply does not match.
use init::string {}
use init::shared {Shared}
use std::list {List.filter}
use std::path {Path, Path.of, Path.to_string, Path.file_name}
use std::io {IO.get_env}
use weaver::plan_file {
    PlanRepo, PlanSettings, PlanDoc, PlanMeta, PlanEntry, PlanFile.parse,
    PlanFile.read, PlanFile.split_changelog,
    PlanRepo.resolve, PlanRepo.list_all,
}

// ── resolving the repo ──────────────────────────────────────────────────

/// The resolved repo's root directory, or the label a page shows when there is
/// no repo. A `String` on purpose: the callers that only need the path must not
/// have to hold a `Shared PlanRepo` and clone a field out of it (the affine
/// rule forbids returning that view).
pub def Board.repo_root : IO (Option String) := do {
    let repo <- Board.resolve;
    match repo {
        Option.none => IO.pure Option.none,
        Option.some r => IO.pure (Option.some r.root),
    }
}

/// The plan repo as weaver resolves it, minus the project level: env, then
/// HOME's default root. `PlanRepo.resolve` wants the `[plans]` settings, and
/// W1 passes the empty ones, so the board's repo is the SHARED one rather
/// than a project's subdirectory.
///
/// `project = Option.none` for the same reason: no project level means no
/// per-project `dir`, which is what makes the listing "every plan in the
/// repo" (the plan's W1 gate) rather than "this checkout's plans".
pub def Board.resolve : IO (Option PlanRepo) := do {
    let env <- IO.get_env "WEAVER_PLAN_REPO";
    let home <- IO.get_env "HOME";
    IO.pure (PlanRepo.resolve env home PlanSettings.empty Option.none)
}

/// Every plan in the repo, newest first (the order `PlanRepo.list_all`
/// answers). An absent repo is an empty list, not an error: a board with no
/// plans is a valid board, and the page says so.
pub def Board.plans (r : PlanRepo) : IO (List PlanEntry) :=
    PlanRepo.list_all r

/// The last segment of a plan's path string. `PlanEntry.path` is a `String`,
/// so this goes through the CHECKED constructor (`Path.of`); `Path.path` is
/// reserved for `std/src/path.mo` itself, and a raw path-constructor call
/// elsewhere is a style-ratchet regression.
pub def basename_of (path : String) : String :=
    match Path.of path {
        Result.ok p => Path.file_name p,
        Result.err _ => path,
    }

// ── rendering one plan ──────────────────────────────────────────────────

/// A plan's basename (`2026-11-09-weaver-coordinated-agents.md`).
pub def Board.key (e : PlanEntry) : String :=
    match e { { path, .. } => basename_of path }

/// The title a listing row shows: the parsed title, or the basename when the
/// file had no frontmatter (a hand-written plan still gets a row).
///
/// Destructured ONCE (`{ path, doc, .. }`) rather than field-by-field: a
/// struct is affine here, so `e.path` and then `e.doc` is two uses of one
/// value, and `Shared.get` would hand back a borrowed view that may not be
/// stored. One pattern binds each field as its own owned value.
pub def Board.title (e : PlanEntry) : String :=
    match e {
        { path, doc, .. } =>
            let k : String := basename_of path in
            title_of k doc,
    }

/// The status a listing row shows; "unreadable" for a file that would not
/// parse, which is a real state (`PlanEntry.doc` is `Option`).
pub def Board.status (e : PlanEntry) : String :=
    match e { { doc, .. } => status_of doc }

/// The completion a listing row shows, as `"42"`, or `""` when the plan is
/// unreadable. A string because every other cell is one.
pub def Board.completion (e : PlanEntry) : String :=
    match e { { doc, .. } => completion_of doc }

/// The `updated` stamp a listing row shows.
pub def Board.updated (e : PlanEntry) : String :=
    match e { { doc, .. } => updated_of doc }

/// The one line that says what the plan is waiting for.
pub def Board.next_action (e : PlanEntry) : String :=
    match e { { doc, .. } => next_action_of doc }

/// A plan body split for display: the part before `## Changelog`, and the
/// changelog entries. The split is weaver's, so the board shows the same
/// boundary `/plans show` does.
pub struct BoardParts {
    body : String,
    changelog : String,
}

/// Two `Copy` fields -- see `WebBoardRow`'s instance for why these exist.
pub instance Copy BoardParts {
    def copy (p : BoardParts) : Pair BoardParts BoardParts := Pair.pair p p
}

pub def Board.parts (d : PlanDoc) : BoardParts :=
    match PlanFile.split_changelog d.body {
        Pair.pair body changelog =>
            let out : BoardParts := { body := body, changelog := changelog } in
            out,
    }

/// Find a listed plan by its basename. None for anything not in the listing,
/// which is what makes a traversing name harmless: it is not a basename of
/// any file the repo lists.
#[partial]
pub def Board.find_in (key : String) (es : List PlanEntry) : Option PlanEntry :=
    match es {
        List.empty => Option.none,
        List.cons e rest =>
            if String.beq (Board.key e) key then Option.some e else Board.find_in key rest,
    }

/// `Board.find_in` against the repo's current listing.
pub def Board.find (r : PlanRepo) (key : String) : IO (Option PlanEntry) := do {
    let es <- Board.plans r;
    IO.pure (Board.find_in key es)
}

/// A plan by basename with its body re-read from disk.
///
/// `list_all` already parses every file it lists, but a page wants the body
/// it will render, and re-reading is what makes the page agree with the file
/// on disk rather than with a listing taken a moment before. The entry's own
/// doc is the fallback when the re-read fails (a file removed between the
/// listing and the read).
pub def Board.load (r : PlanRepo) (key : String) : IO (Option PlanDoc) := do {
    let found <- Board.find r key;
    match found {
        Option.none => IO.pure Option.none,
        Option.some e => load_entry e,
    }
}

/// The second half of `Board.load`: `e` is destructured once, so `path` and
/// `doc` are each an owned value (`e.path` then `e.doc` would be two uses).
def load_entry (e : PlanEntry) : IO (Option PlanDoc) :=
    match e {
        { path, doc, .. } => do {
            let fresh <- PlanFile.read path;
            match fresh {
                Option.some d => IO.pure (Option.some d),
                Option.none => IO.pure doc,
            }
        },
    }

// ── the listing's shape ─────────────────────────────────────────────────

/// One row of the board, already flattened to strings so a view (and a JSON
/// encoder) agree on what a plan shows.
///
/// Named `WebBoardRow`, not `PlanRow`/`Board` alone: whole-program type-name
/// collisions are a recorded hazard, and this mote depends on the widest
/// closure in the tree (the web plan's "name-collision pre-check").
pub struct WebBoardRow {
    key : String,
    title : String,
    status : String,
    completion : String,
    updated : String,
    next_action : String,
}

/// A whole plan page's data: everything `main.mo` is allowed to know about a
/// plan, as `String`s and one `BoardParts`.
///
/// WHY THIS TYPE EXISTS: it is the boundary between the read model and the
/// HTTP surface. `main.mo` names no plan-file type, so a change to
/// `PlanDoc`/`PlanMeta` cannot ripple into the router, and the binary stays a
/// binary rather than a second view layer. `render.mo` is the one module on
/// both sides.
pub struct BoardPage {
    key : String,
    title : String,
    status : String,
    completion : String,
    updated : String,
    next_action : String,
    parts : BoardParts,
}

/// Every field is `Copy` (`String` is an immutable pointer), so sharing a row
/// is a bit-copy. A view reads a row's fields several times, and without this
/// instance the affine rule refuses the second read.
pub instance Copy WebBoardRow {
    def copy (r : WebBoardRow) : Pair WebBoardRow WebBoardRow := Pair.pair r r
}

/// Same reasoning as `WebBoardRow`'s instance.
pub instance Copy BoardPage {
    def copy (p : BoardPage) : Pair BoardPage BoardPage := Pair.pair p p
}

pub def Board.row (e : PlanEntry) : WebBoardRow :=
    match e {
        { path, doc, .. } =>
            let k : String := basename_of path in
            let title : String := title_of k doc in
            let status : String := status_of doc in
            let completion : String := completion_of doc in
            let updated : String := updated_of doc in
            let next_action : String := next_action_of doc in
            let out : WebBoardRow := {
                key := k,
                title := title,
                status := status,
                completion := completion,
                updated := updated,
                next_action := next_action,
            } in
            out,
    }

/// `Board.title` on an already-destructured entry: `k` is the basename.
pub def title_of (k : String) (doc : Option PlanDoc) : String :=
    match doc {
        Option.none => k,
        Option.some d =>
            let t : String := d.meta.title in
            if String.is_empty t then k else t,
    }

pub def status_of (doc : Option PlanDoc) : String :=
    match doc {
        Option.none => "unreadable",
        Option.some d => d.meta.status,
    }

pub def completion_of (doc : Option PlanDoc) : String :=
    match doc {
        Option.none => "",
        Option.some d => I64.to_string d.meta.completion,
    }

pub def updated_of (doc : Option PlanDoc) : String :=
    match doc {
        Option.none => "",
        Option.some d => d.meta.updated,
    }

pub def next_action_of (doc : Option PlanDoc) : String :=
    match doc {
        Option.none => "",
        Option.some d => d.meta.next_action,
    }

#[partial]
def rows_of (es : List PlanEntry) (acc : List WebBoardRow) : List WebBoardRow :=
    match es {
        List.empty => List.reverse acc,
        List.cons e rest => rows_of rest (List.cons (Board.row e) acc),
    }

/// Every row, in the listing's order.
pub def Board.rows (es : List PlanEntry) : List WebBoardRow :=
    rows_of es List.empty

/// The listing plus its repo root, or none when no repo is configured.
///
/// The root is a plain `String` so no caller has to hold a `Shared PlanRepo`:
/// reading a field through `Shared.get` yields a view the affine rule forbids
/// returning, and a `Shared PlanRepo` local in a `do` block after a `let` of the
/// same shape trips the parser (`expected '('`). Taking the root from
/// `Board.repo_root` and the rows from `Board.listing` keeps both off that path.
pub def Board.listing (_ : Unit) : IO (Option (List WebBoardRow)) := do {
    let repo <- Board.resolve;
    match repo {
        Option.none => IO.pure Option.none,
        Option.some r => do {
            let entries <- Board.plans r;
            IO.pure (Option.some (Board.rows entries))
        },
    }
}
/// The plan the `/plans/:key` route serves must be found BEFORE it is loaded:
/// `Board.load` re-reads by key, and the key is already the listing's
/// basename. `Board.find` is that check.
pub def Board.has (r : PlanRepo) (key : String) : IO Bool := do {
    let found <- Board.find r key;
    match found {
        Option.none => IO.pure false,
        Option.some _ => IO.pure true,
    }
}

/// One plan, as the binary sees it: `BoardPage` or nothing.
pub def Board.page (r : PlanRepo) (key : String) : IO (Option BoardPage) := do {
    let loaded <- Board.load r key;
    match loaded {
        Option.none => IO.pure Option.none,
        Option.some d => IO.pure (Option.some (page_of key d)),
    }
}

/// One plan by basename, resolving the repo itself: `Board.page` without the
/// caller having to hold a `PlanRepo`.
pub def Board.page_by_key (key : String) : IO (Option BoardPage) := do {
    let repo <- Board.resolve;
    match repo {
        Option.none => IO.pure Option.none,
        Option.some r => Board.page r key,
    }
}

/// `PlanDoc` -> `BoardPage`. Split out so the destructuring (and the affine
/// rule's accounting) happen in one place.
pub def page_of (key : String) (d : PlanDoc) : BoardPage :=
    match d {
        { meta, body } =>
            let split : Pair String String := PlanFile.split_changelog body in
            let parts : BoardParts := match split {
                Pair.pair b c => { body := b, changelog := c },
            } in
            let t : String := meta.title in
            let title : String := if String.is_empty t then key else t in
            let out : BoardPage := {
                key := key,
                title := title,
                status := meta.status,
                completion := I64.to_string meta.completion,
                updated := meta.updated,
                next_action := meta.next_action,
                parts := parts,
            } in
            out,
    }

/// The statuses a board can filter on, plus "" for all.
pub def Board.filter_all : String := ""

/// Rows whose status equals `status`, or every row when `status` is empty.
/// A filter rather than a query language: W1 has no search box.
pub def Board.filter_status (status : String) (rows : List WebBoardRow) : List WebBoardRow :=
    if String.is_empty status
    then rows
    else List.filter (fn (r : WebBoardRow) => String.beq r.status status) rows
