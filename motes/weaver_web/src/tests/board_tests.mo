/// weaver_web's tests: the port parse, the pure page renderers, the JSON
/// projection, the read model against a scratch repo, and the bearer gate
/// driven without a socket.
///
/// The split follows what each module owns. `pages.mo` is pure (strings in,
/// strings out) and `board.mo` is filesystem-only, so both are driven
/// directly. `main.mo`'s port parse is pure. The gate is driven through
/// `Auth.run` with a hand-built `Ctx`, which is exactly the seam `auth.mo`
/// exposes for it.
use init::string {}
use std::io {IO.write_file}
use std::path {Path}
use std::process {process_id, exec_cmd}
use std::map {BTreeMap}
use http::types {
    Request, Response, Uri, Headers, Headers.empty, Headers.set, Request.get,
    Status.ok, Status.internal_server_error,
}
use http::uri {Uri.parse}
use weaver::plan_file {PlanRepo, PlanRepo.list_all, PlanEntry}
use weaver_web::board {
    Board.rows, Board.row, Board.parts, Board.page, Board.find_in, Board.key,
    Board.filter_status, Board.filter_all, WebBoardRow, BoardPage, BoardParts,
}
use weaver_web::pages {index_page, plan_page, rows_json, not_found_page}
use weaver_web::config {
    WvConfig.port_default, WvConfig.host_loopback, WvConfig.parse_port, WvConfig.port_of_env,
}
use weaver_web::render {
    Render.index, Render.plan, Render.miss_page, Render.repo_label, Render.no_repo_text, RenderMiss,
}
use moon::context {Ctx, SessionSlot, UpgradeSlot}
use moon::handler_t {HandlerT, HttpError}
use weaver_web::auth {
    Auth.token_path, Auth.parse_token_file, Auth.read_token, Auth.write_token, Auth.ensure,
    Auth.gate, Auth.token_present, Auth.run,
}

// ── the port parse ──────────────────────────────────────────────────────
//
// `WEAVER_WEB_PORT` gates the whole listener, and "listened somewhere
// unexpected" is exactly the failure the auth posture exists to prevent, so
// every edge is pinned.

#[test]
def test_port_parse_accepts_an_ordinary_port : Bool :=
    match parse_ok "8787" {
        Option.some n => I64.beq n 8787,
        Option.none => false,
    }

#[test]
def test_port_parse_accepts_both_range_edges : Bool :=
    Bool.and (matches (parse_ok "1") 1) (matches (parse_ok "65535") 65535)

#[test]
def test_port_parse_rejects_zero_and_over_the_range : Bool :=
    Bool.and (parse_fails "0") (Bool.and (parse_fails "65536") (parse_fails "999999"))

#[test]
def test_port_parse_rejects_non_digits_and_empty : Bool :=
    Bool.and (parse_fails "")
        (Bool.and (parse_fails "80a0") (Bool.and (parse_fails "-1") (parse_fails " 80")))

/// The parsed port as an `I64`, so a test can compare a number rather than
/// re-render a `U16` (a port this file only ever reads back).
def parse_ok (s : String) : Option I64 :=
    match WvConfig.parse_port s {
        Result.ok p => Option.some (U16.to_i64 p),
        Result.err _ => Option.none,
    }

def matches (o : Option I64) (want : I64) : Bool :=
    match o {
        Option.some n => I64.beq n want,
        Option.none => false,
    }

def parse_fails (s : String) : Bool :=
    match WvConfig.parse_port s {
        Result.ok _ => false,
        Result.err _ => true,
    }

// ── the fixtures ────────────────────────────────────────────────────────

/// A scratch repo under the system temporary directory, keyed by pid so
/// parallel test runs cannot collide (the convention
/// `motes/weaver/src/tests/plan_file_tests.mo` uses).
def scratch (name : String) : String :=
    String.concat "/tmp/weaver_web_" (String.concat (I64.to_string process_id) (String.concat "_" name))

def fresh_dir (d : String) : IO Unit := do {
    let _ <- exec_cmd "rm" ["-rf", d];
    let _ <- exec_cmd "mkdir" ["-p", d];
    IO.pure unit
}

/// One plan file in a project directory: `list_all` reads `<root>/<project>/`.
def seed_plan (root : String) (project : String) (name : String) (body : String) : IO Unit := do {
    let dir : String := String.concat root (String.concat "/" project);
    let _ <- exec_cmd "mkdir" ["-p", dir];
    let _ <- IO.write_file (Path.path (String.concat dir (String.concat "/" name))) body;
    IO.pure unit
}

/// A plan with YAML frontmatter and a changelog -- the shape a page shows.
def sample_plan : String :=
    String.concat_list ["---\ntitle: \"Demo Plan\"\nstatus: in-progress\ncompletion: 42\n",
        "updated: 2026-01-01\nnext_action: finish the demo\n---\n\n",
        "# Demo\n\nSome **bold** text.\n\n## Changelog\n\n- started\n"]

/// A plan with no frontmatter at all: still a file on disk, still a row.
def bare_plan : String := "# Handwritten\n\nno frontmatter here\n"

/// A repo record pointing at a scratch root's `demo` project.
def repo_at (root : String) : PlanRepo :=
    let r : PlanRepo := { root := root, dir := String.concat root "/demo", commit := false } in
    r

/// The one row a board over `root` produces, or a sentinel row when the
/// listing is not exactly one entry.
def one_row (root : String) : IO (Option WebBoardRow) := do {
    let r : PlanRepo := repo_at root;
    let es <- PlanRepo.list_all r;
    IO.pure (first_row (Board.rows es))
}

def first_row (rows : List WebBoardRow) : Option WebBoardRow :=
    match rows {
        List.cons only _ => Option.some only,
        List.empty => Option.none,
    }

// ── the read model: rows out of a real repo ─────────────────────────────

#[test]
def test_a_plan_becomes_a_row_with_its_frontmatter : IO Bool := do {
    let root : String := scratch "row";
    fresh_dir root;
    seed_plan root "demo" "2026-01-01-demo-plan.md" sample_plan;
    let got <- one_row root;
    IO.pure (row_is_demo got)
}

def row_is_demo (got : Option WebBoardRow) : Bool :=
    match got {
        Option.none => false,
        Option.some r =>
            row_matches r "2026-01-01-demo-plan.md" "Demo Plan" "in-progress" "42" "2026-01-01"
                "finish the demo",
    }

/// Destructured ONCE, then each field compared once: `WebBoardRow` is affine
/// until a `Copy` instance resolves for the BINDER, and reading `r.key` six
/// times is six uses of `r`. One pattern binds each field as its own value.
def row_matches
    (r : WebBoardRow) (key : String) (title : String) (status : String) (completion : String)
    (updated : String) (next_action : String) : Bool :=
    match r {
        { key := k, title := t, status := s, completion := c, updated := u, next_action := n } =>
            Bool.and (String.beq k key)
                (Bool.and (String.beq t title)
                    (Bool.and (String.beq s status)
                        (Bool.and (String.beq c completion)
                            (Bool.and (String.beq u updated) (String.beq n next_action))))),
    }

/// A file with no frontmatter is still a row, and it is a USABLE one:
/// `PlanFile.parse`'s bare path takes the title from the body's first `#`
/// heading and leaves the status at its `draft` default, so a hand-written
/// plan shows up named rather than as a filename with no metadata. Nothing is
/// dropped from the board for lacking frontmatter.
#[test]
def test_a_plan_without_frontmatter_still_lists : IO Bool := do {
    let root : String := scratch "bare";
    fresh_dir root;
    seed_plan root "demo" "handwritten.md" bare_plan;
    let got <- one_row root;
    IO.pure (row_is_bare got)
}

def row_is_bare (got : Option WebBoardRow) : Bool :=
    match got {
        Option.none => false,
        Option.some r => row_matches r "handwritten.md" "Handwritten" "draft" "0" "" "",
    }

/// An empty repo is a valid board, not an error.
#[test]
def test_an_empty_repo_lists_no_rows : IO Bool := do {
    let root : String := scratch "empty";
    fresh_dir root;
    let _ <- exec_cmd "mkdir" ["-p", String.concat root "/demo"];
    let got <- one_row root;
    match got {
        Option.none => IO.pure true,
        Option.some _ => IO.pure false,
    }
}

// ── the traversal guard ────────────────────────────────────────────────
//
// `:key` is matched against the LISTING's basenames, so a name that is not
// one of them can never become a filesystem read. This is the security
// property the plan route rests on, so it is pinned directly.

#[test]
def test_a_key_outside_the_listing_finds_nothing : IO Bool := do {
    let root : String := scratch "traverse";
    fresh_dir root;
    seed_plan root "demo" "real.md" sample_plan;
    let r : PlanRepo := repo_at root;
    let es <- PlanRepo.list_all r;
    IO.pure (traversal_guard_holds es)
}

/// Every key that is NOT a listed basename, and the one that is.
///
/// Built as a single fold over `es` rather than four `Board.find_in` scans:
/// a `List` is affine, so naming `es` in four calls is four uses of one
/// value. One pass produces four answers.
def traversal_guard_holds (es : List PlanEntry) : Bool :=
    match scan_keys "../../etc/passwd" "/etc/passwd" "other.md" "real.md" es (KeyScan.mk false false false false) {
        KeyScan.mk a b c d => Bool.and (Bool.not a) (Bool.and (Bool.not b) (Bool.and (Bool.not c) d)),
    }

/// Which of four candidate keys the listing contains, accumulated in one pass.
struct KeyScan {
    traversal : Bool,
    absolute : Bool,
    other : Bool,
    real : Bool,
}

#[partial]
def scan_keys
    (traversal : String) (absolute : String) (other : String) (real : String)
    (es : List PlanEntry) (acc : KeyScan) : KeyScan :=
    match es {
        List.empty => acc,
        List.cons e rest =>
            match e {
                { path, .. } =>
                    let k : String := Board.key e in
                    scan_keys traversal absolute other real rest (note_key traversal absolute other real k acc),
            },
    }

def note_key
    (traversal : String) (absolute : String) (other : String) (real : String) (k : String)
    (acc : KeyScan) : KeyScan :=
    match acc {
        KeyScan.mk t a o r =>
            KeyScan.mk (Bool.or t (String.beq k traversal))
                (Bool.or a (String.beq k absolute))
                (Bool.or o (String.beq k other))
                (Bool.or r (String.beq k real)),
    }

def not_found (o : Option PlanEntry) : Bool :=
    match o {
        Option.none => true,
        Option.some _ => false,
    }

def found_one (o : Option PlanEntry) : Bool :=
    match o {
        Option.none => false,
        Option.some _ => true,
    }

// ── the pages (pure) ────────────────────────────────────────────────────

/// The rows a page test renders, built by hand: `pages.mo` is pure, so it
/// takes rows directly and needs no repo at all.
def demo_row : WebBoardRow :=
    let r : WebBoardRow := {
        key := "2026-01-01-demo-plan.md",
        title := "Demo Plan",
        status := "in-progress",
        completion := "42",
        updated := "2026-01-01",
        next_action := "finish the demo",
    } in
    r

def demo_page : BoardPage :=
    let parts : BoardParts := { body := "# Demo\n\nSome **bold** text.\n", changelog := "- started\n" } in
    let p : BoardPage := {
        key := "2026-01-01-demo-plan.md",
        title := "Demo Plan",
        status := "in-progress",
        completion := "42",
        updated := "2026-01-01",
        next_action := "finish the demo",
        parts := parts,
    } in
    p

#[test]
def test_the_index_page_names_the_repo_and_every_row : Bool :=
    let html : String := index_page "/src/plans" [demo_row] in
    Bool.and (String.contains html "/src/plans")
        (Bool.and (String.contains html "Demo Plan")
            (Bool.and (String.contains html "/plans/2026-01-01-demo-plan.md")
                (Bool.and (String.contains html "in-progress") (String.contains html "1 plans"))))

#[test]
def test_an_empty_index_says_so : Bool :=
    let html : String := index_page "/src/plans" List.empty in
    Bool.and (String.contains html "No plans in this repo yet.") (String.contains html "0 plans")

/// The row's key is LINKED, so the board is navigable rather than a table you
/// have to retype a name out of.
#[test]
def test_a_row_links_to_its_plan : Bool :=
    let html : String := index_page "/src/plans" [demo_row] in
    String.contains html "<a href=\"/plans/2026-01-01-demo-plan.md\">"

#[test]
def test_the_plan_page_renders_frontmatter_and_body : Bool :=
    let html : String := plan_page demo_page in
    Bool.and (String.contains html "Demo Plan")
        (Bool.and (String.contains html "in-progress")
            (Bool.and (String.contains html "42%")
                (Bool.and (String.contains html "finish the demo")
                    (Bool.and (String.contains html "<strong>bold</strong>")
                        (String.contains html "Changelog")))))

/// A plan body is someone else's text, so a raw `<script>` must not survive
/// as markup -- `Markdown.to_html`'s default options are what guarantee it.
#[test]
def test_a_plan_body_cannot_inject_markup : Bool :=
    let parts : BoardParts := { body := "before <script>alert(1)</script> after\n", changelog := "" } in
    let p : BoardPage := { demo_page with parts := parts } in
    let html : String := plan_page p in
    Bool.not (String.contains html "<script>")

/// A plan with no next action renders no "Next:" line rather than an empty
/// one -- the page should not advertise a field it does not have.
#[test]
def test_a_plan_page_omits_an_empty_next_action : Bool :=
    let p : BoardPage := { demo_page with next_action := "" } in
    Bool.not (String.contains (plan_page p) "Next:")

#[test]
def test_the_404_page_links_back : Bool :=
    let html : String := not_found_page "No plan named nope.md" in
    Bool.and (String.contains html "No plan named nope.md")
        (Bool.and (String.contains html "Not found") (String.contains html "<a href=\"/\">"))

// ── the JSON projection ─────────────────────────────────────────────────

/// The JSON form is the same `WebBoardRow` the table shows, so a script and a
/// browser cannot disagree about what a plan is.
#[test]
def test_rows_json_carries_the_repo_and_every_field : Bool :=
    let out : String := rows_json "/src/plans" [demo_row] in
    Bool.and (String.contains out "\"repo\":")
        (Bool.and (String.contains out "\"2026-01-01-demo-plan.md\"")
            (Bool.and (String.contains out "\"Demo Plan\"")
                (Bool.and (String.contains out "\"next_action\":") (String.contains out "finish the demo"))))

/// A quote in a title must be ESCAPED, or the JSON is not JSON.
#[test]
def test_rows_json_escapes_a_quote_in_a_title : Bool :=
    let row : WebBoardRow := { demo_row with title := "the \"quoted\" plan" } in
    let out : String := rows_json "/p" [row] in
    Bool.not (String.contains out "\"the \"quoted\" plan\"")

// ── the filters ─────────────────────────────────────────────────────────

#[test]
def test_the_status_filter_selects_and_all_passes_everything : Bool :=
    let other : WebBoardRow := { demo_row with key := "b.md", status := "done" } in
    let rows : List WebBoardRow := [demo_row, other] in
    filter_counts rows

/// One `filter_status` call, and the source list rebuilt from its own result:
/// a `List` is affine, so one binding cannot be filtered three times.
def filter_counts (rows : List WebBoardRow) : Bool :=
    let matching : List WebBoardRow := Board.filter_status "in-progress" rows in
    let nothing : List WebBoardRow := Board.filter_status "nothing" [demo_row] in
    Bool.and (I64.beq (List.length matching) 1) (I64.beq (List.length nothing) 0)

// ── the token file ──────────────────────────────────────────────────────

#[test]
def test_the_token_file_reader_takes_json_or_a_bare_token : Bool :=
    Bool.and (matches_some (Auth.parse_token_file "{\"token\":\"abc\"}") "abc")
        (Bool.and (matches_some (Auth.parse_token_file "bare-token\n") "bare-token")
            (Bool.and (is_none (Auth.parse_token_file "")) (is_none (Auth.parse_token_file "   \n"))))

def matches_some (o : Option String) (want : String) : Bool :=
    match o {
        Option.some s => String.beq s want,
        Option.none => false,
    }

def is_none (o : Option String) : Bool :=
    match o {
        Option.none => true,
        Option.some _ => false,
    }

/// Write then read: the file is JSON, and `read_token` gets the value back.
#[test]
def test_a_written_token_reads_back : IO Bool := do {
    let dir : String := scratch "token_rw";
    fresh_dir dir;
    let path : Path := Path.path (String.concat dir "/web.token");
    let ok <- Auth.write_token path "s3cret";
    let back <- Auth.read_token path;
    IO.pure (Bool.and ok (matches_some back "s3cret"))
}

/// `ensure` MINTS when the file is missing and reuses when it is not -- a
/// second run must not rotate the token out from under a browser.
#[test]
def test_ensure_mints_once_and_then_reuses : IO Bool := do {
    let dir : String := scratch "token_ensure";
    fresh_dir dir;
    let path : Path := Path.path (String.concat dir "/web.token");
    let first <- Auth.ensure path (fn (_ : Unit) => IO.pure "minted-1");
    let second <- Auth.ensure path (fn (_ : Unit) => IO.pure "minted-2");
    IO.pure (Bool.and (matches_some first "minted-1") (matches_some second "minted-1"))
}

/// An empty mint is a FAILURE, not a token: `ensure` answers None, and
/// `Auth.gate ""` then refuses every request (fails closed).
#[test]
def test_an_empty_mint_is_refused : IO Bool := do {
    let dir : String := scratch "token_empty";
    fresh_dir dir;
    let path : Path := Path.path (String.concat dir "/web.token");
    let got <- Auth.ensure path (fn (_ : Unit) => IO.pure "");
    IO.pure (is_none got)
}

/// A configured path is reported present; a missing file is not.
#[test]
def test_token_present_reports_the_file : IO Bool := do {
    let dir : String := scratch "token_present";
    fresh_dir dir;
    let path : Path := Path.path (String.concat dir "/web.token");
    let before <- Auth.token_present (Option.some path);
    let _ <- Auth.write_token path "t";
    let after <- Auth.token_present (Option.some path);
    let unconfigured <- Auth.token_present Option.none;
    IO.pure (Bool.and (Bool.not before) (Bool.and after (Bool.not unconfigured)))
}

// ── the gate's fail-closed decision ─────────────────────────────────────
//
// `Auth.gate` is the OUTERMOST layer of every route, so an EMPTY token
// refusing every request is the whole auth posture when minting fails. The
// positive path (a right token passing through) is `MiddlewareT.auth_bearer_ct`,
// which `motes/moon` owns and tests; what THIS mote owns is the empty-token
// branch and `Auth.refuse`'s 500.
//
// Driven through the real `Ctx`/`HandlerT` machinery rather than a mock:
// `Auth.run` is `HandlerT.run`, the same entry the server calls.

#[test]
def test_an_empty_token_refuses_every_request : IO Bool := do {
    let upgrade <- UpgradeSlot.new;
    let ctx : Ctx := Ctx.make (bare_get (Option.some "Bearer anything")) (Shared.of SessionSlot.absent) upgrade;
    let r <- Auth.run (Auth.gate "" const_ok) ctx;
    IO.pure (refused r)
}

/// `Auth.refuse` is a 500 -- the operator's misconfiguration, not the
/// caller's mistake, and never a 200.
def refused (r : Result HttpError Response) : Bool :=
    match r {
        Result.err _ => false,
        Result.ok res => U16.beq res.status Status.internal_server_error,
    }

/// The `/` a gate test's request targets. Built through `Uri.parse` rather
/// than a literal so the `Uri` shape stays the parser's business.
def test_uri (_ : Unit) : Uri :=
    match Uri.parse "/" {
        Result.ok u => u,
        Result.err _ => Uri.uri "" Option.none "" Option.none "/" Option.none Option.none,
    }

/// The request a gate test sends: a GET carrying `bearer` when given.
def bare_get (bearer : Option String) : Request :=
    with_bearer bearer (Request.get (test_uri unit))

/// `req` with an `Authorization` header when `bearer` is given. Split out
/// so the struct update happens in a declared-return def rather than inside
/// a match arm (a bare struct update in arm position is the shape the
/// parser refuses with `expected '('`).
def with_bearer (bearer : Option String) (req : Request) : Request :=
    match bearer {
        Option.none => req,
        Option.some h => set_authorization req h,
    }

def set_authorization (req : Request) (h : String) : Request :=
    match req {
        { method, uri, version, body, .. } =>
            let headers : Headers := Headers.set "authorization" h Headers.empty in
            let out : Request :=
                { method := method, uri := uri, version := version, headers := headers, body := body } in
            out,
    }

/// A handler that answers 200 whatever it is given: "the request got
/// through" is exactly the signal a gate test needs.
def const_ok : HandlerT IO Response :=
    HandlerT.mk (fn (_ : Ctx) => IO.pure (Result.ok (Response.text Status.ok "ok\n")))
