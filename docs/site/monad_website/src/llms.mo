/// `/llms.txt`: the site in one plain-text file, for a reader that is a model.
///
/// The convention (llmstxt.org) is a markdown file at the site root: an `# H1`
/// name, a one-line blockquote summary, whatever notes help a reader decide
/// what this project is, and then `## Section` lists of links. A crawler
/// fetches this ONE file instead of guessing which of a site's pages matter.
///
/// It is a TEXT file, not a page: there is no document, no chrome and no links
/// to gate, so it does not go through acorn's `Built`/`Html.Node` write path at
/// all. `Llms.write` writes it beside the pages the build just produced, into
/// the output directory `Site.build_with` created.
///
/// The chapter list is READ from `<book_src>/SUMMARY.md`, never spelled out
/// here. That is the point of generating it: a hand-kept list goes stale the
/// first time a chapter is renamed, and this one cannot disagree with the book
/// about which chapters exist or what they are called. The links are absolute
/// (`base_url`-rooted) rather than page-relative because a consumer of this
/// file has no page context to resolve `../` against.

use std::io {IO.read_file, IO.write_file}
use std::list {List.intercalate}
use std::path {Path, Path.of, Path.to_string}
use acorn::config {SiteConfig}
use acorn::summary {NavEntry, Summary.parse}
use lib::site {site_description}

/// What each documented mote is, in one line -- the five motes the site
/// publishes a reference for (`Website.documented_motes`).
///
/// Keyed by name, not positional, so a mote added to that list still gets a
/// link here (see `mote_line`): the worst case is a line with no description,
/// never a description attached to the wrong mote.
def mote_blurbs : List (Pair String String) := [
    Pair.pair "init" "pure, portable core -- the prelude, the IO type, numbers, strings and lists",
    Pair.pair "std" "OS side effects -- files, processes, paths, maps and tests",
    Pair.pair "lang" "the compiler front end -- parser, typechecker, module loader",
    Pair.pair "cli" "the `monad` binary's command surface",
    Pair.pair "eval" "the shared evaluator behind `monad eval`, `monad repl` and /try",
]

/// The blurb for `mote`, or `""` when this file has not been taught one.
def blurb_for (mote : String) : String :=
    blurb_lookup mote_blurbs mote

def blurb_lookup (pairs : List (Pair String String)) (mote : String) : String :=
    match pairs {
        List.empty => "",
        List.cons p rest =>
            match p {
                Pair.pair name text =>
                    if String.beq name mote then text else blurb_lookup rest mote,
            },
    }

/// The prose between the summary and the link lists: what Monad is, how to
/// install it, and the caveat a reader must know before trusting any of it.
///
/// One bullet per fact rather than a paragraph each: this file is skimmed by a
/// model with a token budget, not read top to bottom.
def intro_lines : List String := [
    "",
    "Monad is in **alpha**: many features are unimplemented or unstable, and APIs",
    "change without notice. Every code block in the book is type-checked by CI.",
    "",
    "- The compiler is written in Monad and compiles itself (~64k lines in `lang/`); the Rust host in `rust/` bootstraps it.",
    "- Programs compile to native binaries through LLVM. There is also a wasm32 target,",
    "  and an in-browser interpreter at /try.",
    "- Source: https://tangled.org/monad-lang.org/monad (primary), with releases on",
    "  https://github.com/monad-lang/monad. License: Apache-2.0.",
    "- Install: `curl -fsSL https://monad-lang.org/install | bash`, then `monadup default`.",
    "- Commands: `check` `test` `build` `run` `eval` `repl` `fmt` `doc` `lsp` `script`.",
    "",
]

// --- Links -----------------------------------------------------------------

/// The site root as an absolute prefix, with exactly one trailing `/`.
///
/// `base_url` is `https://monad-lang.org` in the published config and `"/"` in
/// the tests (which assert on the text), so the one spelling of "root, then
/// the path" lives here rather than at every call site.
def absolute_root (base_url : String) : String :=
    if String.ends_with base_url "/" then base_url else String.concat base_url "/"

/// An absolute URL: the site root, then `path` under it.
def at_root (cfg : SiteConfig) (path : String) : String :=
    String.concat (absolute_root cfg.base_url) path

/// A chapter's absolute URL, at the same path the book build writes it to.
def chapter_url (cfg : SiteConfig) (stem : String) : String :=
    at_root cfg (String.concat cfg.book_dir (String.concat "/" (String.concat stem ".html")))

/// One chapter's line: `- [Title](https://.../docs/stem.html)`, indented by its
/// depth in the book so a nested chapter's parent stays visible in the text.
def chapter_line (cfg : SiteConfig) (title : String) (stem : String) (depth : I64) : String :=
    String.concat (String.repeat "  " depth)
        (String.concat "- ["
            (String.concat title
                (String.concat "](" (String.concat (chapter_url cfg stem) ")"))))

/// One sidebar entry's lines, in the order they appear in the book.
///
/// A part opens a `### ` sub-heading, blank-line separated on both sides so the
/// emitter never has to track whether a blank is already there. (`# Summary` is
/// dropped by `Summary.parse`, so every part here is a real one.) A chapter is
/// one bullet.
def entry_lines (cfg : SiteConfig) (e : NavEntry) : List String :=
    match e {
        NavEntry.part title => ["", String.concat "### " title, ""],
        NavEntry.chapter title stem depth => [chapter_line cfg title stem depth],
    }

/// Every entry's lines, in book order.
#[terminating]
def doc_lines (cfg : SiteConfig) (entries : List NavEntry) (acc : List String) : List String :=
    match entries {
        List.empty => List.reverse acc,
        List.cons e rest => doc_lines cfg rest (List.append (entry_lines cfg e) acc),
    }

// --- Sections --------------------------------------------------------------

/// One `## Section` heading over its bullet lines: blank line, heading, blank
/// line, bullets.
def section (title : String) (bullets : List String) : List String :=
    List.append ["", String.concat "## " title, ""] bullets

/// The hub page that links every mote's reference.
def hub_line (cfg : SiteConfig) (docs_base : String) : String :=
    String.concat "- [All motes]("
        (String.concat (at_root cfg (String.concat docs_base "index.html"))
            "): the generated reference index")

/// A mote's reference home, `<docs_base><mote>/index.html`.
def mote_url (cfg : SiteConfig) (docs_base : String) (mote : String) : String :=
    at_root cfg (String.concat docs_base (String.concat mote "/index.html"))

/// One mote's reference page, with its blurb when this file knows one.
def mote_line (cfg : SiteConfig) (docs_base : String) (mote : String) : String :=
    let mote_mark : String :=
        String.concat "["
            (String.concat mote
                (String.concat "](" (String.concat (mote_url cfg docs_base mote) ")"))) in
    let blurb : String := blurb_for mote in
    if String.is_empty blurb
    then String.concat "- " mote_mark
    else String.concat "- " (String.concat mote_mark (String.concat ": " blurb))

/// The API reference: the hub page, then one line per documented mote.
def api_lines (cfg : SiteConfig) (docs_base : String) (motes : List String) : List String :=
    section "API reference"
        (List.cons (hub_line cfg docs_base) (List.map (mote_line cfg docs_base) motes))

/// The pages that are neither the book nor the reference: the browser sandbox
/// and the project's community sites.
def optional_lines : List String :=
    section "Optional" [
        "- [Try Monad in the browser](https://monad-lang.org/try/): a scratchpad",
        "  evaluated by the self-hosted compiler compiled to WebAssembly. Pure",
        "  programs only, no IO.",
        "- [Blog](https://blog.monad-lang.org/) and",
        "  [Links](https://links.monad-lang.org): project news and a link index.",
        "- [Zulip](https://monad-lang.zulipchat.com/): the main forum. Also",
        "  [Reddit](https://www.reddit.com/r/monad_lang/) and",
        "  [Discord](https://discord.gg/b5ZJ67TE).",
    ]

/// The file's opening: the name, then the one-line summary as a blockquote.
def header_lines : List String := ["# Monad", "", String.concat "> " site_description, ""]

/// Every line of the file, in order.
///
/// The blocks below each carry their own blank lines (a `## Section` is
/// blank-separated from what precedes it, a part from the chapters around
/// it), which is what makes each one readable in isolation. Assembling them
/// therefore leaves doubled blanks where two adjacent blocks each end and
/// begin with one, so the whole list is squashed ONCE at the end:
/// `squash_blanks` collapses every run to a single blank. Consecutive chapter
/// bullets have no blank between them, and this cannot introduce one.
def render_lines
    (cfg : SiteConfig) (docs_base : String) (motes : List String) (entries : List NavEntry)
    : List String :=
    List.reverse
        (squash_blanks
            (List.append header_lines
                (List.append intro_lines
                    (List.append (section "Docs" (doc_lines cfg entries List.empty))
                        (List.append (api_lines cfg docs_base motes) optional_lines))))
            List.empty
            true)

/// Collapse each run of blank lines to one, returning the lines REVERSED (the
/// caller reverses once).
///
/// `prev_blank` is the previous line's blankness, and it is threaded as a
/// `Bool` rather than read back off the accumulator: a `match` on `acc` would
/// consume it, and reading it twice would break the affine rule. Starting it
/// `true` is what drops a leading blank run, since `acc` then reads as blank.
/// One consequence is worth knowing: a trailing run is only trimmed if the
/// last block ends blank, which is why `test_llms_ends_with_one_newline` pins
/// the shape (a trailing blank would make the file end `"\n\n"`).
#[terminating]
def squash_blanks (lines : List String) (acc : List String) (prev_blank : Bool) : List String :=
    match lines {
        List.empty => acc,
        List.cons line rest =>
            squash_blanks rest (push_line line acc prev_blank) (String.is_empty line),
    }

/// `line` prepended to the reversed accumulator, unless it is a blank line
/// directly after another one.
///
/// The kept piece is chosen as a 0- or 1-element LIST and appended, so `acc`
/// is named exactly once: `if keep then List.cons line acc else acc` names it
/// in both branches, which the affine rule rejects.
def push_line (line : String) (acc : List String) (prev_blank : Bool) : List String :=
    let blank : Bool := String.is_empty line in
    let piece : List String :=
        if Bool.not (blank && prev_blank) then List.cons line List.empty else List.empty in
    List.append piece acc

/// The whole file's text, ending in one newline.
///
/// The lines are joined with `\n` and NOT concatenated: every line but the
/// last is a complete line, and two adjacent bullets must stay two bullets.
///
/// Pure, so a test renders it from a small `SUMMARY.md` and asserts on the
/// text with no checkout and no filesystem.
pub def Llms.render
    (cfg : SiteConfig) (docs_base : String) (motes : List String) (entries : List NavEntry)
    : String :=
    String.concat (List.intercalate "\n" (render_lines cfg docs_base motes entries)) "\n"

// --- Writing it ------------------------------------------------------------

/// Read `<cfg.book_src>/SUMMARY.md`, then write `<cfg.out_dir>/llms.txt`.
///
/// `Result.ok 1` -- one file written -- so the caller adds it to the count it
/// reports. The output directory must already exist: `Website.build` calls this
/// after the page build, which is what creates it.
pub def Llms.write
    (cfg : SiteConfig) (docs_base : String) (motes : List String) : IO (Result String I64) :=
    match Path.of (String.concat cfg.book_src "/SUMMARY.md") {
        Result.err e => IO.pure (Result.err (PathError.to_string e)),
        Result.ok p => read_then_write cfg docs_base motes p,
    }

def read_then_write
    (cfg : SiteConfig) (docs_base : String) (motes : List String) (summary : Path)
    : IO (Result String I64) := do {
    let text <- IO.read_file summary;
    match text {
        Result.err e =>
            return (Result.err
                (String.concat (Path.to_string summary) (String.concat ": " e.message))),
        Result.ok src => write_text cfg docs_base motes (Summary.parse src),
    }
}

def write_text
    (cfg : SiteConfig) (docs_base : String) (motes : List String) (entries : List NavEntry)
    : IO (Result String I64) :=
    match Path.of (String.concat cfg.out_dir "/llms.txt") {
        Result.err e => IO.pure (Result.err (PathError.to_string e)),
        Result.ok out => write_to out (Llms.render cfg docs_base motes entries),
    }

def write_to (out : Path) (content : String) : IO (Result String I64) := do {
    let wrote <- IO.write_file out content;
    match wrote {
        Result.err e =>
            return (Result.err
                (String.concat (Path.to_string out) (String.concat ": " e.message))),
        Result.ok _ => return (Result.ok 1),
    }
}
