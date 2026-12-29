/// The monad-lang.org site: its chrome around every book page, and the
/// landing page at the output root.
///
/// acorn renders the book; this mote is what makes the result *this* site.
/// The chrome is data (a `Shell`), and the landing page is an extra page, so
/// acorn itself stays a generic generator.
use xml_html::html {Html.Node}
use oak::typed {Oak.Node, Oak.to_html}
use oak::elements {
    Html.a, Html.class_, Html.footer, Html.header, Html.href, Html.link, Html.nav, Html.p, Html.rel,
    Html.text,
}
use acorn::config {SiteConfig}
use acorn::layout {Shell}
use acorn::site {Built, Site.build_with}
use docgen::extract {DocExtract.extract_mote}
use docgen::model {DocMote, DocMote.public_only}
use docgen::render {DocRender.css_page, DocRender.hub_page, DocRender.mote_site}
use lib::footer {Footer.nav}
use lib::landing {Landing.page}
use lib::llms {Llms.write}

/// `<head>` additions for a book page, in order: the favicon, then the book
/// stylesheet. Both are root-relative; acorn prefixes the page's depth.
pub def Website.head : List Html.Node :=
    [Oak.to_html (Html.link [Html.rel "icon", Html.href "favicon.svg"]),
        Oak.to_html (Html.link [Html.rel "stylesheet", Html.href "acorn.css"])]

/// The site header: the brand, then Docs, API and Try.
pub def Website.header (cfg : SiteConfig) : List Html.Node :=
    [Oak.to_html
        (Html.header [Html.class_ ["site-header"]]
            [Html.a [Html.class_ ["brand"], Html.href "index.html"] [Html.text cfg.title],
                Html.nav [Html.class_ ["site-nav"]]
                    [Html.a [Html.href (String.concat cfg.book_dir "/introduction.html")] [Html.text "Docs"],
                        Html.a [Html.href "motes/docs/index.html"] [Html.text "API"],
                        Html.a [Html.href "try/"] [Html.text "Try"]]])]

/// The footer every book page carries: the site's navigation line (the one
/// place `/llms.txt` is linked from the book), then the build credit.
///
/// The nav's hrefs are root-relative, and `Site.build_with` renders these
/// nodes through `Layout`, which prefixes them with each page's own depth --
/// so one list works at `docs/introduction.html`, `docs/404.html` and the
/// root-served copy of the 404 page alike.
pub def Website.footer (cfg : SiteConfig) : List Html.Node :=
    [Oak.to_html
        (Html.footer [Html.class_ ["site-footer"]]
            [Footer.nav cfg, Html.p List.empty [Html.text "Built with acorn."]])]

pub def Website.shell (cfg : SiteConfig) : Shell :=
    { head := Website.head, header := Website.header cfg, footer := Website.footer cfg }

/// The pages that are not part of the book: the landing page at the output
/// root, then each mote's docs site under `motes/docs/<mote>/`. The pages come from
/// docgen, which reads the motes' own sources -- so a declaration's page is
/// its doc comment, and the site and the reference cannot disagree about a
/// signature. The reference's stylesheet is emitted beside them, so an API
/// page is styled by the same build that wrote it.
pub def Website.pages (cfg : SiteConfig) : IO (List Built) := do {
    let api <- Website.api_pages cfg;
    return (List.append [Built.page "index.html" (Oak.to_html (Landing.page cfg))] api)
}

/// The motes whose API the site publishes. The list is the site's, not
/// docgen's: which packages a reader is pointed at is an editorial choice.
def documented_motes : List String := ["init", "std", "lang", "cli", "eval"]

/// Where the mote docs live on the site: `/motes/docs/<mote>/`.
def docs_base : String := "motes/docs/"

/// Every documented mote's site, then the hub and the stylesheet. The
/// published reference shows `pub` declarations only -- package-private
/// internals are the mote's own business, and the site is for readers. A
/// mote that fails to read is skipped rather than failing the site: a
/// missing reference page is better than no site at all, and the build
/// reports the count either way.
def Website.api_pages (cfg : SiteConfig) : IO (List Built) := do {
    let motes <- extract_motes documented_motes List.empty;
    // The mote list is read TWICE (per-mote pages, then the hub) and a
    // `List DocMote` is affine, so it goes behind a `Shared` handle: the handle
    // itself is `Copy` unconditionally, which is what lets one owner be read
    // twice. Do NOT replace this with a bare alias read twice -- that is the
    // same double-use the affine rule rejects.
    let shared : Shared (List DocMote) := Shared.of motes;
    let pages <- IO.pure (Shared.read_with (fn (ms : List DocMote) => all_mote_pages cfg ms) shared);
    let hub <- IO.pure (Shared.read_with (fn (ms : List DocMote) => DocRender.hub_page cfg docs_base ms) shared);
    return (List.append pages [hub, DocRender.css_page docs_base])
}

#[terminating]
def extract_motes (dirs : List String) (acc : List DocMote) : IO (List DocMote) :=
    match dirs {
        List.empty => return (List.reverse acc),
        List.cons d rest => extract_one d rest acc,
    }

#[terminating]
def extract_one (dir : String) (rest : List String) (acc : List DocMote) : IO (List DocMote) := do {
    let got <- DocExtract.extract_mote dir;
    match got {
        Result.err _ => extract_motes rest acc,
        Result.ok m => extract_motes rest (List.cons (DocMote.public_only m) acc),
    }
}

/// `List Built` is `Copy`: a `Built` is an immutable path list plus one
/// immutable markup tree (`motes/acorn`'s own `Copy Built` documents that), so
/// a duplicate shares the list. Needed because `api_pages` returns the per-mote
/// pages through `Shared.read_with`, whose result must be `Copy`.
///
/// CONCRETE, not `[Copy A] Copy (List A)`: a parametric instance's premise is
/// not discharged by this checker. See
/// plans/type-system/parametric-instance-premise-not-discharged.md.
pub instance Copy (List Built) {
    def copy (bs : List Built) : Pair (List Built) (List Built) := Pair.pair bs bs
}

def all_mote_pages (cfg : SiteConfig) (motes : List DocMote) : List Built :=
    match motes {
        List.empty => List.empty,
        List.cons m rest => List.append (DocRender.mote_site cfg docs_base m) (all_mote_pages cfg rest),
    }

/// Render monad-lang.org, including `/llms.txt`.
pub def Website.build (cfg : SiteConfig) : IO (Result String I64) := do {
    let extras <- Website.pages cfg;
    let built <- Site.build_with cfg (Shared.of (Website.shell cfg)) extras;
    match built {
        Result.err e => return (Result.err e),
        Result.ok n => with_llms cfg n,
    }
}

/// `/llms.txt` after the pages: it is a text file rather than a page (see
/// `lib::llms`), so it is written here rather than as a `Built`, and only
/// once `Site.build_with` has made the output directory. Its count joins the
/// page count, so the one line the binary prints still says how much landed.
def with_llms (cfg : SiteConfig) (pages : I64) : IO (Result String I64) := do {
    let wrote <- Llms.write cfg docs_base documented_motes;
    match wrote {
        Result.err e => return (Result.err e),
        Result.ok n => return (Result.ok (I64.add pages n)),
    }
}
