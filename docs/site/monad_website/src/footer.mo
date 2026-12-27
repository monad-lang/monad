/// The site footer: one navigation line, shared by every page this mote owns.
///
/// The line's job is to make the site's *machine-readable* entry point
/// discoverable to a human: `/llms.txt` is only useful if a person who wants
/// to point a model at this site can find it, and a file linked from nowhere
/// but the build log does not exist as far as a reader is concerned.
///
/// It lives in one module because TWO call sites need it and they must agree
/// about the hrefs: the landing page's own footer (`lib::landing`) and the
/// `Shell` every book page renders through (`lib::website`). The links are
/// ROOT-RELATIVE (`llms.txt`, not `/llms.txt`): the landing page is served
/// from the output root and the book pages from `<book_dir>/`, so a
/// page-absolute path would be wrong for one of them, while
/// `Passes.prefix_root` prefixes root-relative hrefs with the page's own
/// depth (and leaves absolute URLs and `#fragments` alone, which is why an
/// external link can sit in the same list).
use oak::typed {Oak.Node}
use oak::elements {Html.a, Html.class_, Html.href, Html.li, Html.nav, Html.text, Html.ul}
use acorn::config {SiteConfig}

/// One link: its href and its label, in the order `Pair.pair href label`.
pub type FooterLink {
    footer_link (href : String) (label : String),
}

/// `docs/introduction.html` -- the book's first chapter, under the configured
/// book directory rather than a hardcoded `docs`.
def book_href (cfg : SiteConfig) : String :=
    String.concat cfg.book_dir "/introduction.html"

/// The link list, in order: the book, the API reference, the browser sandbox,
/// then `/llms.txt`.
///
/// Built from the configuration because the book's path is the one href that
/// is not a site constant. `try/` keeps its trailing slash (a directory
/// index) and `llms.txt` does not (a file); every href is root-relative, so
/// the same list renders correctly at every depth.
pub def Footer.nav_links (cfg : SiteConfig) : List FooterLink := [
    FooterLink.footer_link (book_href cfg) "Documentation",
    FooterLink.footer_link "motes/docs/index.html" "API",
    FooterLink.footer_link "try/" "Try",
    FooterLink.footer_link "llms.txt" "llms.txt",
]

/// One link as an `<li><a href=…>label</a></li>`.
def link_item (link : FooterLink) : Oak.Node Unit :=
    match link {
        FooterLink.footer_link href label =>
            Html.li List.empty [Html.a [Html.href href] [Html.text label]],
    }

/// The navigation line itself: `<nav class="footer-nav"><ul>…</ul></nav>`.
///
/// A `ul` rather than bare anchors so a screen reader announces it as a list
/// of links, and `class="footer-nav"` so each stylesheet can style it without
/// touching the other anchors in a footer.
pub def Footer.nav (cfg : SiteConfig) : Oak.Node Unit :=
    Html.nav [Html.class_ ["footer-nav"]]
        [Html.ul List.empty (List.map link_item (Footer.nav_links cfg))]
