/// The footer navigation line, as the BOOK pages render it.
///
/// The landing page's own test covers its footer; this file covers the other
/// half of the shared list -- the `Shell` every book page renders through, and
/// the href rewriting that makes ONE root-relative list work at every depth.
/// That rewriting is the whole reason the list is root-relative rather than
/// page-relative, so it is pinned here rather than assumed.
use xml_html::html {Html.to_string}
use oak::typed {Oak.to_html}
use std::list {List.all}
use acorn::config {SiteConfig}
use acorn::layout {Layout.render_with}
use lib::footer {FooterLink, Footer.nav, Footer.nav_links}
use lib::website {Website.shell}

def cfg : SiteConfig :=
    { title := "Monad language", base_url := "https://monad-lang.org",
        book_src := "docs/src", book_dir := "docs", out_dir := "out" }

/// A chapter page at the depth of `docs/introduction.html`, in the SITE's
/// shell -- the same `Website.shell` that `Site.build_with` renders every book
/// page through. (`Layout.render` would use acorn's own default chrome, which
/// carries no footer nav at all, so it is not the path under test here.)
def chapter_html : String :=
    Layout.render_with cfg (Shared.of (Website.shell cfg))
        { title := "Introduction", root := "../", body := List.empty, book := Option.none }

/// The same page one level deeper, as a chapter under `docs/foo/` would be.
def deep_html : String :=
    Layout.render_with cfg (Shared.of (Website.shell cfg))
        { title := "Deep", root := "../../", body := List.empty, book := Option.none }

/// The list as it is authored: root-relative, `llms.txt` last.
#[test]
def test_footer_nav_links_are_root_relative : Bool :=
    List.all is_root_relative (Footer.nav_links cfg)
        && String.beq (last_href (Footer.nav_links cfg)) "llms.txt"

def is_root_relative (link : FooterLink) : Bool :=
    match link {
        FooterLink.footer_link href _ =>
            Bool.not (String.starts_with "/" href)
                && Bool.not (String.contains href "://"),
    }

def last_href (links : List FooterLink) : String :=
    last_href_go links ""

def last_href_go (links : List FooterLink) (acc : String) : String :=
    match links {
        List.empty => acc,
        List.cons l rest =>
            match l {
                FooterLink.footer_link href _ => last_href_go rest href,
            },
    }

/// A book page one level down gets `../llms.txt`: the depth prefix is what
/// makes the one root-relative list correct on every page.
#[test]
def test_book_page_footer_links_llms_txt_one_level_down : Bool :=
    String.contains chapter_html "href=\"../llms.txt\">llms.txt</a>"

/// Two levels down, two `../`. Pinned separately because the prefix is counted
/// per page: a list spelled page-relative would pass the first test and fail
/// this one.
#[test]
def test_deep_book_page_footer_prefixes_two_levels : Bool :=
    String.contains deep_html "href=\"../../llms.txt\">llms.txt</a>"

/// The nav is a `<nav class="footer-nav">` holding a list, not bare anchors:
/// a screen reader announces a navigation landmark with four links, and the
/// class is what the stylesheet targets.
#[test]
def test_book_page_footer_marks_the_nav : Bool :=
    String.contains chapter_html "<nav class=\"footer-nav\"><ul>"

/// `Footer.nav` renders every link in the list, in order -- so adding one to
/// `nav_links` cannot leave it unreached by the markup.
#[test]
def test_footer_nav_renders_every_link : Bool :=
    let nav : String := Html.to_string (Oak.to_html (Footer.nav cfg)) in
    List.all (rendered_in nav) (Footer.nav_links cfg)

def rendered_in (nav : String) (link : FooterLink) : Bool :=
    match link {
        FooterLink.footer_link href label =>
            String.contains nav (String.concat "<a href=\"" (String.concat href (String.concat "\">" (String.concat label "</a>")))),
    }
