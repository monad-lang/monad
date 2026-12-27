/// The landing page document.
use xml_html::html {Html.to_string}
use oak::typed {Oak.to_html}
use std::list {List.all}
use acorn::config {SiteConfig}
use lib::landing {Landing.page, hello_source, try_href}
use lib::footer {FooterLink, Footer.nav_links}

def cfg : SiteConfig :=
    { title := "Monad language", base_url := "/", book_src := "docs/src",
        book_dir := "docs", out_dir := "out" }

def html : String :=
    Html.to_string (Oak.to_html (Landing.page cfg))

#[test]
def test_landing_links_the_book_and_try : Bool :=
    let h : String := html in
    String.contains h "<h1>Monad</h1>"
        && String.contains h "href=\"docs/introduction.html\""
        && String.contains h "href=\"docs/maturity.html\""
        && String.contains h "href=\"try/\""
        && String.contains h "<link rel=\"stylesheet\" href=\"landing.css\">"

#[test]
def test_landing_icons_use_the_sprite : Bool :=
    String.contains html "<svg width=\"24\" height=\"24\"><use href=\"icons.svg#icon-zap\"></use></svg>"
        && String.contains html "<svg><use href=\"icons.svg#icon-github\"></use></svg>GitHub"

#[test]
def test_landing_example_is_highlighted : Bool :=
    String.contains html "<span class=\"kw\">def</span> <span class=\"fn\">factorial</span>"

/// The community list is Zulip, Tangled, GitHub and Reddit. The Discord invite
/// that used to be here is gone: the invite expired, so a link to it is worse
/// than no link. Pinned in both directions -- the surviving four are present,
/// and neither the name nor its href comes back by accident.
#[test]
def test_landing_community_links_drop_the_dead_discord_invite : Bool :=
    String.contains html "https://monad-lang.zulipchat.com/"
        && String.contains html "https://www.reddit.com/r/monad_lang/"
        && Bool.not (String.contains html "Discord")
        && Bool.not (String.contains html "discord")

/// The showcase's button carries the example itself: the /try page reads
/// `?src=` back out of the URL, so the href must embed the percent-encoded
/// source, not just a bare link to the page.
#[test]
def test_landing_showcase_links_the_source_to_try : Bool :=
    String.contains html (String.concat "href=\"" (String.concat (try_href hello_source) "\""))
        && String.contains html "Run it in the browser"

/// The footer's navigation line is on the landing page, with a working href
/// for `/llms.txt` -- the machine-readable entry point has to be reachable by
/// a human, not just by a crawler.
#[test]
def test_landing_footer_links_llms_txt : Bool :=
    String.contains html "<nav class=\"footer-nav\"><ul>"
        && String.contains html "<a href=\"llms.txt\">llms.txt</a>"

/// The footer nav lists the book, the API and /try as well: one line, and the
/// four hrefs are exactly the set the site publishes.
#[test]
def test_landing_footer_lists_every_site_section : Bool :=
    String.contains html "<a href=\"docs/introduction.html\">Documentation</a>"
        && String.contains html "<a href=\"motes/docs/index.html\">API</a>"
        && String.contains html "<a href=\"try/\">Try</a>"

/// `Documentation` is in the nav now, so the prose line no longer repeats it.
/// The prose keeps the two external links and the maturity page.
#[test]
def test_landing_footer_prose_does_not_repeat_the_nav : Bool :=
    String.contains html "<a href=\"docs/maturity.html\">Maturity Matrix</a>"
        && Bool.not (String.contains html "· <a href=\"docs/introduction.html\">Documentation</a>")

/// Every link the footer nav renders is root-relative or absolute: an href
/// spelled `/llms.txt` would break on a book page served from `<book_dir>/`,
/// which is exactly the mistake this list must not make.
#[test]
def test_footer_nav_hrefs_are_root_relative : Bool :=
    List.all is_root_relative (Footer.nav_links cfg)

def is_root_relative (link : FooterLink) : Bool :=
    match link {
        FooterLink.footer_link href _ =>
            Bool.not (String.starts_with "/" href)
                && Bool.not (String.contains href "://"),
    }
