/// `/llms.txt`: the text `Llms.render` produces from a book's chapter list.
///
/// Pure tests: no filesystem, no checkout. The summary below is a miniature of
/// `docs/src/SUMMARY.md` -- a prologue, a part, a nested chapter -- so the
/// shape of the real book (which is read from disk by `Llms.write`) is covered
/// without reading it.
use acorn::config {SiteConfig}
use acorn::summary {NavEntry, Summary.parse}
use lib::llms {Llms.render}
use lib::site {site_description}

/// A site config with an absolute base URL, so the assertions can name the
/// whole href rather than a root-relative prefix.
def cfg : SiteConfig :=
    { title := "Monad language", base_url := "https://monad-lang.org",
        book_src := "docs/src", book_dir := "docs", out_dir := "out" }

/// The same site served from its root, as the tests' second spelling.
def root_cfg : SiteConfig :=
    { title := "Monad language", base_url := "/",
        book_src := "docs/src", book_dir := "docs", out_dir := "out" }

def summary : String :=
    "# Summary\n\n- [Introduction](./introduction.md)\n- [Maturity](./maturity.md)\n\n# Tutorial\n\n- [Getting Started](./getting-started.md)\n    - [Types](./inductive-types.md)\n"

def entries : List NavEntry := Summary.parse summary

def motes : List String := ["init", "std"]

def rendered : String := Llms.render cfg "motes/docs/" motes entries

def root_rendered : String := Llms.render root_cfg "motes/docs/" motes entries

/// The first line, which must be the file's name as an H1.
#[test]
def test_llms_starts_with_the_title : Bool :=
    String.starts_with "# Monad\n" rendered

/// The one-line summary is the site's own tagline, so `llms.txt` and the
/// landing page's `<meta name="description">` cannot drift apart.
#[test]
def test_llms_quotes_the_site_description : Bool :=
    String.contains rendered (String.concat "> " site_description)

/// One bullet per chapter, with the title and the absolute chapter URL the
/// book build writes the page to.
#[test]
def test_llms_lists_every_chapter_with_an_absolute_url : Bool :=
    String.contains rendered "- [Introduction](https://monad-lang.org/docs/introduction.html)"
        && String.contains rendered "- [Maturity](https://monad-lang.org/docs/maturity.html)"
        && String.contains rendered "- [Getting Started](https://monad-lang.org/docs/getting-started.html)"

/// A part becomes its own `### ` heading, and the chapter nested under it is
/// indented, so the book's structure survives into the text.
#[test]
def test_llms_marks_parts_and_indents_nested_chapters : Bool :=
    String.contains rendered "### Tutorial"
        && String.contains rendered "  - [Types](https://monad-lang.org/docs/inductive-types.html)"

/// Every documented mote gets its reference page, with the blurb when this
/// file knows one.
#[test]
def test_llms_links_each_documented_mote : Bool :=
    String.contains rendered "- [init](https://monad-lang.org/motes/docs/init/index.html): pure, portable core"
        && String.contains rendered "- [std](https://monad-lang.org/motes/docs/std/index.html): OS side effects"

/// A mote this file has no blurb for still gets a link, and gets no dangling
/// `": "` after it: adding a mote to `Website.documented_motes` must not
/// produce a broken line here.
#[test]
def test_llms_links_an_unknown_mote_without_a_dangling_blurb : Bool :=
    let text : String := Llms.render cfg "motes/docs/" ["init", "brand_new"] entries in
    String.contains text "- [brand_new](https://monad-lang.org/motes/docs/brand_new/index.html)\n"
        && Bool.not (String.contains text "brand_new/index.html): \n")

/// The hub, the /try sandbox and the community links are the file's last
/// three sections, and each is present exactly once.
#[test]
def test_llms_lists_the_hub_try_and_community : Bool :=
    String.contains rendered "## API reference"
        && String.contains rendered "- [All motes](https://monad-lang.org/motes/docs/index.html)"
        && String.contains rendered "## Optional"
        && String.contains rendered "- [Try Monad in the browser](https://monad-lang.org/try/)"
        && String.contains rendered "https://monad-lang.zulipchat.com/"

/// A root-relative `base_url` (`"/"`, the site served from its own domain)
/// produces root-relative hrefs rather than a doubled slash.
#[test]
def test_llms_uses_a_root_base_url_without_a_double_slash : Bool :=
    String.contains root_rendered "- [Introduction](/docs/introduction.html)"
        && Bool.not (String.contains root_rendered "//docs/")

/// A file whose LAST block leaves a trailing blank would end `"\n\n"`, so what
/// makes this hold is that `optional_lines` (the last block) does not end
/// blank: `squash_blanks` only drops a leading run, deliberately, because
/// "trim the tail" would have to read the accumulator from both ends.
#[test]
def test_llms_ends_with_one_newline : Bool :=
    String.ends_with rendered "\n" && Bool.not (String.ends_with rendered "\n\n")

/// No doubled blank lines anywhere. The blocks that make up the file each
/// carry their own blank lines, so this is the property most likely to
/// regress, and a doubled blank is visible noise in a file whose whole job is
/// to be read cheaply.
#[test]
def test_llms_has_no_double_blank_lines : Bool :=
    Bool.not (String.contains rendered "\n\n\n")

/// The blank-line squashing does not eat the blank that separates a part's
/// `### ` heading from the bullets under it, nor the one that separates two
/// bullets from a following heading.
#[test]
def test_llms_keeps_single_blanks_between_blocks : Bool :=
    String.contains rendered "\n### Tutorial\n\n- [Getting Started]"
        && String.contains rendered "- [Maturity](https://monad-lang.org/docs/maturity.html)\n\n### Tutorial"

/// An empty summary still produces a valid file -- the three link sections are
/// not conditional on the book having chapters, so a book build that lists
/// nothing is visible as an empty Docs section rather than a malformed file.
#[test]
def test_llms_with_no_chapters_still_has_every_section : Bool :=
    let text : String := Llms.render cfg "motes/docs/" motes List.empty in
    String.contains text "## Docs"
        && String.contains text "## API reference"
        && String.contains text "## Optional"
        && String.ends_with text "\n"
