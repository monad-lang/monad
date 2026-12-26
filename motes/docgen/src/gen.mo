/// The one-call entry point: named mote directories to written pages.
///
/// `docgen build` (`main.mo`) and `monad doc` (`cli/src/main.mo`) both want
/// the same walk -- extract each mote, render its pages, write them all
/// through acorn's gate -- so it lives here rather than in either command.
/// Neither front end owns the behaviour; they differ only in how they spell
/// the arguments.
use std::io {IO.println}
use acorn::config {SiteConfig}
use acorn::site {Built, Site.write_pages}
use lib::extract {DocExtract.extract_mote}
use lib::model {DocMote}
use lib::render {DocRender.css_page, DocRender.hub_page, DocRender.mote_site}

/// The pages for a list of mote directories, written under `out`. Returns
/// the number of files written.
///
/// A mote that does not extract stops the whole run: a partial reference
/// that silently drops a mote is worse than a failed build, because the
/// missing module reads as "this mote has no such module".
pub def DocGen.build (motes : List String) (out : String) (include_private : Bool) : IO (Result String I64) := do {
    let extracted <- extract_all motes List.empty;
    match extracted {
        Result.err e => return (Result.err e),
        Result.ok ms => write_all_ms out (select_items include_private ms),
    }
}

/// What a page shows: `pub` declarations only, unless the caller asked for
/// the package-private and `priv` ones too.
#[partial]
def select_items (include_private : Bool) (motes : List DocMote) : List DocMote :=
    match motes {
        List.empty => List.empty,
        List.cons m rest =>
            List.cons (if include_private then m else DocMote.public_only m) (select_items include_private rest),
    }

#[terminating]
def extract_all (motes : List String) (acc : List DocMote) : IO (Result String (List DocMote)) :=
    match motes {
        List.empty => return (Result.ok (List.reverse acc)),
        List.cons m rest => extract_one m rest acc,
    }

#[terminating]
def extract_one (mote : String) (rest : List String) (acc : List DocMote)
    : IO (Result String (List DocMote)) := do {
    let got <- DocExtract.extract_mote mote;
    match got {
        Result.err e => return (Result.err (String.concat mote (String.concat ": " e))),
        Result.ok m => extract_all rest (List.cons m acc),
    }
}

/// Every mote's site (its module pages and home), then the hub, then the
/// stylesheet, all with `out` itself as the docs base: `out/index.html`,
/// `out/<mote>/...`, `out/docgen.css`. The stylesheet goes through the same
/// writer and gate as the pages, so `monad doc` in any directory produces a
/// reference that is styled, not just structured.
def write_all_ms (out : String) (motes : List DocMote) : IO (Result String I64) := do {
    let cfg : SiteConfig := site_config out;
    // `motes` is read twice (the pages, then the hub), so it is bound to a bare
    // alias: an unannotated alias is exempt from the affine use count
    // (`view-migration-state.md` rule 3). No `Shared` handle, and no
    // `Copy (List Built)`, is involved.
    let ms := motes;
    let pages : List Built := List.append (all_mote_pages cfg ms)
        [DocRender.hub_page cfg "" ms, DocRender.css_page ""];
    Site.write_pages out pages
}

/// The acorn configuration the pages render with. Only the fields the page
/// shell reads matter; the book paths are unused by an API page.
def site_config (out : String) : SiteConfig :=
    { title := "Monad API reference", base_url := "/", book_src := "docs/src",
        book_dir := "docs", out_dir := out }

#[terminating]
def all_mote_pages (cfg : SiteConfig) (motes : List DocMote) : List Built :=
    match motes {
        List.empty => List.empty,
        List.cons m rest => List.append (DocRender.mote_site cfg "" m) (all_mote_pages cfg rest),
    }
