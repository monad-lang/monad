/// Site-wide facts about monad-lang.org, in one place.
///
/// The tagline is quoted by two consumers that must not drift: the landing
/// page's `<meta name="description">` (what a search engine shows) and the
/// blockquote summary in `/llms.txt` (what a model reads first). It lives
/// here rather than in either of them because it is a fact about the *site*,
/// and because a module that only imports it cannot start a cycle with
/// `lib.mo`'s re-exports.

/// One sentence: what Monad is, in the words the site shows a machine.
pub def site_description : String :=
    "A purely functional, dependently typed systems programming language with LLVM native compilation."
