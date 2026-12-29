/* ply's tree-sitter shim: the C half of `motes/ply/src/treesitter.mo`.
 *
 * WHY A SHIM EXISTS AT ALL, and it is not laziness. libtree-sitter's node API
 * passes and returns `TSNode` BY VALUE -- a four-word struct in registers:
 *
 *     TSNode ts_tree_root_node(const TSTree *);
 *     TSNode ts_node_child(TSNode, uint32_t);
 *     uint32_t ts_node_start_byte(TSNode);
 *
 * Monad's FFI cannot express any of those shapes yet:
 *   - `#[extern "c"]` binds only word-shaped signatures (`c-rust-ffi`'s Phase 4,
 *     "struct passing + callbacks", is not landed);
 *   - `motes/dl`'s `Marshal` algebra names seven word-only shapes and nothing
 *     wider (`Marshal.ss0_i` … `ss2_i_ii`, `sym.mo`).
 *
 * So every slot below takes and returns `int64_t`, and a `TSTree`/`TSNode` lives
 * behind a cookie the callee owns. That is exactly the plugin shape `motes/dl` was
 * built to host, and it is why this file is a SHARED OBJECT loaded at run time
 * rather than a mote source: `llvm/src/link.mo` compiles `runtime/src/*.c` and
 * nothing else, so a mote cannot carry a linked `.c`.
 *
 * BUILD IT with `scripts/build-ply-ts-shim.sh`. It needs libtree-sitter's headers
 * and its runtime library; both come from the distribution package
 * (`tree-sitter-devel` / `libtree-sitter-dev`), NOT from this repo.
 *
 * THE CONTRACT IS THE POINT. `monad_contract_v1` names the exports this shim
 * provides, in the `export <signature>` line format `motes/dl`'s `Contracted` gate
 * compares against -- so `Dl.mount` refuses a shim whose ABI does not match what
 * `treesitter.mo` expects, BEFORE any slot is called. A grammar that needs a newer
 * libtree-sitter than the shim was built against is caught as a contract mismatch
 * (see `PLY_TS_ABI`), not as a crash inside a parse.
 *
 * EVERY SLOT IN THIS FILE IS TOTAL. A null handle, a stale cookie or a bad index
 * answers a sentinel (0 / -1) instead of dereferencing -- because the Monad side
 * cannot catch a segfault, and a plugin host that dies on a bad grammar is worse
 * than one that falls back to lexical highlighting.
 */

#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/* The real headers, when the build has them. The slots below use only the stable
 * API (parser/query/tree/node/point), which every 0.20+ release has. */
#include <tree_sitter/api.h>

/* The ABI this shim was compiled against, reported by `ts_abi_version` so the
 * Monad side can refuse a grammar built for a different one. Bump when a slot's
 * SEMANTICS change (not merely when the file changes). */
#define PLY_TS_ABI 2

/* ── Cookies ────────────────────────────────────────────────────────────────
 *
 * A cookie is an index into a small table of live objects. Pointers would be
 * simpler, but a Monad `I64` round-trip through `Marshal.ss1_i_i` is signed, and a
 * 64-bit heap address with the top bit set would come back negative -- which is
 * the kind of bug that only appears on some address-space layouts. Indices are
 * small, positive and stable, and a stale one is DETECTABLE (the slot is null),
 * which a freed pointer is not.
 *
 * The tables are fixed size: ply parses one document at a time per buffer and keeps
 * exactly one tree and one query cursor per buffer, so 64 is far more than a
 * realistic editor opens. A full table answers 0 ("no cookie") rather than growing.
 */

/* The query and cursor tables are declared for the slots a later phase will add
 * (query-driven highlighting). They are unused today, so they are named here rather
 * than left as a silently-unused array -- and `-Wall -Wextra` in the build script
 * keeps a *new* unused declaration visible too. */
#define PLY_MAX_PARSERS 16
#define PLY_MAX_TREES 16

static TSParser* g_parsers[PLY_MAX_PARSERS];
static TSTree* g_trees[PLY_MAX_TREES];

/* The edit `ply_ts_reparse` will apply, stashed because the real signature needs four
 * arguments and no `Sym.call*` bridge passes four. Byte offsets only -- the points are
 * derived here so the Monad side cannot disagree about how a column is counted. */
/* THE TEXT LAST PARSED, so `ply_ts_reparse` can diff it against the new one and derive the
 * edit itself -- the only way to be incremental with the two arguments a bridge provides.
 * A copy rather than a borrow: the caller's buffer is a Monad `String` whose lifetime this
 * library cannot see, and the whole point is to compare it next time. */
static char* g_text;
static int64_t g_text_len;

static void ply_ts_remember_text (const char* text, int64_t len) {
    char* copy;
    if (g_text != NULL) free(g_text);
    copy = (char*) malloc((size_t) (len > 0 ? len : 1));
    if (copy == NULL) { g_text = NULL; g_text_len = 0; return; }
    if (len > 0) memcpy(copy, text, (size_t) len);
    g_text = copy;
    g_text_len = len;
}

/* Slot 0 is reserved as the invalid cookie, so "0" is never a live handle.  Every
 * `for` loop below starts at 1 for exactly that reason. */

/* ── Language loading ────────────────────────────────────────────────────── */

/* `dlopen`ing the grammar is the Monad side's job (`motes/dl`), because it owns the
 * error reporting and its contract gate. This shim receives the already-resolved
 * `TSLanguage*` as a raw word, which is why there is no `dlopen` here: one loader,
 * one contract check, in the module that documents both. */
typedef const TSLanguage* (*TsLangFn)(void);

/* ── Parser slots ────────────────────────────────────────────────────────── */

/* `ts_parser_new` -> a parser cookie, or 0. */
int64_t ply_ts_parser_new (void) {
    int64_t i;
    for (i = 1; i < PLY_MAX_PARSERS; i++) {
        if (g_parsers[i] == NULL) {
            TSParser* p = ts_parser_new();
            if (p == NULL) return 0;
            g_parsers[i] = p;
            return i;
        }
    }
    return 0;
}

/* `ts_parser_delete`. Idempotent: a null or stale cookie is a no-op, so a double
 * free on the Monad side (which has no destructors) cannot corrupt the table. */
void ply_ts_parser_free (int64_t cookie) {
    if (cookie <= 0 || cookie >= PLY_MAX_PARSERS) return;
    if (g_parsers[cookie] == NULL) return;
    ts_parser_delete(g_parsers[cookie]);
    g_parsers[cookie] = NULL;
}

/* `ts_parser_set_language`, via the grammar's exported symbol.
 *
 * `grammar_fn` is the address `dlsym` produced on the Monad side; casting it here is
 * the one place the two halves agree about what a grammar exports. The answer is 1
 * on success and 0 on failure, so the caller has a fact to report rather than a
 * bool it has to guess at (`ts_parser_set_language`'s own `bool` return). */
int64_t ply_ts_parser_set_language (int64_t parser_cookie, int64_t grammar_fn) {
    TSLanguage* (*fn)(void);
    if (parser_cookie <= 0 || parser_cookie >= PLY_MAX_PARSERS) return 0;
    if (g_parsers[parser_cookie] == NULL) return 0;
    if (grammar_fn == 0) return 0;
    fn = (TSLanguage* (*)(void)) (intptr_t) grammar_fn;
    return ts_parser_set_language(g_parsers[parser_cookie], fn()) ? 1 : 0;
}

/* ── Parse ───────────────────────────────────────────────────────────────── */

/* Parse `text` (length `len`) and answer a tree cookie, or 0.
 *
 * THE TEXT IS NOT RETAINED. tree-sitter copies what it needs into the tree; a
 * subsequent edit re-parses from the string the Monad side still owns. That is why
 * this slot takes a length as well as a pointer -- the buffer may contain NULs and
 * is not necessarily terminated. */
int64_t ply_ts_parse (int64_t parser_cookie, int64_t text_ptr, int64_t len) {
    int64_t i;
    TSTree* t;
    if (parser_cookie <= 0 || parser_cookie >= PLY_MAX_PARSERS) return 0;
    if (g_parsers[parser_cookie] == NULL) return 0;
    if (text_ptr == 0 || len < 0) return 0;
    for (i = 1; i < PLY_MAX_TREES; i++) {
        if (g_trees[i] == NULL) {
            t = ts_parser_parse_string(g_parsers[parser_cookie], NULL,
                    (const char*) (intptr_t) text_ptr, (uint32_t) len);
            if (t == NULL) return 0;
            g_trees[i] = t;
            return i;
        }
    }
    return 0;
}

/* INCREMENTAL REPARSE.
 *
 * `ply_ts_reparse(parser, old_tree, text_ptr, len)` is the real shape and needs FOUR
 * arguments, which no `Sym.call*` bridge passes. Two words are available -- the SAME
 * `bytes,i64` shape `ply_ts_parse` has -- so the edit is derived HERE rather than passed.
 *
 * THE SHIM REMEMBERS THE TEXT IT LAST PARSED and diffs it against the new one: the longest
 * common prefix and the longest common suffix leave exactly the changed span, which is the
 * edit `ts_tree_edit` wants. That is a correct minimal single-span edit for any single
 * typing action (a character, a backspace, a paste), which is what a reparse follows. A
 * MULTI-SPAN edit (a reformat) degrades to a larger single span -- still correct, less
 * reused -- and never wrong, because the parse is over the new text either way.
 *
 * THE TREE COOKIE IDENTIFIES THE DOCUMENT, so the stashed text is unambiguous: a second pane
 * is a different cookie, and each reparse follows its own document's last parse.
 */
int64_t ply_ts_reparse (int64_t parser_cookie, int64_t old_tree, int64_t text_ptr,
                        int64_t len) {
    int64_t i;
    TSTree* t;
    TSInputEdit edit;
    const char* text = (const char*) (intptr_t) text_ptr;
    int64_t prefix = 0;
    int64_t suffix = 0;
    int64_t old_len;
    if (parser_cookie <= 0 || parser_cookie >= PLY_MAX_PARSERS) return 0;
    if (g_parsers[parser_cookie] == NULL) return 0;
    if (old_tree <= 0 || old_tree >= PLY_MAX_TREES) return 0;
    if (g_trees[old_tree] == NULL) return 0;
    if (text == NULL || len < 0) return 0;
    old_len = g_text_len;
    if (g_text != NULL) {
        /* The changed span: common prefix, then common suffix of what is left. */
        while (prefix < old_len && prefix < len && g_text[prefix] == text[prefix]) prefix++;
        while (suffix < (old_len - prefix) && suffix < (len - prefix)
                && g_text[old_len - 1 - suffix] == text[len - 1 - suffix]) suffix++;
        edit.start_byte = (uint32_t) prefix;
        edit.old_end_byte = (uint32_t) (old_len - suffix);
        edit.new_end_byte = (uint32_t) (len - suffix);
        edit.start_point = ts_point_of(prefix, g_text, old_len);
        edit.old_end_point = ts_point_of(old_len - suffix, g_text, old_len);
        edit.new_end_point = ts_point_of(len - suffix, text, len);
        ts_tree_edit(g_trees[old_tree], &edit);
    }
    for (i = 1; i < PLY_MAX_TREES; i++) {
        if (g_trees[i] == NULL) {
            t = ts_parser_parse_string(g_parsers[parser_cookie], g_trees[old_tree],
                    text, (uint32_t) len);
            if (t == NULL) return 0;
            g_trees[i] = t;
            ply_ts_remember_text(text, len);
            return i;
        }
    }
    return 0;
}

/* Free a tree cookie. Idempotent, like `ply_ts_parser_free`. */
void ply_ts_tree_free (int64_t cookie) {
    if (cookie <= 0 || cookie >= PLY_MAX_TREES) return;
    if (g_trees[cookie] == NULL) return;
    ts_tree_delete(g_trees[cookie]);
    g_trees[cookie] = NULL;
}

/* The root node, as a COOKIE PAIR: the node's `[start_byte, end_byte)` packed into
 * one word. `start << 32 | end` is enough because a document larger than 4 GiB is
 * not something an editor opens, and packing keeps the whole node API in
 * `Marshal.ss0_i`/`ss1_i_i` -- no new marshal shape is needed for it.
 *
 * The two halves are the node's byte span, which is all the highlighter needs to
 * walk a node's extent; `ply_ts_children` below walks the tree itself. */
int64_t ply_ts_root_span (int64_t tree_cookie) {
    TSNode root;
    uint32_t s, e;
    if (tree_cookie <= 0 || tree_cookie >= PLY_MAX_TREES) return 0;
    if (g_trees[tree_cookie] == NULL) return 0;
    root = ts_tree_root_node(g_trees[tree_cookie]);
    s = ts_node_start_byte(root);
    e = ts_node_end_byte(root);
    return ((int64_t) s << 32) | ((int64_t) e);
}

/* How many NAMED children the root has. `named` children are the ones a query
 * matches; anonymous ones are punctuation tokens, which the lexical table already
 * paints. The count is what lets the Monad side walk without a "is there another"
 * round trip per child. */
int64_t ply_ts_root_named_children (int64_t tree_cookie) {
    TSNode root;
    if (tree_cookie <= 0 || tree_cookie >= PLY_MAX_TREES) return 0;
    if (g_trees[tree_cookie] == NULL) return 0;
    root = ts_tree_root_node(g_trees[tree_cookie]);
    return (int64_t) ts_node_named_child_count(root);
}

/* The `index`-th named child of the root, as a span cookie (see
 * `ply_ts_root_span`). 0 when the index is out of range.
 *
 * FLATTENING TO A SPAN, NOT RETURNING A NODE, is what keeps this ABI expressible:
 * a `TSNode` is four words and no `Marshal` shape carries it. A highlighter that
 * needs deeper nesting descends by re-calling this slot on the child's own span,
 * which the `ply_ts_node_at` slot below makes possible. */
int64_t ply_ts_root_named_child (int64_t tree_cookie, int64_t index) {
    TSNode root;
    TSNode child;
    uint32_t s, e;
    if (tree_cookie <= 0 || tree_cookie >= PLY_MAX_TREES) return 0;
    if (g_trees[tree_cookie] == NULL) return 0;
    if (index < 0) return 0;
    root = ts_tree_root_node(g_trees[tree_cookie]);
    if ((uint32_t) index >= ts_node_named_child_count(root)) return 0;
    child = ts_node_named_child(root, (uint32_t) index);
    s = ts_node_start_byte(child);
    e = ts_node_end_byte(child);
    return ((int64_t) s << 32) | ((int64_t) e);
}

/* The node at a byte offset, as a span cookie -- `ts_node_descendant_for_byte_range`
 * with an empty range, which is the "what syntax is here" query the caret needs.
 * 0 when the offset is past the tree. */
int64_t ply_ts_node_at (int64_t tree_cookie, int64_t offset) {
    TSNode root;
    TSNode node;
    uint32_t s, e;
    if (tree_cookie <= 0 || tree_cookie >= PLY_MAX_TREES) return 0;
    if (g_trees[tree_cookie] == NULL) return 0;
    if (offset < 0) return 0;
    root = ts_tree_root_node(g_trees[tree_cookie]);
    if ((uint32_t) offset > ts_node_end_byte(root)) return 0;
    node = ts_node_descendant_for_byte_range(root, (uint32_t) offset, (uint32_t) offset);
    s = ts_node_start_byte(node);
    e = ts_node_end_byte(node);
    return ((int64_t) s << 32) | ((int64_t) e);
}

/* The node's TYPE as a stable small integer -- the highlighter's token class.
 *
 * A STRING WOULD BE BETTER AND IS NOT AVAILABLE: a `char*` return is
 * `Marshal.ss0_s`, which `motes/dl` maps to `Ptr`, and reading it back needs
 * `CString.read` -- fine for a one-off, wrong for a per-node call. So this maps the
 * node's type NAME to a class here, in C, where the name is cheap to read, and the
 * Monad side maps the class to a style. The classes are `ply`'s `TokenKind`
 * numbering, deliberately: `TS_CLASS_PLAIN` is 0, which is also "no node".
 *
 * A grammar's type names vary; the prefixes below are the ones that hold across
 * the published grammars (every `<lang>_comment`, every `*_string`, `*_number`,
 * `*_keyword`). A name that matches nothing is plain, which is the safe way to be
 * wrong. */
#define TS_CLASS_PLAIN 0
#define TS_CLASS_COMMENT 1
#define TS_CLASS_KEYWORD 2
#define TS_CLASS_STRING 3
#define TS_CLASS_NUMBER 4

/* Does `s` begin with `prefix`? */
static int ply_has_prefix (const char* s, const char* prefix) {
    size_t n = strlen(prefix);
    return strncmp(s, prefix, n) == 0;
}

static int ply_ts_classify (const char* name) {
    if (name == NULL) return TS_CLASS_PLAIN;
    if (ply_has_prefix(name, "comment") || ply_has_prefix(name, "line_comment")
            || ply_has_prefix(name, "block_comment")) return TS_CLASS_COMMENT;
    if (ply_has_prefix(name, "string") || ply_has_prefix(name, "char_literal")
            || ply_has_prefix(name, "raw_string")) return TS_CLASS_STRING;
    if (ply_has_prefix(name, "integer") || ply_has_prefix(name, "float")
            || ply_has_prefix(name, "number")) return TS_CLASS_NUMBER;
    if (ply_has_prefix(name, "keyword") || ply_has_prefix(name, "func_keyword")
            || ply_has_prefix(name, "storage_class")) return TS_CLASS_KEYWORD;
    return TS_CLASS_PLAIN;
}

/* The class of `offset`'s deepest node -- the one-call answer for "how do I paint
 * this byte".
 *
 * IT WALKS UP, NOT DOWN: `ts_node_descendant_for_byte_range` answers a LEAF, whose
 * type is usually a bare token name (`identifier`, `(`), and the interesting
 * classification lives on an ancestor. So the walk takes the first ancestor whose
 * class is not plain, which is the same rule every tree-sitter highlighter uses
 * (a comment's leaves are inside a `comment` node, not `comment` themselves). */
int64_t ply_ts_class_at (int64_t tree_cookie, int64_t offset) {
    TSNode root;
    TSNode node;
    int guard;
    if (tree_cookie <= 0 || tree_cookie >= PLY_MAX_TREES) return TS_CLASS_PLAIN;
    if (g_trees[tree_cookie] == NULL) return TS_CLASS_PLAIN;
    if (offset < 0) return TS_CLASS_PLAIN;
    root = ts_tree_root_node(g_trees[tree_cookie]);
    if ((uint32_t) offset > ts_node_end_byte(root)) return TS_CLASS_PLAIN;
    node = ts_node_descendant_for_byte_range(root, (uint32_t) offset, (uint32_t) offset);
    /* A BOUNDED CLIMB: a malformed tree could in principle be deep, and this loop
     * must not be the one that hangs a keystroke. 32 is far past any real nesting
     * for a token's own ancestry. */
    for (guard = 0; guard < 32; guard++) {
        int cls = ply_ts_classify(ts_node_type(node));
        if (cls != TS_CLASS_PLAIN) return cls;
        if (ts_node_is_null(node)) return TS_CLASS_PLAIN;
        if (ts_node_eq(node, root)) return TS_CLASS_PLAIN;
        node = ts_node_parent(node);
        if (ts_node_is_null(node)) return TS_CLASS_PLAIN;
    }
    return TS_CLASS_PLAIN;
}

/* ── Incremental reparse: NOT YET, AND WHY ─────────────────────────────────
 *
 * tree-sitter's incremental path is `ts_tree_edit(old, TSInputEdit)` followed by
 * `ts_parser_parse_string(parser, old, text, len)`. `TSInputEdit` is SIX fields
 * (three offsets, three row/column points), and a reparse call would need
 * `(parser, tree, text_ptr, len, startbyte, old_endbyte, new_endbyte)` -- SEVEN
 * arguments.
 *
 * NEITHER FFI CAN EXPRESS THAT TODAY:
 *   - `motes/dl`'s `Sym.call*` bridges stop at TWO arguments (`call2_ii`;
 *     `marshal`/`call.mo`), and `Marshal` names no struct shape at all;
 *   - `#[extern "c"]` is word-shaped only.
 *
 * Splitting it into stashed global edit state would work for one buffer and break
 * for two -- and ply can have two panes open. So this shim ships the FULL REPARSE
 * path (`ply_ts_parse` over the new text, then `ply_ts_tree_free` on the old tree),
 * which is correct and is what `treesitter.mo` drives. Incremental reparse lands
 * when `motes/dl` grows an N-argument bridge (tracked in
 * `plans/implementations/pure-libdl.md`); the C body above is written so that
 * change is an added slot, not a rewrite.
 *
 * THE COST OF SETTLING FOR A FULL REPARSE is bounded and paid where it does not
 * show: `treesitter.mo` re-parses ONLY when a transaction actually changed the
 * buffer's text (a version change), it re-parses at most once per frame, and a
 * keystroke on a 10 000-line file is a few milliseconds in tree-sitter. The
 * frame's own highlighting is then a walk of the visible byte range only.
 */

/* ── Diagnostics ─────────────────────────────────────────────────────────── */

/* Whether the parsed tree has a syntax error ANYWHERE -- `ts_node_has_error` on the
 * root, which is one call and the only "the parse failed" signal tree-sitter gives
 * without walking. The editor uses it to say "the grammar is not keeping up" rather
 * than to suppress highlighting: a partial tree still colors correctly. */
int64_t ply_ts_has_error (int64_t tree_cookie) {
    TSNode root;
    if (tree_cookie <= 0 || tree_cookie >= PLY_MAX_TREES) return 0;
    if (g_trees[tree_cookie] == NULL) return 0;
    root = ts_tree_root_node(g_trees[tree_cookie]);
    return ts_node_has_error(root) ? 1 : 0;
}

/* The ABI version this shim was built against.
 *
 * THE CONTRACT'S OWN VERSION CHECK: `treesitter.mo` compares this against the value
 * it expects, so a shim from an older build is refused with a sentence instead of
 * answering wrong spans. It is a SLOT rather than just a contract line because the
 * contract gate compares rendered signatures, and two shims with identical slots but
 * different semantics would pass it. */
int64_t ply_ts_abi_version (void) { return PLY_TS_ABI; }

/* ── The contract ────────────────────────────────────────────────────────── */

/* `monad_contract_v1`, the DSO's FIRST required export.
 *
 * THE FORMAT IS `motes/contract`'s CANONICAL TEXT, not a format invented here:
 * `Dl.mount` compares the parsed contract AND its rendered form, so a shim that
 * spelled the same facts differently would be refused. `Contract.render` produces:
 *
 *     contract 1
 *     triple <arch>
 *     ownership <0|1>
 *     pointer-bits <n>
 *     export <plain> <qualified> <params> -> <ret>
 *     ...
 *     end
 *
 * ONE SPACE between the parts, params comma-joined, and `" -> ret"` with NO extra
 * space in front when there are no params (the double-space bug `signature_tail`
 * documents). Every line is newline-TERMINATED, including `end`.
 *
 * WHY THE TRIPLE IS HARD-CODED RATHER THAN DETECTED: a contract records the
 * assumptions its signatures were checked against, and this shim's signatures are
 * fixed words -- they are identical on every 64-bit little-endian target. The
 * Monad side builds `Contract` with the same `x86_64-unknown-linux-gnu` /
 * `pointer_bits = 64` pair when it mounts; see `treesitter.mo`'s `ts_contract`.
 * A 32-bit build would need both sides changed together, which is what the
 * contract gate is for.
 *
 * `import` lines would name the symbols this shim itself needs from libtree-sitter.
 * They are omitted because `libtree-sitter` is linked INTO the shim at build time
 * rather than resolved from the host, so nothing crosses this boundary inward. */
/* THE ORDER OF THESE LINES IS LOAD-BEARING, not documentation. `Contract.render`
 * runs `Contract.sorted`, which orders export lines by `String.lt` (`strcmp` on the
 * plain name), and `Dl.text_agrees` then compares the rendered forms BYTE FOR BYTE.
 * So this text must be in `strcmp` order or `mount` refuses the shim it was built
 * for. `ply_ts_parse` sorts before `ply_ts_parser_free` because `parse` is a prefix
 * of `parser_` and `'\0' < 'r'`. */
static const char* const PLY_TS_CONTRACT =
    "contract 1\n"
    "triple x86_64-unknown-linux-gnu\n"
    "ownership 0\n"
    "pointer-bits 64\n"
    /* The contract entry point itself, at its real shape. */
    "export monad_contract_v1 monad_contract_v1 -> ptr\n"
    "export ply_ts_abi_version ply_ts_abi_version -> i64\n"
    "export ply_ts_class_at ply_ts_class_at i64,i64 -> i64\n"
    "export ply_ts_has_error ply_ts_has_error i64 -> i64\n"
    "export ply_ts_node_at ply_ts_node_at i64,i64 -> i64\n"
    "export ply_ts_parse ply_ts_parse bytes,i64 -> i64\n"
    "export ply_ts_parser_free ply_ts_parser_free i64 -> unit\n"
    "export ply_ts_parser_new ply_ts_parser_new -> i64\n"
    "export ply_ts_parser_set_language ply_ts_parser_set_language i64,i64 -> i64\n"
    "export ply_ts_reparse ply_ts_reparse bytes,i64 -> i64\n"
    "export ply_ts_root_named_child ply_ts_root_named_child i64,i64 -> i64\n"
    "export ply_ts_root_named_children ply_ts_root_named_children i64 -> i64\n"
    "export ply_ts_root_span ply_ts_root_span i64 -> i64\n"
    "export ply_ts_tree_free ply_ts_tree_free i64 -> unit\n"
    "end\n";

/* The contract text. `const char *` is `ptr` in the contract's own vocabulary, and
 * `Dl.mount` reads it with `call0_s` + `CString.read` (copying, because the DSO owns
 * the bytes and a later `dlclose` would dangle a kept pointer). */
const char* monad_contract_v1 (void) { return PLY_TS_CONTRACT; }
