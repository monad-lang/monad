// The whole oak_ui stylesheet corpus: the 13 `Ui.css_*` raw strings, verbatim.
//
// `plans/library-ideas/css.md` Phase 2's gate is "the whole oak_ui sheet corpus parses --
// the 12 `Ui.css_*` strings extracted verbatim into `src/tests/fixtures/oak_ui_sheet.mo`
// -- and re-renders to a fixpoint". This is that file; the corpus is 13 strings at this
// tree, not 12, because `Ui.css_all` composes the others and is not itself a sheet.
//
// Kept as raw strings (`r#"..."#`) rather than escaped literals: the sheets are the input a
// browser sees, backslashes and quotes included, and an escape-per-byte copy is both harder
// to diff against `motes/oak_ui/src/` and one transcription slip away from testing the wrong
// bytes. Each sheet is its own def -- a `String.concat_list` of raw-string chunks -- and the
// chunker keeps every newline with the line it terminates and splits only at a space, so the
// join is byte-exact. `sheet_tests.mo` checks that against `Ui.css_*` rather than trusting it.

/// One `Ui.css_*` sheet, under the name oak_ui gives it.
pub struct OakSheet {
    name : String,
    source : String,
}

pub instance Copy OakSheet {
    def copy (s : OakSheet) : Pair OakSheet OakSheet := Pair.pair s s
}

/// A sheet under its oak_ui name.
///
/// A named builder rather than a bare `{ name := ..., source := ... }` at the one
/// call site that builds thirteen of them: a bare struct literal as a LIST
/// element (`[{ ... }, { ... }]`) is not checkable by the Rust host, which
/// infers a list literal's elements through `FromListLiteral.cons` instead of
/// checking them against the element type -- so the host reported `cannot
/// infer the type of { .. }` for this def while the self-hosted compiler
/// accepted it. This is the workaround AGENTS.md already prescribes, and the
/// shape `motes/css/src/value.mo`'s own `Component.ident`/`CssDecl.of` family
/// takes for the same reason; the element type is named here rather than
/// repeated thirteen times.
pub def OakSheet.of (name : String) (source : String) : OakSheet :=
    { name := name, source := source }

/// `Ui.css_base`, verbatim.
def css_base : String :=
    (String.concat_list
        [r#"
.oak-root, [data-theme] {
"#
            , r#"  background: var(--oak-bg); color: var(--oak-text);
"#
            , r#"  font-family: var(--oak-font-sans); font-size: var(--oak-font-size);
"#
            , r#"  line-height: var(--oak-line-height);
}
"#
            , r#"[class*="oak-"], [class*="oak-"]::before, [class*="oak-"]::after,
"#
            , r#".oak-root *, .oak-root *::before, .oak-root *::after,
"#
            , r#"[data-theme] *, [data-theme] *::before, [data-theme] *::after { box-sizing: "#
            , r#"border-box; }
"#
            , r#".oak-root :focus-visible, [data-theme] :focus-visible {
"#
            , r#"  outline: 2px solid var(--oak-focus); outline-offset: 2px;
}
.oak-sr-only {
"#
            , r#"  position: absolute; width: 1px; height: 1px; padding: 0; margin: -1px;
"#
            , r#"  overflow: hidden; clip: rect(0, 0, 0, 0); white-space: nowrap; border: 0;
}
"#
        ])

/// `Ui.css_reset`, verbatim.
def css_reset : String :=
    (String.concat_list
        [r#"
html, body { margin: 0; padding: 0; }
body {
"#
            , r#"  background: var(--oak-bg); color: var(--oak-text);
"#
            , r#"  font-family: var(--oak-font-sans); font-size: var(--oak-font-size);
"#
            , r#"  line-height: var(--oak-line-height); -webkit-font-smoothing: antialiased;
}
"#
        ])

/// `Ui.css_layout`, verbatim.
def css_layout : String :=
    (String.concat_list
        [r#"
.oak-stack { display: flex; flex-direction: column; }
"#
            , r#".oak-row { display: flex; flex-direction: row; align-items: center; }
"#
            , r#".oak-row--wrap, .oak-stack--wrap { flex-wrap: wrap; }
.oak-gap-0 { gap: 0; }
"#
            , r#".oak-gap-1 { gap: var(--oak-space); }
"#
            , r#".oak-gap-2 { gap: calc(var(--oak-space) * 2); }
"#
            , r#".oak-gap-3 { gap: calc(var(--oak-space) * 3); }
"#
            , r#".oak-gap-4 { gap: calc(var(--oak-space) * 4); }
"#
            , r#".oak-gap-5 { gap: calc(var(--oak-space) * 6); }
"#
            , r#".oak-gap-6 { gap: calc(var(--oak-space) * 8); }
"#
            , r#".oak-gap-7 { gap: calc(var(--oak-space) * 12); }
"#
            , r#".oak-gap-8 { gap: calc(var(--oak-space) * 16); }
"#
            , r#".oak-align-start { align-items: flex-start; }
"#
            , r#".oak-align-center { align-items: center; }
"#
            , r#".oak-align-end { align-items: flex-end; }
"#
            , r#".oak-align-stretch { align-items: stretch; }
"#
            , r#".oak-justify-start { justify-content: flex-start; }
"#
            , r#".oak-justify-center { justify-content: center; }
"#
            , r#".oak-justify-end { justify-content: flex-end; }
"#
            , r#".oak-justify-between { justify-content: space-between; }
"#
            , r#".oak-grid { display: grid; grid-template-columns: minmax(0, 1fr); }
"#
            , r#".oak-grid--auto { grid-template-columns: repeat(auto-fit, minmax(16rem, "#
            , r#"1fr)); }
"#
            , r#".oak-grid--cols-2 { grid-template-columns: repeat(2, minmax(0, 1fr)); }
"#
            , r#".oak-grid--cols-3 { grid-template-columns: repeat(3, minmax(0, 1fr)); }
"#
            , r#".oak-grid--cols-4 { grid-template-columns: repeat(4, minmax(0, 1fr)); }
"#
            , r#".oak-grid--cols-5 { grid-template-columns: repeat(5, minmax(0, 1fr)); }
"#
            , r#".oak-grid--cols-6 { grid-template-columns: repeat(6, minmax(0, 1fr)); }
"#
            , r#"@media (max-width: 640px) {
"#
            , r#"  .oak-grid--cols-2, .oak-grid--cols-3, .oak-grid--cols-4,
"#
            , r#"  .oak-grid--cols-5, .oak-grid--cols-6 { grid-template-columns: minmax(0, "#
            , r#"1fr); }
"#
            , r#"}
.oak-container {
"#
            , r#"  width: 100%; max-width: 72rem; margin-left: auto; margin-right: auto;
"#
            , r#"  padding-left: calc(var(--oak-space) * 4); padding-right: "#
            , r#"calc(var(--oak-space) * 4);
"#
            , r#"}
.oak-container--sm { max-width: 40rem; }
"#
            , r#".oak-container--lg { max-width: 90rem; }
"#
            , r#".oak-center { display: flex; align-items: center; justify-content: center; }
"#
            , r#".oak-spacer { flex: 1 1 auto; }
.oak-divider {
"#
            , r#"  border: 0; border-top: 1px solid var(--oak-border);
"#
            , r#"  margin: calc(var(--oak-space) * 3) 0; width: 100%;
}
.oak-shell {
"#
            , r#"  display: grid; min-height: 100vh;
"#
            , r#"  grid-template-columns: 16rem minmax(0, 1fr);
"#
            , r#"  grid-template-rows: auto 1fr auto;
"#
            , r#"  grid-template-areas: "header header" "sidebar main" "footer footer";
}
"#
            , r#".oak-shell--no-sidebar { grid-template-columns: minmax(0, 1fr); "#
            , r#"grid-template-areas: "header" "main" "footer"; }
"#
            , r#".oak-shell__header {
  grid-area: header; background: var(--oak-surface);
"#
            , r#"  border-bottom: 1px solid var(--oak-border);
}
.oak-shell__sidebar {
"#
            , r#"  grid-area: sidebar; background: var(--oak-surface);
"#
            , r#"  border-right: 1px solid var(--oak-border); overflow-y: auto;
}
"#
            , r#".oak-shell__main { grid-area: main; min-width: 0; padding: "#
            , r#"calc(var(--oak-space) * 6); }
"#
            , r#".oak-shell__footer {
  grid-area: footer; color: var(--oak-muted);
"#
            , r#"  border-top: 1px solid var(--oak-border); padding: calc(var(--oak-space) * "#
            , r#"4);
"#
            , r#"}
@media (max-width: 768px) {
"#
            , r#"  .oak-shell { grid-template-columns: minmax(0, 1fr); grid-template-areas: "#
            , r#""header" "main" "footer"; }
"#
            , r#"  .oak-shell__sidebar { display: none; }
"#
            , r#"  .oak-shell--nav-open .oak-shell__sidebar {
"#
            , r#"    display: block; position: fixed; top: 0; bottom: 0; left: 0; width: 80%;
"#
            , r#"    max-width: 20rem; z-index: 40; box-shadow: var(--oak-shadow-lg);
  }
}
"#
        ])

/// `Ui.css_typography`, verbatim.
def css_typography : String :=
    (String.concat_list
        [r#"
"#
            , r#".oak-heading { margin: 0; font-weight: 650; line-height: 1.25; color: "#
            , r#"var(--oak-text); }
"#
            , r#".oak-heading--1 { font-size: 2.25em; }
.oak-heading--2 { font-size: 1.75em; }
"#
            , r#".oak-heading--3 { font-size: 1.375em; }
"#
            , r#".oak-heading--4 { font-size: 1.125em; }
.oak-heading--5 { font-size: 1em; }
"#
            , r#".oak-heading--6 { font-size: 0.875em; text-transform: uppercase; "#
            , r#"letter-spacing: 0.04em; }
"#
            , r#".oak-text { margin: 0; }
.oak-text--sm { font-size: 0.875em; }
"#
            , r#".oak-text--lg { font-size: 1.125em; }
"#
            , r#".oak-text--muted { color: var(--oak-muted); }
"#
            , r#".oak-text--primary { color: var(--oak-primary); }
"#
            , r#".oak-text--success { color: var(--oak-success); }
"#
            , r#".oak-text--warning { color: var(--oak-warning); }
"#
            , r#".oak-text--danger { color: var(--oak-danger); }
"#
            , r#".oak-text--info { color: var(--oak-info); }
.oak-code {
"#
            , r#"  font-family: var(--oak-font-mono); font-size: 0.875em;
"#
            , r#"  background: var(--oak-surface-alt); border-radius: var(--oak-radius-sm);
"#
            , r#"  padding: 0.1em 0.35em;
}
.oak-code-block {
"#
            , r#"  font-family: var(--oak-font-mono); font-size: 0.875em; margin: 0;
"#
            , r#"  background: var(--oak-surface-alt); border: 1px solid var(--oak-border);
"#
            , r#"  border-radius: var(--oak-radius-md); padding: calc(var(--oak-space) * 3);
"#
            , r#"  overflow-x: auto; white-space: pre;
}
.oak-kbd {
"#
            , r#"  font-family: var(--oak-font-mono); font-size: 0.8em;
"#
            , r#"  border: 1px solid var(--oak-border-strong); border-bottom-width: 2px;
"#
            , r#"  border-radius: var(--oak-radius-sm); padding: 0.05em 0.4em;
"#
            , r#"  background: var(--oak-surface);
}
"#
            , r#".oak-link { color: var(--oak-primary); text-decoration: none; }
"#
            , r#".oak-link:hover { text-decoration: underline; }
"#
        ])

/// `Ui.css_tones`, verbatim.
def css_tones : String :=
    (String.concat_list
        [r#"
"#
            , r#".oak-tone-neutral { --ui-c: var(--oak-neutral); --ui-c-fg: "#
            , r#"var(--oak-neutral-fg); --ui-c-soft: var(--oak-neutral-soft); }
"#
            , r#".oak-tone-primary { --ui-c: var(--oak-primary); --ui-c-fg: "#
            , r#"var(--oak-primary-fg); --ui-c-soft: var(--oak-primary-soft); }
"#
            , r#".oak-tone-success { --ui-c: var(--oak-success); --ui-c-fg: "#
            , r#"var(--oak-success-fg); --ui-c-soft: var(--oak-success-soft); }
"#
            , r#".oak-tone-warning { --ui-c: var(--oak-warning); --ui-c-fg: "#
            , r#"var(--oak-warning-fg); --ui-c-soft: var(--oak-warning-soft); }
"#
            , r#".oak-tone-danger { --ui-c: var(--oak-danger); --ui-c-fg: "#
            , r#"var(--oak-danger-fg); --ui-c-soft: var(--oak-danger-soft); }
"#
            , r#".oak-tone-info { --ui-c: var(--oak-info); --ui-c-fg: var(--oak-info-fg); "#
            , r#"--ui-c-soft: var(--oak-info-soft); }
"#
        ])

/// `Ui.css_button`, verbatim.
def css_button : String :=
    (String.concat_list
        [r#"
.oak-btn {
"#
            , r#"  display: inline-flex; align-items: center; justify-content: center;
"#
            , r#"  gap: calc(var(--oak-space) * 2);
"#
            , r#"  font: inherit; font-weight: 550; font-size: 0.9375em; line-height: 1.2;
"#
            , r#"  padding: calc(var(--oak-space) * 2) calc(var(--oak-space) * 4);
"#
            , r#"  border-radius: var(--oak-radius-md); border: 1px solid var(--ui-c);
"#
            , r#"  background: var(--ui-c); color: var(--ui-c-fg);
"#
            , r#"  cursor: pointer; text-decoration: none; white-space: nowrap; user-select: "#
            , r#"none;
"#
            , r#"  transition: filter var(--oak-duration), background var(--oak-duration), "#
            , r#"box-shadow var(--oak-duration);
"#
            , r#"}
.oak-btn:hover { filter: brightness(1.08); }
"#
            , r#".oak-btn:active { filter: brightness(0.95); }
"#
            , r#".oak-btn:disabled, .oak-btn[aria-disabled="true"] { opacity: 0.55; cursor: "#
            , r#"not-allowed; filter: none; }
"#
            , r#".oak-btn--soft { background: var(--ui-c-soft); color: var(--ui-c); "#
            , r#"border-color: transparent; }
"#
            , r#".oak-btn--outline { background: transparent; color: var(--ui-c); }
"#
            , r#".oak-btn--outline:hover, .oak-btn--ghost:hover { background: "#
            , r#"var(--ui-c-soft); filter: none; }
"#
            , r#".oak-btn--ghost { background: transparent; color: var(--ui-c); border-color: "#
            , r#"transparent; }
"#
            , r#".oak-btn--plain {
"#
            , r#"  background: transparent; border-color: transparent; color: var(--ui-c);
"#
            , r#"  padding-left: 0; padding-right: 0;
}
"#
            , r#".oak-btn--plain:hover { text-decoration: underline; filter: none; }
"#
            , r#".oak-tone-neutral.oak-btn--outline, .oak-tone-neutral.oak-btn--ghost,
"#
            , r#".oak-tone-neutral.oak-btn--soft, .oak-tone-neutral.oak-btn--plain { color: "#
            , r#"var(--oak-text); }
"#
            , r#".oak-tone-neutral.oak-btn--outline { border-color: var(--oak-border-strong); "#
            , r#"}
"#
            , r#".oak-btn--sm { font-size: 0.8125em; padding: var(--oak-space) "#
            , r#"calc(var(--oak-space) * 3); border-radius: var(--oak-radius-sm); }
"#
            , r#".oak-btn--lg { font-size: 1.0625em; padding: calc(var(--oak-space) * 3) "#
            , r#"calc(var(--oak-space) * 6); }
"#
            , r#".oak-btn--full { display: flex; width: 100%; }
"#
            , r#".oak-btn--icon { padding: calc(var(--oak-space) * 2); aspect-ratio: 1; }
"#
            , r#".oak-btn--loading { cursor: progress; }
.oak-btn__spinner {
"#
            , r#"  width: 1em; height: 1em; border-radius: 50%;
"#
            , r#"  border: 2px solid currentColor; border-right-color: transparent;
"#
            , r#"  animation: oak-spin 0.7s linear infinite;
}
"#
            , r#"@keyframes oak-spin { to { transform: rotate(360deg); } }
"#
            , r#".oak-btn-group { display: inline-flex; }
"#
            , r#".oak-btn-group > .oak-btn { border-radius: 0; }
"#
            , r#".oak-btn-group > .oak-btn + .oak-btn { margin-left: -1px; }
"#
            , r#".oak-btn-group > .oak-btn:first-child { border-radius: var(--oak-radius-md) 0 "#
            , r#"0 var(--oak-radius-md); }
"#
            , r#".oak-btn-group > .oak-btn:last-child { border-radius: 0 var(--oak-radius-md) "#
            , r#"var(--oak-radius-md) 0; }
"#
            , r#".oak-icon { display: inline-block; width: 1em; text-align: center; "#
            , r#"line-height: 1; }
"#
        ])

/// `Ui.css_form`, verbatim.
def css_form : String :=
    (String.concat_list
        [r#"
"#
            , r#".oak-form { display: flex; flex-direction: column; gap: calc(var(--oak-space) "#
            , r#"* 4); }
"#
            , r#".oak-field { display: flex; flex-direction: column; gap: "#
            , r#"calc(var(--oak-space) * 1.5); }
"#
            , r#".oak-field__label { font-weight: 550; font-size: 0.9375em; }
"#
            , r#".oak-field__required { color: var(--oak-danger); margin-left: 0.25em; }
"#
            , r#".oak-field__help { margin: 0; font-size: 0.875em; color: var(--oak-muted); }
"#
            , r#".oak-field__error { margin: 0; font-size: 0.875em; color: var(--oak-danger); "#
            , r#"}
"#
            , r#".oak-input {
  font: inherit; font-size: 0.9375em; color: var(--oak-text);
"#
            , r#"  background: var(--oak-surface); border: 1px solid var(--oak-border-strong);
"#
            , r#"  border-radius: var(--oak-radius-md);
"#
            , r#"  padding: calc(var(--oak-space) * 2) calc(var(--oak-space) * 3);
"#
            , r#"  min-width: 0; transition: border-color var(--oak-duration), box-shadow "#
            , r#"var(--oak-duration);
"#
            , r#"}
.oak-input::placeholder { color: var(--oak-muted); }
"#
            , r#".oak-input:focus { outline: none; border-color: var(--oak-focus); box-shadow: "#
            , r#"0 0 0 3px var(--oak-primary-soft); }
"#
            , r#".oak-input:disabled { background: var(--oak-surface-alt); color: "#
            , r#"var(--oak-muted); cursor: not-allowed; }
"#
            , r#".oak-input[aria-invalid="true"] { border-color: var(--oak-danger); }
"#
            , r#".oak-input[aria-invalid="true"]:focus { box-shadow: 0 0 0 3px "#
            , r#"var(--oak-danger-soft); }
"#
            , r#".oak-input--sm { font-size: 0.8125em; padding: var(--oak-space) "#
            , r#"calc(var(--oak-space) * 2); }
"#
            , r#".oak-input--lg { font-size: 1.0625em; padding: calc(var(--oak-space) * 3) "#
            , r#"calc(var(--oak-space) * 4); }
"#
            , r#".oak-input--full { width: 100%; }
"#
            , r#".oak-input--textarea { min-height: 6em; resize: vertical; line-height: "#
            , r#"var(--oak-line-height); }
"#
            , r#".oak-input--select { cursor: pointer; }
"#
            , r#".oak-input--file { padding: calc(var(--oak-space) * 1.5); }
"#
            , r#".oak-check { display: inline-flex; align-items: center; gap: "#
            , r#"calc(var(--oak-space) * 2); cursor: pointer; }
"#
            , r#".oak-check__box { width: 1.1em; height: 1.1em; margin: 0; accent-color: "#
            , r#"var(--oak-primary); cursor: pointer; }
"#
            , r#".oak-check__box:disabled, .oak-check__box:disabled + .oak-check__label { "#
            , r#"cursor: not-allowed; opacity: 0.6; }
"#
            , r#".oak-check--switch .oak-check__box {
"#
            , r#"  appearance: none; -webkit-appearance: none; position: relative;
"#
            , r#"  width: 2.25em; height: 1.25em; border-radius: 999px;
"#
            , r#"  background: var(--oak-border-strong); transition: background "#
            , r#"var(--oak-duration);
"#
            , r#"}
.oak-check--switch .oak-check__box::after {
"#
            , r#"  content: ""; position: absolute; top: 0.125em; left: 0.125em;
"#
            , r#"  width: 1em; height: 1em; border-radius: 50%; background: "#
            , r#"var(--oak-surface);
"#
            , r#"  box-shadow: var(--oak-shadow-sm); transition: transform "#
            , r#"var(--oak-duration);
"#
            , r#"}
"#
            , r#".oak-check--switch .oak-check__box:checked { background: var(--oak-primary); "#
            , r#"}
"#
            , r#".oak-check--switch .oak-check__box:checked::after { transform: "#
            , r#"translateX(1em); }
"#
            , r#".oak-radio-group { display: flex; flex-direction: column; gap: "#
            , r#"calc(var(--oak-space) * 2); }
"#
            , r#".oak-range { width: 100%; accent-color: var(--oak-primary); }
"#
            , r#".oak-input-group { display: flex; align-items: stretch; }
"#
            , r#".oak-input-group > .oak-input { flex: 1 1 auto; border-radius: 0; }
"#
            , r#".oak-input-group > :first-child { border-top-left-radius: "#
            , r#"var(--oak-radius-md); border-bottom-left-radius: var(--oak-radius-md); }
"#
            , r#".oak-input-group > :last-child { border-top-right-radius: "#
            , r#"var(--oak-radius-md); border-bottom-right-radius: var(--oak-radius-md); }
"#
            , r#".oak-input-group__addon {
"#
            , r#"  display: flex; align-items: center; padding: 0 calc(var(--oak-space) * 3);
"#
            , r#"  background: var(--oak-surface-alt); border: 1px solid "#
            , r#"var(--oak-border-strong);
"#
            , r#"  color: var(--oak-muted); font-size: 0.9375em;
}
"#
            , r#".oak-input-group__addon:first-child { border-right: 0; }
"#
            , r#".oak-input-group__addon:last-child { border-left: 0; }
"#
        ])

/// `Ui.css_feedback`, verbatim.
def css_feedback : String :=
    (String.concat_list
        [r#"
.oak-alert {
"#
            , r#"  display: flex; align-items: flex-start; gap: calc(var(--oak-space) * 3);
"#
            , r#"  padding: calc(var(--oak-space) * 3) calc(var(--oak-space) * 4);
"#
            , r#"  border-radius: var(--oak-radius-md); border: 1px solid var(--ui-c);
"#
            , r#"  border-left-width: 4px; background: var(--ui-c-soft); color: "#
            , r#"var(--oak-text);
"#
            , r#"}
.oak-alert__content { flex: 1 1 auto; min-width: 0; }
"#
            , r#".oak-alert__title { display: block; color: var(--ui-c); margin-bottom: "#
            , r#"var(--oak-space); }
"#
            , r#".oak-dismiss { margin: calc(var(--oak-space) * -1) calc(var(--oak-space) * "#
            , r#"-1) 0 0; }
"#
            , r#".oak-badge {
"#
            , r#"  display: inline-flex; align-items: center; font-size: 0.75em; font-weight: "#
            , r#"600;
"#
            , r#"  line-height: 1; padding: 0.3em 0.6em; border-radius: 999px;
"#
            , r#"  background: var(--ui-c-soft); color: var(--ui-c); border: 1px solid "#
            , r#"transparent;
"#
            , r#"}
.oak-badge--solid { background: var(--ui-c); color: var(--ui-c-fg); }
"#
            , r#".oak-badge--outline { background: transparent; border-color: var(--ui-c); }
"#
            , r#".oak-badge--sm { font-size: 0.6875em; }
"#
            , r#".oak-badge--lg { font-size: 0.875em; }
"#
            , r#".oak-tone-neutral.oak-badge, .oak-tone-neutral.oak-tag { color: "#
            , r#"var(--oak-text); }
"#
            , r#".oak-tag {
"#
            , r#"  display: inline-flex; align-items: center; gap: var(--oak-space);
"#
            , r#"  font-size: 0.875em; padding: 0.15em 0.25em 0.15em 0.65em; border-radius: "#
            , r#"var(--oak-radius-sm);
"#
            , r#"  background: var(--ui-c-soft); color: var(--ui-c); border: 1px solid "#
            , r#"transparent;
"#
            , r#"}
.oak-tag--solid { background: var(--ui-c); color: var(--ui-c-fg); }
"#
            , r#".oak-tag--outline { background: transparent; border-color: var(--ui-c); }
"#
            , r#".oak-tag .oak-dismiss { margin: 0; padding: 0 var(--oak-space); }
"#
            , r#".oak-spinner {
"#
            , r#"  display: inline-block; width: 1.25em; height: 1.25em; border-radius: 50%;
"#
            , r#"  border: 2px solid var(--oak-border); border-top-color: var(--ui-c);
"#
            , r#"  animation: oak-spin 0.7s linear infinite; vertical-align: middle;
}
"#
            , r#".oak-spinner--sm { width: 0.875em; height: 0.875em; }
"#
            , r#".oak-spinner--lg { width: 2em; height: 2em; border-width: 3px; }
"#
            , r#".oak-progress {
"#
            , r#"  appearance: none; -webkit-appearance: none; width: 100%; height: 0.5em;
"#
            , r#"  border: 0; border-radius: 999px; background: var(--oak-surface-alt); "#
            , r#"overflow: hidden;
"#
            , r#"  color: var(--ui-c);
}
"#
            , r#".oak-progress::-webkit-progress-bar { background: var(--oak-surface-alt); }
"#
            , r#".oak-progress::-webkit-progress-value { background: var(--ui-c); "#
            , r#"border-radius: 999px; }
"#
            , r#".oak-progress::-moz-progress-bar { background: var(--ui-c); border-radius: "#
            , r#"999px; }
"#
            , r#".oak-progress--sm { height: 0.25em; }
.oak-progress--lg { height: 0.875em; }
"#
            , r#".oak-skeleton { display: flex; flex-direction: column; gap: "#
            , r#"calc(var(--oak-space) * 2); }
"#
            , r#".oak-skeleton__line {
  height: 0.875em; border-radius: var(--oak-radius-sm);
"#
            , r#"  background: linear-gradient(90deg, var(--oak-surface-alt) 25%, "#
            , r#"var(--oak-border) 50%, var(--oak-surface-alt) 75%);
"#
            , r#"  background-size: 200% 100%; animation: oak-shimmer 1.4s ease-in-out "#
            , r#"infinite;
"#
            , r#"}
.oak-skeleton__line:last-child { width: 60%; }
"#
            , r#"@keyframes oak-shimmer { from { background-position: 200% 0; } to { "#
            , r#"background-position: -200% 0; } }
"#
            , r#"@media (prefers-reduced-motion: reduce) {
"#
            , r#"  .oak-skeleton__line, .oak-spinner, .oak-btn__spinner { animation-duration: "#
            , r#"3s; }
"#
            , r#"}
.oak-empty {
"#
            , r#"  display: flex; flex-direction: column; align-items: center; text-align: "#
            , r#"center;
"#
            , r#"  gap: calc(var(--oak-space) * 2); padding: calc(var(--oak-space) * 10) "#
            , r#"calc(var(--oak-space) * 4);
"#
            , r#"  border: 1px dashed var(--oak-border-strong); border-radius: "#
            , r#"var(--oak-radius-lg);
"#
            , r#"}
.oak-empty__title { margin: 0; font-weight: 600; font-size: 1.125em; }
"#
            , r#".oak-empty__description { margin: 0; color: var(--oak-muted); max-width: "#
            , r#"32rem; }
"#
            , r#".oak-empty__actions { display: flex; gap: calc(var(--oak-space) * 2); "#
            , r#"margin-top: calc(var(--oak-space) * 2); }
"#
            , r#".oak-toasts {
"#
            , r#"  position: fixed; right: calc(var(--oak-space) * 4); bottom: "#
            , r#"calc(var(--oak-space) * 4);
"#
            , r#"  z-index: 60; display: flex; flex-direction: column; gap: "#
            , r#"calc(var(--oak-space) * 2);
"#
            , r#"  width: min(24rem, calc(100vw - var(--oak-space) * 8));
}
.oak-toast {
"#
            , r#"  display: flex; align-items: flex-start; gap: calc(var(--oak-space) * 2);
"#
            , r#"  padding: calc(var(--oak-space) * 3); border-radius: var(--oak-radius-md);
"#
            , r#"  background: var(--oak-surface); color: var(--oak-text);
"#
            , r#"  border: 1px solid var(--oak-border); border-left: 4px solid var(--ui-c);
"#
            , r#"  box-shadow: var(--oak-shadow-md);
}
"#
            , r#".oak-toast__content { flex: 1 1 auto; min-width: 0; }
"#
            , r#".oak-toast__title { display: block; }
"#
            , r#".oak-toast__body { margin: 0; color: var(--oak-muted); font-size: 0.9375em; }
"#
        ])

/// `Ui.css_data`, verbatim.
def css_data : String :=
    (String.concat_list
        [r#"
.oak-card {
"#
            , r#"  background: var(--oak-surface); border: 1px solid var(--oak-border);
"#
            , r#"  border-radius: var(--oak-radius-lg); box-shadow: var(--oak-shadow-sm); "#
            , r#"overflow: hidden;
"#
            , r#"}
"#
            , r#".oak-card__header, .oak-card__footer { padding: calc(var(--oak-space) * 3) "#
            , r#"calc(var(--oak-space) * 4); }
"#
            , r#".oak-card__header { border-bottom: 1px solid var(--oak-border); font-weight: "#
            , r#"600; }
"#
            , r#".oak-card__footer { border-top: 1px solid var(--oak-border); background: "#
            , r#"var(--oak-surface-alt); }
"#
            , r#".oak-card__body { padding: calc(var(--oak-space) * 4); }
.oak-dl {
"#
            , r#"  display: grid; grid-template-columns: minmax(8rem, max-content) 1fr;
"#
            , r#"  gap: calc(var(--oak-space) * 2) calc(var(--oak-space) * 6); margin: 0;
}
"#
            , r#".oak-dl__term { color: var(--oak-muted); }
.oak-dl__detail { margin: 0; }
"#
            , r#".oak-list {
  list-style: none; margin: 0; padding: 0;
"#
            , r#"  border: 1px solid var(--oak-border); border-radius: var(--oak-radius-md);
"#
            , r#"  background: var(--oak-surface);
}
"#
            , r#".oak-list__item { padding: calc(var(--oak-space) * 3) calc(var(--oak-space) * "#
            , r#"4); }
"#
            , r#".oak-list__item + .oak-list__item { border-top: 1px solid var(--oak-border); "#
            , r#"}
"#
            , r#".oak-avatar {
"#
            , r#"  display: inline-flex; align-items: center; justify-content: center; flex: "#
            , r#"none;
"#
            , r#"  width: 2.5em; height: 2.5em; border-radius: 50%; object-fit: cover;
"#
            , r#"  background: var(--ui-c-soft); color: var(--ui-c); font-weight: 600; "#
            , r#"font-size: 0.875em;
"#
            , r#"  text-transform: uppercase;
}
"#
            , r#".oak-tone-neutral.oak-avatar { color: var(--oak-text); }
"#
            , r#".oak-avatar--sm { width: 1.75em; height: 1.75em; font-size: 0.75em; }
"#
            , r#".oak-avatar--lg { width: 3.5em; height: 3.5em; font-size: 1.125em; }
"#
            , r#".oak-stat { display: flex; flex-direction: column; gap: var(--oak-space); }
"#
            , r#".oak-stat__label { color: var(--oak-muted); font-size: 0.875em; }
"#
            , r#".oak-stat__value { font-size: 1.75em; font-weight: 650; line-height: 1.1; }
"#
            , r#".oak-stat__delta { font-size: 0.875em; font-weight: 600; color: var(--ui-c, "#
            , r#"var(--oak-muted)); }
"#
            , r#".oak-table-wrap {
  overflow-x: auto; border: 1px solid var(--oak-border);
"#
            , r#"  border-radius: var(--oak-radius-md); background: var(--oak-surface);
}
"#
            , r#".oak-table { width: 100%; border-collapse: collapse; font-size: 0.9375em; }
"#
            , r#".oak-table__caption { caption-side: top; text-align: left; font-weight: 600; "#
            , r#"padding: calc(var(--oak-space) * 3) calc(var(--oak-space) * 4); }
"#
            , r#".oak-table__th, .oak-table__td {
"#
            , r#"  text-align: left; padding: calc(var(--oak-space) * 2.5) "#
            , r#"calc(var(--oak-space) * 4);
"#
            , r#"  border-bottom: 1px solid var(--oak-border); vertical-align: middle;
}
"#
            , r#".oak-table__th { font-weight: 600; color: var(--oak-muted); background: "#
            , r#"var(--oak-surface-alt); white-space: nowrap; }
"#
            , r#".oak-table__row:last-child .oak-table__td { border-bottom: 0; }
"#
            , r#".oak-table__cell--end { text-align: right; font-variant-numeric: "#
            , r#"tabular-nums; }
"#
            , r#".oak-table__cell--center { text-align: center; }
.oak-table__sort {
"#
            , r#"  display: inline-flex; align-items: center; gap: var(--oak-space);
"#
            , r#"  font: inherit; color: inherit; background: none; border: 0; padding: 0; "#
            , r#"cursor: pointer;
"#
            , r#"}
.oak-table__sort:hover { color: var(--oak-text); }
"#
            , r#".oak-table--sm .oak-table__th, .oak-table--sm .oak-table__td { padding: "#
            , r#"var(--oak-space) calc(var(--oak-space) * 3); }
"#
            , r#".oak-table--striped .oak-table__row:nth-child(even) { background: "#
            , r#"var(--oak-surface-alt); }
"#
            , r#".oak-table--hover .oak-table__row:hover { background: "#
            , r#"var(--oak-primary-soft); }
"#
            , r#".oak-table--sticky .oak-table__th { position: sticky; top: 0; z-index: 1; }
"#
        ])

/// `Ui.css_graph`, verbatim.
def css_graph : String :=
    (String.concat_list
        [r#"
.oak-graph {
  position: relative; min-height: 20rem; height: 100%;
"#
            , r#"  border: 1px solid var(--oak-border); border-radius: var(--oak-radius-md);
"#
            , r#"  background: var(--oak-surface-alt); overflow: hidden;
}
"#
            , r#".oak-graph__canvas { display: block; width: 100%; height: 100%; touch-action: "#
            , r#"none; user-select: none; }
"#
            , r#".oak-graph__fit { overflow: visible; }
"#
            , r#".oak-graph__surface { fill: transparent; cursor: grab; }
"#
            , r#".oak-graph--dragging .oak-graph__surface { cursor: grabbing; }
"#
            , r#".oak-graph__toolbar {
"#
            , r#"  position: absolute; top: calc(var(--oak-space) * 2); right: "#
            , r#"calc(var(--oak-space) * 2);
"#
            , r#"  display: flex; align-items: center; gap: var(--oak-space);
"#
            , r#"  background: var(--oak-surface); border: 1px solid var(--oak-border);
"#
            , r#"  border-radius: var(--oak-radius-sm); box-shadow: var(--oak-shadow-sm); "#
            , r#"padding: 2px;
"#
            , r#"}
.oak-graph__tool {
"#
            , r#"  min-width: 1.75rem; height: 1.75rem; border: 0; border-radius: "#
            , r#"var(--oak-radius-sm);
"#
            , r#"  background: transparent; color: var(--oak-text); font: inherit; cursor: "#
            , r#"pointer;
"#
            , r#"}
.oak-graph__tool:hover { background: var(--oak-neutral-soft); }
"#
            , r#".oak-graph__tool:focus-visible { outline: 2px solid var(--oak-focus); "#
            , r#"outline-offset: 1px; }
"#
            , r#".oak-graph__zoom { min-width: 3rem; text-align: center; font-size: 0.8125em; "#
            , r#"color: var(--oak-muted); }
"#
            , r#".oak-graph__group > rect { fill: var(--oak-surface); stroke: "#
            , r#"var(--oak-border-strong); stroke-width: 1; }
"#
            , r#".oak-graph__group--depth-1 > rect { fill: var(--oak-surface-alt); stroke: "#
            , r#"var(--oak-border); }
"#
            , r#".oak-graph__group--depth-2 > rect, .oak-graph__group--depth-3 > rect { fill: "#
            , r#"var(--oak-surface);
"#
            , r#"  stroke: var(--oak-border); stroke-dasharray: 4 3; }
"#
            , r#".oak-graph__group--selected > rect { stroke: var(--oak-primary); "#
            , r#"stroke-width: 2; }
"#
            , r#".oak-graph__group-label {
"#
            , r#"  fill: var(--oak-muted); font-size: 11px; font-weight: 600; font-family: "#
            , r#"var(--oak-font-mono); cursor: pointer;
"#
            , r#"}
"#
            , r#".oak-graph__edge { fill: none; stroke: var(--oak-border-strong); opacity: "#
            , r#"0.75; }
"#
            , r#".oak-graph__edge--active { stroke: var(--oak-primary); opacity: 1; }
"#
            , r#".oak-graph__edge--dim { opacity: 0.12; }
"#
            , r#".oak-graph__arrow { fill: var(--oak-border-strong); }
"#
            , r#".oak-graph__node { cursor: pointer; outline: none; }
"#
            , r#".oak-graph__node > rect { fill: var(--oak-surface); stroke: "#
            , r#"var(--oak-border-strong); stroke-width: 1; }
"#
            , r#".oak-graph__node > text { fill: var(--oak-text); font-size: 12px; "#
            , r#"font-family: var(--oak-font-mono);
"#
            , r#"  pointer-events: none; }
"#
            , r#".oak-graph__node:hover > rect { stroke: var(--oak-primary); }
"#
            , r#".oak-graph__node:focus-visible > rect { stroke: var(--oak-focus); "#
            , r#"stroke-width: 3; }
"#
            , r#".oak-graph__node--match > rect { fill: var(--oak-warning-soft); stroke: "#
            , r#"var(--oak-warning); }
"#
            , r#".oak-graph__node--selected > rect { fill: var(--oak-primary-soft); stroke: "#
            , r#"var(--oak-primary); stroke-width: 2; }
"#
            , r#".oak-graph__node--dim { opacity: 0.3; }
"#
        ])

/// `Ui.css_nav`, verbatim.
def css_nav : String :=
    (String.concat_list
        [r#"
.oak-navbar {
"#
            , r#"  display: flex; align-items: center; gap: calc(var(--oak-space) * 4); "#
            , r#"flex-wrap: wrap;
"#
            , r#"  padding: calc(var(--oak-space) * 2) calc(var(--oak-space) * 4);
"#
            , r#"  background: var(--oak-surface); border-bottom: 1px solid var(--oak-border);
"#
            , r#"}
"#
            , r#".oak-navbar__brand { display: flex; align-items: center; gap: "#
            , r#"calc(var(--oak-space) * 2); font-weight: 650; }
"#
            , r#".oak-navbar__links { display: flex; align-items: center; gap: "#
            , r#"var(--oak-space); flex: 1 1 auto; }
"#
            , r#".oak-navbar__actions { display: flex; align-items: center; gap: "#
            , r#"calc(var(--oak-space) * 2); }
"#
            , r#".oak-navbar__toggle { display: none; margin-left: auto; }
.oak-navbar__link {
"#
            , r#"  color: var(--oak-muted); text-decoration: none; font-weight: 500;
"#
            , r#"  padding: calc(var(--oak-space) * 1.5) calc(var(--oak-space) * 3); "#
            , r#"border-radius: var(--oak-radius-md);
"#
            , r#"}
"#
            , r#".oak-navbar__link:hover { color: var(--oak-text); background: "#
            , r#"var(--oak-surface-alt); }
"#
            , r#".oak-navbar__link--active { color: var(--oak-text); background: "#
            , r#"var(--oak-surface-alt); }
"#
            , r#"@media (max-width: 768px) {
  .oak-navbar__toggle { display: inline-flex; }
"#
            , r#"  .oak-navbar__links, .oak-navbar__actions { display: none; flex-basis: 100%; "#
            , r#"}
"#
            , r#"  .oak-navbar--open .oak-navbar__links { display: flex; flex-direction: "#
            , r#"column; align-items: stretch; }
"#
            , r#"  .oak-navbar--open .oak-navbar__actions { display: flex; }
}
"#
            , r#".oak-tabs__list {
  display: flex; gap: var(--oak-space); overflow-x: auto;
"#
            , r#"  box-shadow: inset 0 -1px 0 var(--oak-border);
}
.oak-tabs__tab {
"#
            , r#"  font: inherit; font-weight: 500; color: var(--oak-muted); background: none; "#
            , r#"border: 0;
"#
            , r#"  border-bottom: 2px solid transparent; cursor: pointer; white-space: nowrap;
"#
            , r#"  padding: calc(var(--oak-space) * 2) calc(var(--oak-space) * 3);
}
"#
            , r#".oak-tabs__tab:hover { color: var(--oak-text); }
"#
            , r#".oak-tabs__tab--active { color: var(--oak-primary); border-bottom-color: "#
            , r#"var(--oak-primary); }
"#
            , r#".oak-tabs__panel { padding: calc(var(--oak-space) * 4) 0; }
"#
            , r#".oak-breadcrumbs__list { display: flex; flex-wrap: wrap; list-style: none; "#
            , r#"margin: 0; padding: 0; font-size: 0.875em; }
"#
            , r#".oak-breadcrumbs__item { color: var(--oak-muted); }
"#
            , r#".oak-breadcrumbs__item + .oak-breadcrumbs__item::before { content: "/"; "#
            , r#"margin: 0 calc(var(--oak-space) * 2); color: var(--oak-border-strong); }
"#
            , r#".oak-breadcrumbs__item [aria-current] { color: var(--oak-text); font-weight: "#
            , r#"500; }
"#
            , r#".oak-pagination__list { display: flex; align-items: center; gap: "#
            , r#"var(--oak-space); list-style: none; margin: 0; padding: 0; }
"#
            , r#".oak-pagination__page, .oak-pagination__step {
"#
            , r#"  font: inherit; min-width: 2.25em; height: 2.25em; padding: 0 "#
            , r#"calc(var(--oak-space) * 2);
"#
            , r#"  background: var(--oak-surface); color: var(--oak-text); cursor: pointer;
"#
            , r#"  border: 1px solid var(--oak-border); border-radius: var(--oak-radius-md);
}
"#
            , r#".oak-pagination__page:hover, .oak-pagination__step:hover { background: "#
            , r#"var(--oak-surface-alt); }
"#
            , r#".oak-pagination__page--current { background: var(--oak-primary); "#
            , r#"border-color: var(--oak-primary); color: var(--oak-primary-fg); }
"#
            , r#".oak-pagination__page--current:hover { background: var(--oak-primary); }
"#
            , r#".oak-pagination__step:disabled { opacity: 0.5; cursor: not-allowed; }
"#
            , r#".oak-pagination__gap { color: var(--oak-muted); padding: 0 var(--oak-space); "#
            , r#"}
"#
            , r#".oak-sidenav { display: flex; flex-direction: column; gap: "#
            , r#"calc(var(--oak-space) * 4); padding: calc(var(--oak-space) * 3); }
"#
            , r#".oak-sidenav__title {
"#
            , r#"  margin: 0 0 var(--oak-space) 0; padding: 0 calc(var(--oak-space) * 3);
"#
            , r#"  font-size: 0.75em; font-weight: 600; text-transform: uppercase; "#
            , r#"letter-spacing: 0.05em; color: var(--oak-muted);
"#
            , r#"}
"#
            , r#".oak-sidenav__list { list-style: none; margin: 0; padding: 0; display: flex; "#
            , r#"flex-direction: column; gap: 2px; }
"#
            , r#".oak-sidenav__link {
"#
            , r#"  display: block; padding: calc(var(--oak-space) * 1.5) calc(var(--oak-space) "#
            , r#"* 3);
"#
            , r#"  border-radius: var(--oak-radius-md); color: var(--oak-text); "#
            , r#"text-decoration: none; font-size: 0.9375em;
"#
            , r#"}
.oak-sidenav__link:hover { background: var(--oak-surface-alt); }
"#
            , r#".oak-sidenav__link--active { background: var(--oak-primary-soft); color: "#
            , r#"var(--oak-primary); font-weight: 550; }
"#
            , r#".oak-steps { display: flex; list-style: none; margin: 0; padding: 0; gap: "#
            , r#"calc(var(--oak-space) * 2); }
"#
            , r#".oak-steps__step { display: flex; align-items: center; gap: "#
            , r#"calc(var(--oak-space) * 2); flex: 1 1 0; color: var(--oak-muted); }
"#
            , r#".oak-steps__step + .oak-steps__step::before { content: ""; flex: 0 0 "#
            , r#"calc(var(--oak-space) * 6); height: 1px; background: "#
            , r#"var(--oak-border-strong); }
"#
            , r#".oak-steps__marker {
"#
            , r#"  display: inline-flex; align-items: center; justify-content: center; flex: "#
            , r#"none;
"#
            , r#"  width: 1.75em; height: 1.75em; border-radius: 50%; font-size: 0.875em; "#
            , r#"font-weight: 600;
"#
            , r#"  border: 2px solid var(--oak-border-strong);
}
"#
            , r#".oak-steps__step--current { color: var(--oak-text); font-weight: 550; }
"#
            , r#".oak-steps__step--current .oak-steps__marker { border-color: "#
            , r#"var(--oak-primary); color: var(--oak-primary); }
"#
            , r#".oak-steps__step--done .oak-steps__marker { background: var(--oak-primary); "#
            , r#"border-color: var(--oak-primary); color: var(--oak-primary-fg); }
"#
        ])

/// `Ui.css_disclosure`, verbatim.
def css_disclosure : String :=
    (String.concat_list
        [r#"
"#
            , r#".oak-accordion { border: 1px solid var(--oak-border); border-radius: "#
            , r#"var(--oak-radius-md); background: var(--oak-surface); }
"#
            , r#".oak-accordion__item + .oak-accordion__item { border-top: 1px solid "#
            , r#"var(--oak-border); }
"#
            , r#".oak-accordion__heading { margin: 0; font-size: 1em; }
"#
            , r#".oak-accordion__trigger {
"#
            , r#"  display: flex; width: 100%; align-items: center; justify-content: "#
            , r#"space-between;
"#
            , r#"  font: inherit; font-weight: 550; color: var(--oak-text); background: none; "#
            , r#"border: 0; cursor: pointer;
"#
            , r#"  padding: calc(var(--oak-space) * 3) calc(var(--oak-space) * 4); text-align: "#
            , r#"left;
"#
            , r#"}
.oak-accordion__trigger:hover { background: var(--oak-surface-alt); }
"#
            , r#".oak-accordion__panel { padding: 0 calc(var(--oak-space) * 4) "#
            , r#"calc(var(--oak-space) * 4); }
"#
            , r#".oak-details { border: 1px solid var(--oak-border); border-radius: "#
            , r#"var(--oak-radius-md); background: var(--oak-surface); }
"#
            , r#".oak-details__summary { cursor: pointer; font-weight: 550; padding: "#
            , r#"calc(var(--oak-space) * 3) calc(var(--oak-space) * 4); }
"#
            , r#".oak-details__body { padding: 0 calc(var(--oak-space) * 4) "#
            , r#"calc(var(--oak-space) * 4); }
"#
        ])

/// `Ui.css_overlay`, verbatim.
def css_overlay : String :=
    (String.concat_list
        [r#"
"#
            , r#".oak-overlay { position: fixed; inset: 0; z-index: 50; display: flex; "#
            , r#"align-items: center; justify-content: center; padding: calc(var(--oak-space) "#
            , r#"* 4); }
"#
            , r#".oak-backdrop { position: absolute; inset: 0; background: "#
            , r#"var(--oak-backdrop); animation: oak-fade var(--oak-duration) ease-out; }
"#
            , r#".oak-modal, .oak-drawer {
"#
            , r#"  position: relative; display: flex; flex-direction: column; max-height: "#
            , r#"calc(100vh - var(--oak-space) * 8);
"#
            , r#"  background: var(--oak-surface); color: var(--oak-text); box-shadow: "#
            , r#"var(--oak-shadow-lg);
"#
            , r#"}
"#
            , r#".oak-modal { width: min(32rem, 100%); border-radius: var(--oak-radius-lg); "#
            , r#"animation: oak-rise var(--oak-duration) ease-out; }
"#
            , r#".oak-modal--sm { width: min(24rem, 100%); }
"#
            , r#".oak-modal--lg { width: min(48rem, 100%); }
"#
            , r#".oak-drawer { position: absolute; top: 0; bottom: 0; right: 0; width: "#
            , r#"min(24rem, 90%); max-height: none; }
"#
            , r#".oak-drawer--start { right: auto; left: 0; }
"#
            , r#".oak-drawer--lg { width: min(40rem, 95%); }
.oak-dialog__header {
"#
            , r#"  display: flex; align-items: center; justify-content: space-between; gap: "#
            , r#"calc(var(--oak-space) * 3);
"#
            , r#"  padding: calc(var(--oak-space) * 4) calc(var(--oak-space) * 4) "#
            , r#"calc(var(--oak-space) * 2) calc(var(--oak-space) * 5);
"#
            , r#"}
.oak-dialog__title { margin: 0; font-size: 1.125em; font-weight: 650; }
"#
            , r#".oak-dialog__body { padding: calc(var(--oak-space) * 2) calc(var(--oak-space) "#
            , r#"* 5) calc(var(--oak-space) * 4); overflow-y: auto; }
"#
            , r#".oak-dialog__footer {
"#
            , r#"  display: flex; justify-content: flex-end; gap: calc(var(--oak-space) * 2);
"#
            , r#"  padding: calc(var(--oak-space) * 3) calc(var(--oak-space) * 5);
"#
            , r#"  border-top: 1px solid var(--oak-border); background: "#
            , r#"var(--oak-surface-alt);
"#
            , r#"  border-radius: 0 0 var(--oak-radius-lg) var(--oak-radius-lg);
}
"#
            , r#"@keyframes oak-fade { from { opacity: 0; } }
"#
            , r#"@keyframes oak-rise { from { opacity: 0; transform: translateY(8px); } }
"#
            , r#".oak-menu, .oak-popover { position: relative; display: inline-block; }
"#
            , r#".oak-menu__panel, .oak-popover__panel {
"#
            , r#"  position: absolute; top: calc(100% + var(--oak-space)); left: 0; z-index: "#
            , r#"30; min-width: 12rem;
"#
            , r#"  background: var(--oak-surface); border: 1px solid var(--oak-border);
"#
            , r#"  border-radius: var(--oak-radius-md); box-shadow: var(--oak-shadow-md);
}
"#
            , r#".oak-menu__panel { display: flex; flex-direction: column; padding: "#
            , r#"var(--oak-space); }
"#
            , r#".oak-popover__panel { padding: calc(var(--oak-space) * 3); min-width: 16rem; "#
            , r#"}
"#
            , r#".oak-menu__item {
"#
            , r#"  font: inherit; text-align: left; color: var(--oak-text); background: none; "#
            , r#"border: 0; cursor: pointer;
"#
            , r#"  padding: calc(var(--oak-space) * 2) calc(var(--oak-space) * 3); "#
            , r#"border-radius: var(--oak-radius-sm);
"#
            , r#"}
"#
            , r#".oak-menu__item:hover, .oak-menu__item:focus-visible { background: "#
            , r#"var(--oak-surface-alt); }
"#
            , r#".oak-menu__item--danger { color: var(--oak-danger); }
"#
            , r#".oak-menu__divider { height: 1px; background: var(--oak-border); margin: "#
            , r#"var(--oak-space) 0; }
"#
            , r#".oak-tooltip { position: relative; display: inline-flex; }
"#
            , r#".oak-tooltip__bubble {
"#
            , r#"  position: absolute; bottom: calc(100% + var(--oak-space) * 2); left: 50%; "#
            , r#"transform: translateX(-50%);
"#
            , r#"  z-index: 40; pointer-events: none; white-space: nowrap; font-size: "#
            , r#"0.8125em;
"#
            , r#"  padding: var(--oak-space) calc(var(--oak-space) * 2); border-radius: "#
            , r#"var(--oak-radius-sm);
"#
            , r#"  background: var(--oak-text); color: var(--oak-bg); opacity: 0; transition: "#
            , r#"opacity var(--oak-duration);
"#
            , r#"}
"#
            , r#".oak-tooltip:hover .oak-tooltip__bubble, .oak-tooltip:focus-within "#
            , r#".oak-tooltip__bubble { opacity: 1; }
"#
            , r#"@media (prefers-reduced-motion: reduce) {
"#
            , r#"  .oak-backdrop, .oak-modal { animation: none; }
}
"#
        ])

/// Every sheet `motes/oak_ui/src/css*.mo` declares, in source order.
pub def oak_ui_sheets : List OakSheet :=
    [
        OakSheet.of "css_base" css_base,
        OakSheet.of "css_reset" css_reset,
        OakSheet.of "css_layout" css_layout,
        OakSheet.of "css_typography" css_typography,
        OakSheet.of "css_tones" css_tones,
        OakSheet.of "css_button" css_button,
        OakSheet.of "css_form" css_form,
        OakSheet.of "css_feedback" css_feedback,
        OakSheet.of "css_data" css_data,
        OakSheet.of "css_graph" css_graph,
        OakSheet.of "css_nav" css_nav,
        OakSheet.of "css_disclosure" css_disclosure,
        OakSheet.of "css_overlay" css_overlay
    ]
