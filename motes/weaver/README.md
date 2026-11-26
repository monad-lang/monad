# weaver

The interactive coding agent built on shuttle's harness: a slash-command
loop, a mode-based approval policy, settings persistence, and a terminal
UI over `motes/tui` -- auto-detected when stdin is a tty, with a
line-based fallback (`dumb.mo`) for everything else (piped input,
scripts, a non-tty CI run).

## Building and running

```bash
monad run motes/weaver/src/main.mo -- --provider ollama --model qwen3:latest
monad build motes/weaver/src/main.mo -o ./weaver
```

```
usage: weaver [OPTIONS]
  -p, --provider <VALUE>   provider preset: ollama | mistral | openrouter |
                           anthropic | mock            (default: ollama)
  -m, --model <VALUE>      default: the provider's preferred model;
                           /model lists what the API actually serves
      --max-turns <VALUE>  total model-call budget (default 500, across a
                           save/resume); a non-number is a usage error
      --plan <VALUE>       load a stored plan (its /plans number, slug, or path)
      --mode <VALUE>       start in manual | plan | allow_edit | auto
                           (default: the settings' mode, else manual)
  -r, --resume <VALUE>     open a session id, a session directory, or a
                           /save checkpoint
      --continue           resume the newest session under the session root
      --no-color           disable the palette in both UIs (NO_COLOR works too)
      --mcp <VALUE>        mount an MCP server executable (repeatable)
  -h, --help               print help
  -V, --version            print version
```

The options are declared once with `#[derive Cli]` (`src/cli.mo`, spec and
accessors in `src/cli_spec.mo`), so they take long and short spellings,
`--flag=value`, and typed values; a usage error prints the message plus
usage and exits 2, while `--help`/`--version` exit 0. Weaver's hand-rolled
parser (`src/main.mo`) is gone. Every flag overrides the settings files;
see below. The session ends on
EOF, `/quit` or a crashed loop, and the mounted MCP servers are disposed
on every one of those paths.

## Architecture

```
policy.mo          Capability x Mode -> Decision (allow | ask | refuse),
                   pure, the whole safety story in one table
gate.mo            Gate.weaver: the mode + policy + approval prompt as
                   one Gate for shuttle's loop; approvals ride the SAME
                   read seam as the input (scriptable without a tty)
permissions.mo     session grants: {capability, repo|anywhere}, lexical
                   path containment, and the Ref the gate consults
settings.mo        ~/.weaver/config.toml under .weaver/config.toml,
                   merged field by field (project wins), caps unioned;
                   /settings saves the named keys back (unknown keys kept)
store.mo           the session store: transcript blocks, per-turn model
                   history, paged scrollback, ~/.weaver/sessions
commands.mo        the slash-command table (BTreeMap) and the
                   interactive State it advances
usage.mo           per-turn usage: last request (context) and turn delta
                   from shuttle's cumulative spend
monad_tools.mo     monad_check and monad_eval over the `monad` binary on
                   PATH (or WEAVER_MONAD_BIN): `monad check`, and a
                   REPL-style scratch module run by `monad eval`
diff.mo            old -> new trim rendering for write/edit approvals
                   (dumb mode's fallback), picked out of the tool input
diff_hunks.mo      Myers line diff: hunks, @@ headers, gutters, +N -M stat
diff_tool.mo       wraps write/edit so the result carries its hunk diff
auto_continue.mo   auto mode's plan-anchored next-turn prompt
dumb.mo            the line loop: read -> command-or-model -> print,
                   turns charged against the budget; the non-tty fallback
model.mo           the TUI's pure half: TuiModel/WeaverMsg, on_event,
                   Model.view (transcript/status/input over motes/tui)
tui_app.mo         the TUI's IO half: TuiApp.update (closes over a
                   model turn or a slash command via Cmd.perform),
                   Gate.weaver_tui (the approval overlay), Tui.run
providers.mo       the provider presets (host, key env var, wire)
format.mo          token/elapsed display formatters (the thinking row)
overlay.mo         the dialog/stdin-ownership handshake and close sequence
logs.mo            the debug log path/level/events and crash detector
procs.mo           detached background processes (pid/log/meta files)
process_tools.mo   read_process / kill_process / list_processes
subagent.mo        the read-only `task` subagent (child Loop.run_state)
main.mo            the entry: settings load, flag resolution, MCP
                   mount (proxy tools default exec-cap), Tui.run with
                   Dumb.run as its non-tty fallback
```

### The TUI

`monad run motes/weaver/src/main.mo` starts the TUI whenever stdin is a
tty (the same `Terminal.enter_raw_mode` degrade check `terminal.mo`
already uses for a non-tty stdin). The input box is 3 padded rows for a
one-line message and grows a row per line after that (capped at 10 or a
third of the terminal, when it scrolls with the caret again) -- the
transcript shrinks by exactly the rows the box takes. It has a visible
reverse-block caret from the first frame (over the placeholder, after
every submit, and wherever a click lands); a left drag selects input text
and copies it through OSC 52, and typing or Backspace replaces the
selection. A line starting with `!` runs as a shell command right away,
even mid-turn and with no approval (you typed it); its output shows in
the transcript and rides your next message to the model, capped at
8 KiB. **Ctrl+Enter folds a newline into the box** (Enter submits the
whole value, a multiline submission echoed on its own lines). Alt+Enter
and Ctrl+J do the same, so the gesture still works on a terminal that
does not implement the kitty keyboard protocol -- Ctrl+Enter itself
cannot be told apart from Enter there, because both are the byte `\r`.
Weaver pushes that protocol's disambiguate flag on startup and pops it on
exit, which also gets the flag back from a shell that set its own. The
arrow keys pull prompt history -- ArrowUp recalls from an empty input,
repeats walk backward, ArrowDown steps forward back to the live edit. The
mouse
wheel scrolls the transcript (3 rows a notch), and a draggable scrollbar occupies the panel's
right column (thumb = position and viewport share; click the track to jump, drag the thumb to
move); a left DRAG selects
transcript text (reverse-video while dragging) and releasing copies it
through OSC 52 -- the terminal's own clipboard, also over SSH (tmux
needs `set-clipboard on`; Shift+drag usually keeps the terminal's
native selection). A fresh session opens with a colorful launch banner
(the shuttle sweeps once) that yields to the conversation on the first
submit. Tab cycles the
approval mode
(`manual -> plan -> allow_edit -> auto -> manual`), PageUp/PageDown
scroll a screen and Ctrl+U half a screen (End re-pins, Home jumps
to the top; new output auto-pins only when the window is already pinned
and the scrolled-up window shows a `N lines above -- PgDn for latest`
row instead). Scrolling is by wrapped DISPLAY ROW, so even a single
message taller than the panel is fully reachable. Enter submits a line;
the turn runs on a fiber while the UI keeps folding keys and 100 ms
ticks. A dim line under the last prompt shows the spinner, elapsed time
and THIS TURN's token delta (`| thinking 3.4s · ↑1.2k ↓345`),
which becomes `running <tool>` while a tool dispatches and `responding`
once text streams. Reasoning and the answer are SEPARATE blocks: the
thinking tail is dim magenta with its own budget, the answer streams
below it with a caret and is Markdown-rendered as it arrives (headings,
lists, code, quotes, tables, inline emphasis), so reasoning can never
evict the answer. The completed message replaces the live blocks; its
thinking collapses to a `[thinking · N chars · ctrl+o]` marker. The row refreshes at 1 Hz from the turn's usage file
and disappears when the result lands. The status bar separately shows
the CONTEXT (`ctx 12.3k/128k (10%)`, from the last request's real
prompt size) and cumulative `spent` — they are different quantities:
cumulative input sums the whole prompt of every model call. A line starting with `!` is a shell command (drawn in yellow while you
type it); anything else is a message to the model. Keys typed mid-turn
land in the input box, and Enter QUEUES them: the line is echoed as
`queued: ...` and runs as the next turn when the running one ends (a
failed or stopped turn starts it too). Esc asks the turn to stop: the row says `stopping…`, and the running turn's
cancel token is fired. A streaming model call ends within 200 ms even while
the server is silent (a long reasoning pause), and the turn ends at the next
boundary with a `[stopped]` line -- the partial session is kept. A `shell`
command the turn waits on is killed at once, and a `read_process` wait
ends (its task keeps running); background tasks keep running and retry
backoffs are not interrupted, and a stalled provider read is bounded by
moose's request timeouts. Ctrl+B ends a `shell` wait without killing the
command: it becomes a background task. While a
dialog owns stdin the loop stops reading and drawing, and the dialog's
close forces a clear+repaint, so a confirmed prompt never lingers. An approval prompt (`manual`/`allow_edit`'s `ask`
cells) opens a centered dialog: the diff for a `write`/`edit` pick,
then `Approve once` / `Always allow all <cap>s in this repo` /
`Always allow all <cap>s this session (anywhere)` / `Deny` with the safe
option highlighted. Arrows (or j/k) select, Enter confirms, `y`/`r`/`a`/
`n` are shortcuts, `e` opens an optional note, Esc cancels, and a
bracketed paste edits only the note -- it can never answer the prompt. A
note on `Deny` becomes the denial reason the model reads; a note on an
approval is appended to the tool result. `r` grants the capability for
path-bearing picks INSIDE the workspace root (lexical containment, not a
sandbox); `a` grants it anywhere for the rest of the session. The grants
live in weaver (not shuttle's per-capability cache), are cleared on
`/clear` and `/resume`, and `/permissions` lists or revokes them; plan
mode's refusal is re-checked before every pick, even a granted one. In plan mode `/plan` opens a `Plan ready`
dialog over the last assistant message, rendered as Markdown (headings,
lists and code blocks, not their source marks) so the plan can be
checked as it will be written: approve to `allow_edit` or to
`manual`, revise with a note (the note lands in the input box), or
cancel. Two Ctrl+C presses in a row, or two Ctrl+D presses in a row
(no other key between), exit cleanly through the restore path -- cbreak
has ISIG off, so Ctrl+C arrives as a key rather than SIGINT; a single
press just prints a hint. Each gesture arms only itself: Ctrl+C
followed by Ctrl+D does not exit. Ctrl+D is the exit gesture and no
longer scrolls (PageUp/PageDown and Ctrl+U remain); while the model
picker is open it is swallowed. Both presses work while a turn runs
(Esc is the stop gesture there); while a dialog is open, Ctrl+C cancels
that dialog instead. A piped or scripted run
(stdin not a tty) falls back to the line-based UI above automatically;
there a single Ctrl+D is EOF and exits.

Long transcript lines wrap (word-wrap at the last fitting space) by
terminal CELLS, not bytes: UTF-8 text (`æøå`, CJK, emoji, combining
marks) is measured and painted at its real width. Scrolling moves by
wrapped ROW, so every row of a message taller than the panel is
reachable. A resize clears and repaints at the new geometry instead of
leaving old borders behind. A bracketed paste lands as literal text in
the input box, newlines included (and the box grows to show them) --
Enter submits it, so a pasted multi-line snippet is one prompt. `--no-color` (or `NO_COLOR`) turns the
palette off in both UIs.

The `mock` provider is shuttle's scripted wire: a JSON array of turns at
`/tmp/shuttle_mock_turns_<pid>.json` (or `SHUTTLE_MOCK_TURNS`), indexed
by assistant count. The e2e tests (`src/tests/`) drive the whole loop --
approvals, plan-mode refusals, a real edit with its diff -- through it,
offline.

## Modes

| Mode | Read | Write | Exec/Net |
|---|---|---|---|
| `manual` | ask | ask | ask |
| `plan` | allow | refuse | refuse |
| `allow_edit` | allow | allow | ask |
| `auto` | allow | allow | allow |

`plan` mode is read-only: the model inspects and proposes, then `/plan`
opens the review dialog (or, in the line-based UI, `/plan approve
manual|allow_edit|auto` leaves it). `auto` is a trust setting, not a
sandbox -- the gate is advisory, and the red `[auto]` chip is the whole
cue (there is no warning prefix in the status bar).

In auto mode, reading, writing and running commands **inside the current
repo always work without a prompt or a classifier call** -- that is the
point of the mode. The classifier is only asked about code that reaches
outside the workspace (or somewhere it cannot resolve), network picks, and
writes outside the workspace. The static danger scan (forced pushes,
`reset --hard`, `clean -f`, `sudo`, shutdowns, publishes, deleting outside
the workspace or the scratch root) is the safety net; `auto_on_danger =
ask` makes a dangerous verdict a question instead of a refusal, and
`auto_safety = false` in a settings file turns the whole net off (every
tool runs unasked). Set it per project in `.weaver/config.toml` or
globally in `~/.weaver/config.toml`; `/settings auto_safety off` toggles it
for the running session.

Every session gets a disposable scratch directory,
`<session dir>/scratch`: any pick whose paths are all inside it is not
classified and not refused for being outside the workspace, `rm -rf` and
wildcards there are not "dangerous", and shell tasks see it as
`$WEAVER_SCRATCH` and `$TMPDIR`. Deleting the scratch root itself is
refused, and a script that ASSIGNS `$WEAVER_SCRATCH`/`$TMPDIR` loses the
exemption (the shell could point it anywhere). Name-based rules still apply
inside it (`sudo`, `shutdown`, forced pushes, package publishes are
refused). It is a convenience, not a security boundary.

With a linked plan, auto-continue runs turn after turn until the plan
reports `done` or `abandoned`; a transient failed turn is retried twice
before the human is left to it, the classifier is told the plan's title
and next action, and running out of turn budget prints a line saying so.
`--mode auto --plan <key>` (or `mode = "auto"` in settings) starts the
first plan turn with no input line; a resumed session never starts on its
own. The `ask` tool answers with its recommended option in auto mode and
says so, so an unattended plan never blocks on a question.

## Commands

```
/mode [manual|plan|allow_edit|auto]  show or set the approval mode
/budget [n]                          show or raise the model-call budget
/model [name]                        show/pick (TUI) or set the model
/compact [instructions]              summarize the context, keep a recent tail
/thinking [on|off]                   show or set the provider's reasoning channel
/provider [name] [model]              show or set the provider (see Providers)
/providers [init|reload|keys|key <name> <value|--forget>]
                                      list the configured providers; init writes the built-ins,
                                      reload re-reads the files, keys shows where each key comes
                                      from, key writes one to the configured backend (keys migrate
                                      moves [api_keys] entries into the keyring)
/plan [approve manual|allow_edit|auto]  show the current plan; approve leaves plan mode
/permissions [allow|revoke ...]      list or manage session approval grants
/settings [<key> <value>|save project|global]  change or save settings
/tools                               list tools with their capability tags
/trust                               trust this project's AGENTS.md and .weaver/config.toml
/memory [reload]                     the loaded AGENTS.md files; reload re-reads them into the prompt
/processes [kill <id>]               list background tasks (a snapshot)
/log                                 the debug log path, tail and crash note
/mcp                                 list mounted MCP servers
/save <file>                         checkpoint the session
/resume [<id>]                       pick a saved session (TUI dialog) or load one by id
/name [<text>|-]                     show, set or clear this session's name
/describe [<text>|-]                 show, set or clear this session's description
/clear                               drop the transcript and reset the budget
/help (or /h)                        this table
/quit (or /q)                        exit (MCP servers are disposed)
```

Two Monad-aware tools are registered for the model. Both run the `monad`
binary on PATH (`WEAVER_MONAD_BIN` overrides it), so weaver does not link
the compiler. `monad_check` runs `monad check` on a file (`path`) or an
in-memory buffer (`source`), and returns the errors with warnings counted
rather than listed. `monad_eval` runs a REPL-style scratch module through
`monad eval`: `def` snippets accumulate for the session, bare expressions
get a typed `main`, and a snippet with `def main` runs whole. Eval is pure
(no IO) and tagged `exec`, so `allow_edit`/`manual` ask before it runs.
Each run is bounded by a 60 s `timeout`, so a runaway snippet comes back
as a `[timed out]` tool error instead of pinning the turn. A buffer is
staged as a uniquely named temp `.mo`: in `TMPDIR` unless it has `use`
lines, which need the nearest enclosing mote's `src/` to resolve. A
relative `path` is resolved against the session's working directory.

`read` streams to a 32 KiB cap and says so, instead of loading a
multi-GB file (or `/dev/zero`) whole and cutting afterwards; `offset`
(1-based first line) and `limit` (lines, default 2000) page a big file
instead of putting it all in the history. `shell` runs its command as a
task (below) and waits for it on a budget, not a deadline.

The third interaction tool is `ask`: the model poses one question with
2-4 concrete options (single or multi select, plus a free-text answer),
the TUI opens it as a dialog and the line UI as a numbered prompt. It is
`read`-tagged and unguarded, so asking never needs approval; in auto mode
it does not ask at all -- it answers with the recommended (else first)
option, starts the result with `[auto] no one is attending; assuming …`,
and the model records that assumption in the plan.

Token budgets are deliberately tight because every tool result is re-sent
on each later request of the turn: `shell` shows 160 lines and `search` 200 lines,
both 32 KiB; `read` 32 KiB, `monad_check` the first 40 diagnostics and
warnings, and `monad_eval` 16 KiB of output. `max_tokens` is clamped to
the provider's accepted ceiling (16384 for anthropic/openrouter/mistral/nebius;
never raised, and Ollama/mock are uncapped), and `/settings max_tokens`
reports the effective value. A reply cut off at `max_tokens` with no text
(the budget went to reasoning) or a half-written tool call is resent once at
double the budget, up to the provider's cap (32768 when it has none), and a
cut-off tool call is never run or saved. When that resend succeeds and the budget
was weaver's own default, the raised budget is kept for the rest of the
session (a budget set with `/settings max_tokens` is never changed). A reply
cut off mid-text is continued: weaver adds a user line asking the model to
pick up where it stopped, up to twice per turn, and the transcript notes
each continuation.

The provider decides which models exist: `/model` with no argument
fetches its `/v1/models` list (the mock wire answers `mock` offline),
caches it for the session, and opens a picker in the TUI (the line UI
prints the list); dismissing the picker leaves the transcript untouched.
`/model <name>` sets a name as given
-- when a fetched list does not contain it, the output says so but the
name is still selectable (an API list can be partial). The settings
`model` is used as-is; no built-in family table rewrites or refuses it.
Without a list, `/provider mistral` starts from its preferred name
(`mistral-large-latest`); a fetched list picks the preferred name when
listed, else the first model returned. OpenRouter and Nebius have no
preferred name, so `/provider openrouter` (or `nebius`) fetches the list
(or takes an explicit model).

## Providers

Which providers weaver may talk to is a TABLE, not a hard-coded list, so
adding a vendor is a config edit rather than a new build. It lives in two
files, resolved in the same order as the settings:

```
~/.weaver/providers.toml     # yours; seeded on first run (WEAVER_PROVIDERS overrides the path)
.weaver/providers.toml       # the project's; read only once the project is trusted
```

**The file is authoritative.** When `~/.weaver/providers.toml` exists, its
entries are the whole list -- deleting one means that provider is gone.
Weaver's built-ins are used only when no file exists at all, and they are
what a fresh file is seeded with, so the two agree on day one. A project
entry overrides a global entry with the same name.

Each entry is a `[providers.<name>]` table; only `name` (the table key)
and `base_url` are required:

```toml
[providers.ollama]
base_url = "http://localhost:11434"
api_key_env = "OLLAMA_API_KEY"
preferred_model = "qwen2.5-coder"
context_window = 32768
wire = "openai"

[providers.nebius]
base_url = "https://api.studio.nebius.ai"
api_key_env = "NEBIUS_API_KEY"
wire = "openai"
context_window = 128000
max_tokens_cap = 16384
```

| Field | Meaning |
|---|---|
| `base_url` | The host. **No trailing `/v1`** -- both wires append it |
| `api_key_env` | The variable holding the key; omit for a server that wants none |
| `wire` | `openai` (the default, any OpenAI-compatible host), `anthropic`, `mock` |
| `preferred_model` | A name to TRY when none is configured -- never an availability claim |
| `model_hint` | Extra text in the "needs a model" error (OpenRouter's vendor-qualified names) |
| `context_window` | What the autocompact estimate is a fraction of |
| `max_tokens_cap` | The output ceiling weaver clamps to (never raised) |
| `legacy_max_tokens_cap` | The old cap, raised on resume when it was weaver's own choice |
| `thinking` | Start with the provider's reasoning channel on |

Shipped: `ollama`, `mistral`, `openrouter`, `nebius`, `anthropic` and the
offline `mock`. A malformed entry is dropped with a warning naming it --
its siblings survive, and weaver still starts, so a config typo is never
fatal. `/providers` lists what is loaded, `/providers init` writes the
built-ins to a path, and `/providers reload` re-reads both files.

### Keys

A provider's key is never a setting. It comes from the `.weaver` file's
`[api_keys]` table (keyed by provider name, the fallback), the OS keyring,
a `key_command` (a secrets-manager CLI such as `op read`), or the
provider's `api_key_env`. `key_backend` in the file picks the source;
`auto` (the default) tries file, then keyring, then env, first hit wins.
A named backend is exactly one source -- `key_backend = "env"` will not
fall back to a plaintext file. A missing keyring (no `secret-tool`, no
session bus, a locked keyring) degrades to the next source with one
warning, never a refusal to start.

```toml
key_backend = "auto"                                   # auto | keyring | command | file | env
key_command = "op read op://Private/nebius/credential" # with key_backend = "command"

[api_keys]              # the fallback, still plaintext on disk
mistral = "..."
```

`/providers keys` lists where each provider's key comes from (never the
value), `/providers key <name> <value>` writes it to the configured
backend (`--forget` removes it), and `/providers keys migrate` moves the
file's `[api_keys]` entries into the keyring. A secret is passed on the
keyring program's stdin, never in argv, and there is deliberately no
`--api-key` flag: a key on a command line leaks into shell history and
`ps`.

Every provider request has a timeout: one 30 s deadline covering
connect, write and response for one-shot calls, a 120 s per-read idle
bound while streaming, so a blackholed host, a peer that stops reading,
or a silent connection fails instead of hanging.

MCP servers mount with `--mcp <executable>`; their proxy tools default
to `exec` capability (a server's catalogue is arbitrary code) and are
listed by `/mcp`.

## Shell commands and background tasks

Every `shell {command, wait_seconds?}` is a task: a detached `sh -c` in
its own process group, with merged stdout/stderr going to a log under
`<sessions root>/procs/p-<pid>/` (`WEAVER_PROC_ROOT` overrides). The
call waits up to `wait_seconds` (default 30, at most 300) for it to
exit. That is a budget, not a deadline:

- A command that exits in time returns its output (the log's last 160
  lines within 32 KiB, with a note on how many were left out) and its
  task is discarded. The task also runs with `TMPDIR` and
  `WEAVER_SCRATCH` pointing at the session's scratch directory.
- One still running when the budget is spent is not killed. It becomes
  a background task, the model gets the output so far and its id, and
  its exit later arrives as a note on the next turn or tool boundary.
- `wait_seconds: 0` starts a background task without waiting.
- While the turn waits, the live row shows the command's last output
  line (read from the end of its log, `IO.read_tail`). Ctrl+B stops
  waiting and leaves the command running as a background task; Esc
  kills its process group and stops the turn.

`read_process {id, wait_seconds?}` returns a task's status, elapsed time
and last 40 output lines; with `wait_seconds` (at most 60) it first
waits for the exit, so the model does not poll with a request per look,
and Esc ends that wait. `list_processes` lists the tasks and
`kill_process {id}` sends TERM, then KILL, to the group. `/tasks` opens
the same list as a monitor: Up/Down (or the wheel/PgUp/PgDn) scrolls it,
`f` hides or shows finished tasks, Enter shows a task's output, `x` kills it.
A log past 64 MiB gets its task killed, with a note at the end of the
log saying so; weaver checks once a second in the TUI and before each
turn otherwise. Tasks are killed when weaver exits (`WEAVER_PROC_KEEP`
opts out). Limitations: a grandchild that calls `setsid` itself leaves
the group and survives a kill, and a task can outlive a weaver crash
(its files remain under the proc root).

## Logging and crash reports

Each run appends an `ev=` event log under `<sessions root>/debug/`:
startup/session, submits, turn outcomes and usage, settings warnings,
retries, subagent events and `process_exit`. `WEAVER_LOG` sets the level
(`trace|debug|info|warn|error|off`, default info), `WEAVER_LOG_DIR`
the directory, `WEAVER_DEBUG_LOG` one exact file, and
`WEAVER_LOG_FORMAT=json` switches every line to one JSON object
(`{"fields":{...},"level":"INFO","msg":"...","ts":...}`) for machine
consumption, and `WEAVER_LOG_KEEP` (default 50) bounds the number of run
logs kept in the directory. API keys, prompts and file contents are never
logged. Each tool dispatch logs `ev=tool_start name=…` / `ev=tool_end
name=…`, and a FAILED tool logs `ev=tool_error name=… msg=…` (2 KB cap);
turns end with `ev=turn_end reason=ok|stopped`, fiber failures log
`ev=fiber_error`, and persistence failures log `ev=persist_error`. Memory
is sampled at the process start and every submit (`ev=rss label=… kb=…
hwm_kb=…`), with `ev=rss_high` above `WEAVER_RSS_WARN_MB` (default 1536).
A run that dies without `process_exit` is reported by the next launch
(`warning: previous session ended unexpectedly (log: …)`) and logged as
`crash_detected` -- the NEWEST run's log only: an older dead log is not
"the previous session", and reporting it on every launch used to hide the
run that had just crashed. A fatal signal in a TUI run leaves
`/tmp/monad-crash-<pid>.log` (or `$WEAVER_LOG_DIR/crash-<pid>.log` when
that is set), reported once as `ev=crash_signal` and then removed. `/log` prints the newest log's path, last 20 lines and any
crash note. The runtime installs fatal-signal handlers (SIGSEGV/SIGBUS/SIGTERM/SIGHUP/
SIGABRT/SIGFPE/SIGILL): they restore the saved termios, reset the screen
state (alternate screen, mouse, bracketed paste, cursor) and write the
signal marker before re-raising, so a crash no longer strands the terminal.

## Subagents (design)

`task {prompt, max_turns}` runs one read-only child loop (read/grep/glob,
`Gate.read_only`, depth 1) and returns its plan plus a usage footer. The
fuller roadmap (execute phase, `/agents`, background/parallel children,
approval forwarding) is in [SUBAGENTS.md](SUBAGENTS.md).

## Project instructions (AGENTS.md)

Weaver reads the instruction files a project keeps for its agents and
puts them in the system prompt, after its own:

```
$XDG_CONFIG_HOME/weaver/AGENTS.md    the user's own (else ~/.config/weaver/AGENTS.md)
<repo>/AGENTS.md                     the repo root's (the git toplevel, else the cwd)
<repo>/.../<cwd>/AGENTS.md           each directory down to the cwd; deeper refines shallower
```

- **Caps.** 32 KiB per file and 96 KiB in all, cut after a whole line
  with a note naming the file to read for the rest.
- **Once per session.** The system prompt is the cached prefix of every
  request, so it is built at the start (and on resume, `/clear`,
  `/trust`, `/memory reload`) and never swapped mid-session. A loaded
  file edited mid-session reaches the model as a note on your next
  message instead: a diff from the version it has, or that the file was
  deleted.
- **Deeper files on demand.** An AGENTS.md below the cwd (a mote in a
  monorepo) is attached to a tool's result the first time `read`,
  `edit`, `write`, `grep` or `glob` reaches its directory, once.
- **Subagents** get the same files after their own prompt.
- The startup note names each loaded file; `/memory` lists them (an
  attached one is marked), and `/memory reload` re-reads them now.

### Trust

A project's AGENTS.md and `.weaver/config.toml` steer the model, and a
cloned repo's copy can carry prompt injection (or set `mode = "auto"`).
Neither is read until you trust the project. The first start in a
project with either file asks in a "Trust this project?" dialog over the
starting TUI: `y` trusts, `n` (or Esc) does not, `v` shows the files (the
root-to-cwd chain plus every tracked AGENTS.md in the repo, which a tool
may attach later). The line UI asks the same on stdin
(`[y]es [n]o [v]iew`). A yes is recorded in `~/.weaver/trusted.json` with
the text you saw; a file added or changed since asks again, and `v` then
shows the diff. No (or EOF) starts untrusted: only your own `~/.config/weaver/AGENTS.md` and
`~/.weaver/config.toml` apply. Without a terminal the project stays
untrusted unless `--trust` or `WEAVER_TRUST=1` trusts the run (not
recorded). `/trust` trusts it from inside a session.

### Commits

Commits weaver makes itself (a captured plan in the plan repo) end with a
`Co-Authored-By: Weaver <weaver@monad-lang.org>` trailer, and the system
prompt asks the model to end the commits it makes with the same trailer.

### Startup

On a terminal the TUI opens at once. The rest of startup -- the project
settings, the MCP servers, opening or resuming the session (a resume folds
the older turns first) -- runs on a fiber behind a "Starting weaver" box
that names the current step. Lines typed meanwhile are queued and sent once
the session is up. A startup error shows in a dialog and on stderr, and
weaver exits 1. Quitting during startup waits for it to finish (up to a
minute) so its MCP servers still come down.

## Settings

Two TOML files, in resolution order GLOBAL -> PROJECT -> RUNTIME:

```
~/.weaver/config.toml     the user's defaults
.weaver/config.toml       the project's (gitignored); wins per field
--provider/--model/--max-turns and /mode, /model, /provider at runtime
```

```toml
mode = "plan"          # manual | plan | allow_edit | auto
provider = "ollama"
model = "qwen3:8b"     # used as-is; /model lists the API's catalogue
max_turns = 500        # model calls per session (raise with /budget)
thinking = false       # ask for the provider's reasoning channel
effort = "high"        # reasoning effort: low | medium | high | xhigh | max
                       # (unset = the model's default; Anthropic only --
                       # the OpenAI-compatible wire ignores it)
max_tokens = 16384     # per-response output budget (weaver's default; 512 cut off
                       # tool calls, and 4k cut whole-file edits mid-block)
context_window = 128000  # the window autocompact measures against; when unset,
                       # the provider's own default is used (Ollama 32k,
                       # Mistral/OpenRouter 128k, Anthropic 200k)
compact_at = 80        # autocompact at this percentage of it (0 disables)

[mcp_caps]             # per-server capability override, keyed by the
my-server = "read"      # exact --mcp executable: read | write | exec | net
```

API keys are NOT settings: they live in `providers.toml` (see Keys), not
here. A leftover `[api_keys]` table in `config.toml` is reported at
startup and otherwise ignored.

A missing or unparsable file contributes nothing; a bad value drops its
own entry, never the file. Unknown top-level keys are ignored but
reported in the startup warnings (the TUI's first transcript block, or
stderr in the line-based UI), with a near-miss hint. The entries inside
`[mcp_caps]` are free-form and never warn; a stray `[api_keys]` table
gets one targeted line saying keys moved to `providers.toml`. The
built-in floor is ollama / the provider's default model / 500 turns /
the provider's window / manual mode.

`/settings` opens a dialog (TUI) or prints the rows (line UI): Enter
cycles a curated value, `/settings <key> <value>` sets one exactly, and
`save project` / `save global` write the current values back to the
named file. A save preserves unknown keys and other tables; it refuses
to overwrite a file that does not parse. API key values are never
displayed.

### Colors

The dumb UI follows the informal standard: colors are ON unless
`NO_COLOR` is set (the TUI honors the same rules: `NO_COLOR` or
`--no-color` turns its palette off too). A submitted prompt is one
cyan block carrying its role as data -- no `you:`/`assistant:` text
prefix -- separated from the reply by a blank line; the reply is plain.
Assistant text is rendered as Markdown (headings bold blue, code dim
yellow, links underlined blue, list markers dim cyan, quotes dim italic).
The remaining lines classify by semantic prefix: `[running]` rows dim
cyan, thinking rows dim magenta, `error:`/`denied:`/`refused:` lines and diff `-` rows red, diff
`+` rows green, the Ctrl+C/Ctrl+D hints dim. Old sessions that stored the v1
`you:`/`assistant:` prefixes migrate on read. The status bar is dim
terminal-default foreground in manual mode (the one place that reads as
chrome, not content), dim YELLOW
in `allow_edit`, GREEN in plan mode (the read-only trust state) and red
while `auto` mode is on (the trust warning). Borders are dim. Both UIs use
the same classification (`theme.mo`: one LineClass enum, rendered by
`class_style` in the TUI and `class_code` in dumb mode).

### Retries

A failed provider call gets 3 attempts by default (backoff sleeps of
2s then 4s before the second and third tries), each retry announced as
`retrying (n/3): <error>` through the same live sink the turn's text
streams through. The classification scans only the error's first bytes
(the status marker lives there): a 4xx status error is NOT retried --
a malformed request or an unknown key fails identically on every
resend -- except 429 (rate limiting). The headless default is one
attempt, byte-identical to the pre-retry loop.

## Sessions

A run that can open the store writes to `~/.weaver/sessions/<id>/`
(`id` is `s-<pid>`, with `-2`, `-3`, ... when that directory exists):
`meta.json` (session config, turn/spend totals), `transcript/` (rendered
lines in append-only blocks, with a small `index.json` cache),
`history/` (each turn's model messages), and `scratch/` (the session's
disposable scratch directory; created for new and resumed sessions and
never read back by weaver). `WEAVER_SESSION_ROOT` overrides
the root; when HOME is unset or the root is not writable the run
degrades to the pre-store in-memory behavior with one warning line. The
line-based (piped) UI persists the per-turn history only -- it has no
rendered transcript to store.

The TUI keeps only a window: the last 512 transcript lines, plus the
older lines scrolling up has paged in. Scrolling is over the LOADED rows
only -- unloaded lines take no rows in the scroll space (counting one row
per line made a long session scroll through phantom rows: each key moved
almost nothing, and the top of the transcript was blank placeholder
rows). Nearing the top of the loaded window prefetches the next 512-line
page from disk; it lands directly ABOVE the loaded lines (pages merge, so
there is never a hole between them) and above a bottom-anchored view, so
the view does not move. Home keeps loading until the first line is in
memory, and End releases the paged-in lines, so memory returns to the
tail once the view is pinned again. Hidden detail lines (thinking bodies, tool
output) are skipped when painting but still count for the `N lines
above` indicator, which is the true transcript line. The model's
conversation history (what a provider call needs) remains in memory by
design; the rendered copy no longer accumulates.

Bare `/resume` opens a picker of the saved sessions, newest first: each
row carries the session's **name** and a one-line **description**, the
current session is marked `(current)`, and a list longer than a screen
pages with `Older sessions…`/`Newer sessions…` rows. Choosing a row loads
that session, transcript and history both. In the line UI the same
command prints the list; `/resume <id>` loads a session id, `/resume
<dir>` a directory, and `/resume <file>` a `/save` checkpoint (imported
into a new session directory). `--resume <id>` and `--continue` do the
same at startup. `/clear` starts a NEW session directory and leaves the
old one resumable.

A session's name and description are generated by the agent: after the
first completed turn (or after a plan lands) weaver asks the model for a
short name and a one-line description and writes them to the session
meta, so the `/resume` picker reads like a list of tasks instead of raw
prompts. Until that call lands -- and whenever it fails -- the name is
the first user message (one line, byte-capped) and the description is
the first assistant text, captured at the first turn's meta write so a
later compaction does not lose them. The call is skipped for the mock
wire and for unsaved sessions, runs on its own fiber after the turn is
persisted, and never overwrites a field that no longer holds the derived
value. `/name <text>` and `/describe <text>` always win (`-` clears the
override, so the next turn re-derives), and a rename never reorders the
picker. Older sessions with neither field fall back to their directory
id.

A streamed TUI turn's text is appended to `live.txt` as it arrives; a
turn that completes removes it, and one interrupted by a crash leaves
it as an `[interrupted turn output]` block on the next resume (never
fed to the model). Writes are process-crash safe, not power-loss safe
(there is no fsync native), and two processes must not resume the same
session directory at once.

### API keys

Keys live with the provider in `providers.toml`, not in `config.toml`:
a `[api_keys]` entry (the plaintext fallback), the OS keyring, a
`key_command`, or the provider's `api_key_env` -- picked by
`key_backend`, described under Providers > Keys. A saved session
(`/save`) never contains key material: the checkpoint keeps only the
env var name, and a resumed session re-resolves its key at startup.

## Context management

`/compact [instructions]` summarizes the conversation (one provider call through the same model) and replaces the MODEL history with that summary plus a recent tail; the visible transcript is untouched. Autocompact runs the same step automatically before a turn when the estimated context (`history + system prompt + tool schemas`) crosses `compact_at` percent of `context_window`; a zero `context_window` disables it. The summarization prompt carries the NEWEST turns that fit `compact_at` percent of the window, not the whole history: it goes to the same model against the same window, so an unbounded prompt would be truncated by exactly the overflow it exists to fix. A failed summarization leaves the session intact and only notes it; autocompact then backs off until the context grows by another tail budget, so a persistent failure is reported once rather than re-billed on every turn (`/compact` retries immediately). The compacted history is persisted as a new history block and a resume replays only from there.

Ctrl+O shows the detail lines hidden by default: tool output beyond its first three lines, and completed thinking blocks.
