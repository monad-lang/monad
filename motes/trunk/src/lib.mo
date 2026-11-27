// Trunk's library root -- bare `use trunk` resolves here.
//
// The re-exports are explicit (no globs), following `xml_html`/`oak`'s
// `lib.mo`. A consumer normally names only what it needs, but the hub exists
// so `use trunk {Command, Host, Program}` works.

pub use lib::command {Command}
pub use lib::host {Host, Host.run_effect, Host.ignore}
pub use lib::program {
    Program, Program.program, Program.app, Program.with_subs,
    Program.init, Program.view, Program.step, Program.subscriptions,
    Program.run_batch,
}
