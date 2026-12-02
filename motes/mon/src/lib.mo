/// `mon`'s reusable core: the state, the pure step, and the view.
///
/// The binary (`src/main.mo`) is a thin shell around this. Keeping the
/// state and `update` in a library module is what lets the tests fold
/// `Msg`s without a terminal -- the same split `ply` and `weaver` use.

pub use lib::model {Dialog, Model, Msg, Panel, Snapshot}
pub use lib::view {Model.view}
