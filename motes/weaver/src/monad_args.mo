/// `monad_check` / `monad_eval` arguments -- one struct each, so the tool's
/// `input_schema` is REFLECTED from the shape the tool actually reads
/// (`plans/library-ideas/shale.md` phase 4) instead of a hand-built keyword
/// list kept in step with it by hand.
///
/// Every field is OPTIONAL except `monad_eval`'s `source`: `monad_check` takes
/// `path` OR `source` (giving neither is an error the tool reports, not a
/// missing key the schema can express), and `reset` simply defaults to false.
use json::serde_backend {derive_json_serialize, derive_json_deserialize}
use shale::derive {JsonSchema}
// The vocabulary a GENERATED body names (`shale/derive.mo`'s call-surface note).
use shale::schema {Shale.Schema}
use json::json {Json}

pub struct CheckArgs {
    path : Option String,
    source : Option String,
}

derive_json_serialize! CheckArgs
derive_json_deserialize! CheckArgs

JsonSchema! (CheckArgs)

pub struct EvalArgs {
    source : String,
    reset : Option Bool,
}

derive_json_serialize! EvalArgs
derive_json_deserialize! EvalArgs

JsonSchema! (EvalArgs)
