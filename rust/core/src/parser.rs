mod error;
pub mod locate;
mod string;
#[cfg(test)]
pub mod test;

use std::fmt::Display;

use crate::{
  parser::{
    error::{ParseError, ReplParserError},
    string::parse_char_literal,
  },
  term::{
    AttrArg, Attribute, ClassDef, Decl, DeclGenDef, Def, Documentation, FieldPattern, Identifier,
    InductConstructor, Inductive, Infix, Instance, LetVar, Literal, MatchCase, ModulePath,
    NamePath, NameRef, NumSuffix, Open, OpenFilter, Operator, Param, QualifiedName, SourceContext,
    SourceRange, StructField,
    Term::{self, Hole, Var},
    TypeConstraint, Use, UseFilter, UseItem, Visibility, app, apps, case, case_owned,
    case_with_field_pattern, case_with_field_pattern_owned, class, class_def, ctx, def,
    def_with_native, fields_to_cons_params, float_suffix, forall, foralls, id, if_term,
    induct_constructor, inductive, infix, instance, ivar, lam, lams, lets, match_term,
    module::ParsedModule,
    mpvar, num_suffix, opr, param, param_with_attrs, param_with_default, pi_name, pi_named,
    pi_typs, pvar, stru, stru_field, stru_field_to_def_param, type_constraint, var_id,
  },
};
use locate::{LocatedSpan, info};
use nom::{
  Finish, IResult, Input, Parser,
  branch::alt,
  bytes::complete::{tag, take_until, take_while},
  character::complete::{
    alpha1, anychar, char, digit1, hex_digit1, i64, line_ending, multispace0, multispace1,
    not_line_ending, space0,
  },
  combinator::{eof, map, not, opt, peek, recognize, success, verify},
  error::context,
  multi::{fold_many0, many0, many1, separated_list1},
  sequence::{delimited, pair, preceded, separated_pair, terminated},
};
use string::{parse_raw_string_literal, parse_string_literal};

pub use error::{OwnedError, ParseFileError, ParseTermError, display_source_context};
pub type Span<'a, X = ()> = LocatedSpan<&'a str, X>;
type E<'a, X = ()> = ParseError<Span<'a, X>>;
type Res<'a, O, X = ()> = IResult<Span<'a, X>, O, E<'a, X>>;

impl<'a> From<ParseError<Span<'a>>> for OwnedError {
  fn from(value: ParseError<Span>) -> Self {
    ParseError {
      input: value.input.into(),
      expected: value.expected,
      kind: value.kind,
    }
  }
}

pub fn set_res_extra<X: Clone, Y: Clone, T>(res: Res<T, X>, extra: Y) -> Res<T, Y> {
  res
    .map(|(i, o)| (i.map_extra(|_| extra.clone()), o))
    .map_err(|e| e.map(|e| e.map_input(|i| i.map_extra(|_| extra))))
}

const RESERVED_KEYWORDS: &[&str] = &[
  "def", "defmacro", "let", "in", "use", "open", "class", "struct", "instance", "type", "fn", "ꟛ",
  "match", "if", "then", "else", "infix", "return", "for", "do", "quote", "with",
  // Visibility prefixes are reserved so a term parser mid-expression doesn't
  // absorb a following declaration's `pub`/`priv` as an ordinary identifier
  // (e.g. `def f := s\npub def g := ...` would otherwise parse `f`'s body as
  // `s pub`, stealing `g`'s visibility). `vis_parser` matches these via raw
  // `tag("pub")`/`tag("priv")`, not via `identifier`, so reserving them here
  // doesn't affect visibility parsing — it only stops `identifier`/`name`
  // from ever accepting them as a variable/field/path segment.
  "pub", "priv",
];
const RESERVED_NAMES: &[&str] = &["Type", "Pred", "Sort"];

fn is_reserved_keyword(s: &str) -> bool {
  RESERVED_KEYWORDS.contains(&s)
}
fn is_reserved_name(s: &str) -> bool {
  RESERVED_NAMES.contains(&s)
}

/// Accepts letters/num/_ as identifier, rejecting reserved keywords with a nom error.
fn identifier<X: Clone>(input: Span<X>) -> Res<Identifier, X> {
  let (input, name) = verify(
    recognize((
      alt((alpha1, tag("_"))),
      take_while(|c: char| c.is_alphanumeric() || c == '_'),
    )),
    |id: &str| !is_reserved_keyword(id),
  )
  .parse(input)?;
  Ok((input, id(name.into_fragment())))
}

/// Like identifier but produces native errors for reserved keywords/names.
fn name<X: Clone>(input: Span<X>) -> Res<Identifier, X> {
  let (input, name) = recognize((
    alt((alpha1, tag("_"))),
    take_while(|c: char| c.is_alphanumeric() || c == '_'),
  ))
  .parse(input)?;
  let id_str = name.fragment();
  if is_reserved_keyword(id_str) {
    return Err(nom::Err::Error(ParseError::new(
      input,
      error::ParseErrorKind::Native(format!("'{id_str}' is a reserved keyword")),
    )));
  }
  if is_reserved_name(id_str) {
    return Err(nom::Err::Error(ParseError::new(
      input,
      error::ParseErrorKind::Native(format!("'{id_str}' is a reserved name")),
    )));
  }
  Ok((input, id(name.into_fragment())))
}

fn line_comment<X: Clone>(input: Span<X>) -> Res<Span<X>, X> {
  preceded(tag("//"), not_line_ending).parse(input)
}

/// Matches line comments but not doc comments
fn line_comment_not_doc<X: Clone>(input: Span<X>) -> Res<Span<X>, X> {
  preceded((tag("//"), not(char('/'))), not_line_ending).parse(input)
}

fn block_comment<X: Clone>(input: Span<X>) -> Res<Span<X>, X> {
  delimited(tag("/*"), take_until("*/"), tag("*/")).parse(input)
}

fn ws0<X: Clone>(input: Span<X>) -> Res<Span<X>, X> {
  recognize(many0(alt((multispace1, line_comment, block_comment)))).parse(input)
}

fn ws1<X: Clone>(input: Span<X>) -> Res<Span<X>, X> {
  recognize(many1(alt((multispace1, line_comment, block_comment)))).parse(input)
}

fn doc_comment<X: Clone>(input: Span<X>) -> Res<Documentation, X> {
  // NOTE: the whitespace skipped between `///` and a doc line's text must
  // be same-line-only (`space0`: spaces/tabs), NOT the general `ws0`
  // (which also matches `line_comment` — and `///` itself starts with the
  // `//` prefix `line_comment` looks for). Using `ws0` here used to let an
  // EMPTY `///` line's trailing `ws0` swallow the newline plus treat the
  // next `///`-prefixed line as "just another comment to skip", cascading
  // into consuming an unrelated declaration (e.g. a `use`) that happened
  // to follow as if it were that empty line's doc text.
  map(
    many1(terminated(
      preceded(tag("///"), preceded(space0, not_line_ending)),
      line_ending,
    )),
    |lines| Documentation::new(lines.join("\n").trim().to_string()),
  )
  .parse(input)
}

fn variable<X: Clone>(input: Span<X>) -> Res<Term, X> {
  let (input, term) = alt((
    map(qualified_name_expression, |q| Var {
      name: NameRef::Qn(Box::new(q)),
    }),
    map(name_path_expression, |p| Var {
      name: NameRef::Np(p),
    }),
    simple_var,
  ))
  .parse(input)?;
  Ok((input, term))
}

fn operator_parens<X: Clone>(input: Span<X>) -> Res<Operator, X> {
  delimited(
    char('('),
    infix_symbol,
    context("closing parenthesis for operator reference", char(')')),
  )
  .parse(input)
}

fn operator_var<X: Clone>(input: Span<X>) -> Res<Term, X> {
  let (input, op) = operator_parens(input)?;
  Ok((
    input,
    Term::Var {
      name: NameRef::Op(op),
    },
  ))
}

fn simple_var<X: Clone>(input: Span<X>) -> Res<Term, X> {
  map(identifier, |i| {
    if i.as_str() == "_" {
      Term::Hole
    } else {
      var_id(i)
    }
  })
  .parse(input)
}

fn forall_parser<X: Clone>(input: Span<X>) -> Res<Term, X> {
  map(
    preceded(
      (char('{'), ws0),
      (
        terminated(identifier, (ws0, char(':'), ws0)),
        type_expression,
        preceded(
          (
            ws0,
            context("closing brace for forall type", char('}')),
            ws0,
            tag("->"),
            ws0,
          ),
          type_top_expression,
        ),
      ),
    ),
    |(name, typ, body)| forall(param(name, typ), body),
  )
  .parse(input)
}

/// `Pred` — the `Prop` alias for a proof-level type (`Sort 0`), the same
/// level the self-hosted parser gives it. `Pred` is a reserved name, so no
/// other arm here can match it; without this, `: Pred` on a type cannot
/// parse.
fn pred_parser<X: Clone>(input: Span<X>) -> Res<Term, X> {
  let (input, _) = tag("Pred")(input)?;
  // Word boundary: `Predicate` is an ordinary identifier, not the sort.
  let (input, _) = verify(
    peek(opt(anychar)),
    |c: &Option<char>| !matches!(c, Some(chars) if chars.is_alphanumeric() || *chars == '_'),
  )
  .parse(input)?;
  Ok((input, Term::Sort { level: 0 }))
}

fn type_base_expression<X: Clone>(input: Span<X>) -> Res<Term, X> {
  alt((sort_parser, pred_parser, application, variable, type_parens)).parse(input)
}

fn sort_parser<X: Clone>(input: Span<X>) -> Res<Term, X> {
  let (input, _) = tag("Sort")(input)?;
  let (input, _) = ws1(input)?;
  // `Sort N`, `Sort u`, or `Sort (max u v)`. The Rust host has no universe
  // polymorphism (`Term::Sort` carries a concrete `u64`; that work is
  // self-hosted only), so a symbolic/parenthesized level is PARSED and
  // approximated as level 1. Accepting the syntax keeps the host able to
  // read the same corpus; the self-hosted checker is what reasons about
  // `SortLevel.var`.
  let (input, level) = alt((
    map(digit1, |s: Span<X>| {
      s.fragment().parse::<u64>().unwrap_or(0)
    }),
    map(identifier, |_| 1u64),
    map(
      delimited((tag("("), ws0), take_until(")"), (ws0, tag(")"))),
      |_| 1u64,
    ),
  ))
  .parse(input)?;
  Ok((input, Term::Sort { level }))
}

fn pi_type_expression<X: Clone>(input: Span<X>) -> Res<Term, X> {
  map(
    separated_pair(
      alt((
        map(
          delimited(
            (char('('), ws0),
            // A named binder's domain may itself be an arrow: a class
            // parameter like `(bind : (A : Type) -> (f : A -> M B) -> M B)`
            // has `(f : A -> M B) ->` in its telescope. `type_base_expression`
            // stopped at the inner `->`, so the whole parameter-list parse
            // failed ("unexpected character") and `proofs/src/lawful.mo`
            // could not even be parsed by the host. The closing `)` bounds
            // the inner expression, so this cannot swallow the outer `->`.
            separated_pair(identifier, (ws0, char(':'), ws0), type_expression),
            (
              ws0,
              context("closing parenthesis for function type parameter", char(')')),
            ),
          ),
          |(n, t)| (Some(n), t),
        ),
        map(type_base_expression, |t| (None, t)),
      )),
      (ws0, tag("->"), ws0),
      type_expression,
    ),
    |((arg_name, arg), ret)| pi_name(arg_name, arg, ret),
  )
  .parse(input)
}

fn type_parens<X: Clone>(input: Span<X>) -> Res<Term, X> {
  delimited(
    terminated(tag("("), ws0),
    type_expression,
    preceded(
      ws0,
      context("closing parenthesis for type expression", tag(")")),
    ),
  )
  .parse(input)
}

fn type_expression<X: Clone>(input: Span<X>) -> Res<Term, X> {
  let extra = input.extra().clone();
  let input = input.map_extra(|_| ());
  set_res_extra(
    alt((pi_type_expression, type_base_expression)).parse(input),
    extra,
  )
}

fn type_top_expression<X: Clone>(input: Span<X>) -> Res<Term, X> {
  alt((forall_parser, type_expression)).parse(input)
}

fn type_annotation<X: Clone>(input: Span<X>) -> Res<Term, X> {
  preceded((char(':'), ws0), type_expression).parse(input)
}

fn def_type_annotation<X: Clone>(input: Span<X>) -> Res<Term, X> {
  preceded((char(':'), ws0), type_top_expression).parse(input)
}

fn opt_type_annotation<X: Clone>(input: Span<X>) -> Res<Term, X> {
  alt((type_annotation, success(Hole))).parse(input)
}

/// The result sort of an INDUCTIVE (or class) head: `Sort N`, `Sort u`, or
/// `Sort (max u v)`.
///
/// Differs from `sort_parser` in exactly one way: a BARE symbolic level
/// (`Sort w`) approximates to the BOTTOM universe (`Sort 0`) rather than 1.
/// A bare symbolic result sort is the "any universe, chosen at the use site"
/// spelling (`type Sigma (A : Sort u) (B : A -> Sort v) : Sort w`), and the
/// host has no level
/// variables to instantiate it with. Bottom is the permissive choice: every
/// concrete use is then accepted by cumulativity, which is what lets the
/// `Exists` alias (`Sigma A P : Prop`) read in the host at all. The
/// parameterised/`max` form keeps the old level-1 approximation; only the
/// bare-variable spelling changes.
///
/// Deliberately used only at an inductive/class result-sort position, never
/// by `sort_parser` globally: a symbolic level written in an ordinary TYPE
/// expression keeps its existing (non-result) approximation.
fn inductive_sort_parser<X: Clone>(input: Span<X>) -> Res<Term, X> {
  let (input, _) = tag("Sort")(input)?;
  let (input, _) = ws1(input)?;
  let (input, level) = alt((
    map(digit1, |s: Span<X>| {
      s.fragment().parse::<u64>().unwrap_or(0)
    }),
    map(identifier, |_| 0u64),
    map(
      delimited((tag("("), ws0), take_until(")"), (ws0, tag(")"))),
      |_| 1u64,
    ),
  ))
  .parse(input)?;
  Ok((input, Term::Sort { level }))
}

fn opt_inductive_type_annotation<X: Clone>(input: Span<X>) -> Res<Term, X> {
  alt((
    preceded(
      (char(':'), ws0),
      alt((inductive_sort_parser, type_expression)),
    ),
    success(Hole),
  ))
  .parse(input)
}

fn string_literal<X: Clone>(input: Span<X>) -> Res<Term, X> {
  let extra = input.extra().clone();
  let input = input.map_extra(|_| ());
  let original = input.clone();
  let (input, value) = set_res_extra(
    parse_string_literal(input.into_fragment())
      .map_err(|e| e.map(|f: nom::error::Error<&str>| f.into()))
      .map(|(i, v)| {
        let consumed = original.input_len() - i.len();
        (original.take_from(consumed), v)
      }),
    extra,
  )?;
  Ok((
    input,
    Term::Lit {
      value: Literal::Str { value },
    },
  ))
}

fn raw_string_literal<X: Clone>(input: Span<X>) -> Res<Term, X> {
  let extra = input.extra().clone();
  let input = input.map_extra(|_| ());
  let original = input.clone();
  let (input, value) = set_res_extra(
    parse_raw_string_literal(input.into_fragment())
      .map_err(|e| e.map(|f: nom::error::Error<&str>| f.into()))
      .map(|(i, v)| {
        let consumed = original.input_len() - i.len();
        (original.take_from(consumed), v)
      }),
    extra,
  )?;
  Ok((
    input,
    Term::Lit {
      value: Literal::Str { value },
    },
  ))
}

fn char_literal<X: Clone>(input: Span<X>) -> Res<Term, X> {
  let extra = input.extra().clone();
  let input = input.map_extra(|_| ());
  let original = input.clone();
  let (input, value) = set_res_extra(
    parse_char_literal(input.into_fragment())
      .map_err(|e| e.map(|f: nom::error::Error<&str>| f.into()))
      .map(|(i, v)| {
        let consumed = original.input_len() - i.len();
        (original.take_from(consumed), v)
      }),
    extra,
  )?;
  Ok((
    input,
    Term::Lit {
      value: Literal::Char { value },
    },
  ))
}

fn num_suffix_parser<X: Clone>(input: Span<X>) -> Res<NumSuffix, X> {
  let suffixes = alt((
    tag("i8"),
    tag("i16"),
    tag("i32"),
    tag("i64"),
    tag("u8"),
    tag("u16"),
    tag("u32"),
    tag("u64"),
    tag("f32"),
    tag("f64"),
  ));
  let (input, s) = recognize(opt(suffixes)).parse(input)?;
  let suffix = if s.fragment().is_empty() {
    NumSuffix::I64
  } else {
    NumSuffix::from_suffix(s.fragment()).unwrap_or(NumSuffix::I64)
  };
  Ok((input, suffix))
}

/// The canonical-payload gate for integer literals: every literal is
/// either in range for its suffix or a parse error — never a silently
/// masked, non-canonical payload (the `Literal::Num`/`IrLit::Num`
/// invariant; `mask_to_suffix` re-establishes it at every native, the
/// parser is where it starts). Shared with the checker's literal-retag
/// validation (`core_check.rs`), which applies the same gate when a
/// bare literal is retagged to a narrower expected type.
pub(crate) fn int_fits_suffix(value: i64, suffix: NumSuffix) -> bool {
  match suffix {
    NumSuffix::I8 => (-128..=127).contains(&value),
    NumSuffix::I16 => (-32768..=32767).contains(&value),
    NumSuffix::I32 => (-2147483648..=2147483647).contains(&value),
    NumSuffix::I64 => true,
    NumSuffix::U8 => (0..=255).contains(&value),
    NumSuffix::U16 => (0..=65535).contains(&value),
    NumSuffix::U32 => (0..=4294967295).contains(&value),
    // A U64 literal's payload is the bit-reinterpreted `u64` (the
    // overflow fallback in `num_literal`); every i64 payload is a valid
    // u64 bit pattern, so the u64 parse was already the only range
    // check there is.
    NumSuffix::U64 => true,
    // Integer digits with a float suffix never reach range validation —
    // `num_literal` routes them to a Float literal first.
    NumSuffix::F32 | NumSuffix::F64 => true,
  }
}

fn unsigned_suffix(suffix: NumSuffix) -> bool {
  matches!(
    suffix,
    NumSuffix::U8 | NumSuffix::U16 | NumSuffix::U32 | NumSuffix::U64
  )
}

/// An F32-tagged float payload always holds the f32-rounded value
/// (`(v as f32) as f64`) — the float half of the canonical-payload
/// invariant; the F32 natives and `F32.to_string` rely on it. Shared
/// with the checker's literal retag (`core_check.rs`), which rounds the
/// same way when a bare `F64`-tagged literal retags to `F32`.
pub(crate) fn round_f32(value: f64, suffix: NumSuffix) -> f64 {
  if suffix == NumSuffix::F32 {
    value as f32 as f64
  } else {
    value
  }
}

/// `0xBADBEEF` / `0XFF` hex integer literals, with the same optional
/// leading `-` and trailing numeric suffix (`0xFFu32`) as `num_literal`.
/// Parses the digits as `u64` (not `i64`, unlike `num_literal`) and
/// bit-reinterprets — so a full-width literal like
/// `0xFFFFFFFFFFFFFFFFu64` round-trips correctly (as `u64::MAX`, stored
/// as `-1` in the shared `i64` payload) instead of being rejected for
/// having the top bit set, which `i64::from_str_radix` would do.
/// Range-validates against the suffix on the u64 magnitude: a positive
/// `0x8000000000000000` (2^63) used to wrap silently into a negative
/// i64 payload; now it is an error (or `u64`, whose full range stays
/// accepted). A float suffix cannot occur here: `f`, `6`, `4` are all
/// hex digits, so `hex_digit1` swallows `0xFFf64` whole as the integer
/// `0xFFf64` — the `f32`/`f64` arm in `fits` is an unreachable gate.
fn hex_literal<X: Clone>(input: Span<X>) -> Res<Term, X> {
  let (input, sign) = opt(char('-')).parse(input)?;
  let (input, _) = alt((tag("0x"), tag("0X"))).parse(input)?;
  let (input, digits) = hex_digit1(input)?;
  let (input, suffix) = num_suffix_parser(input)?;
  let negative = sign.is_some();
  if negative && unsigned_suffix(suffix) {
    return Err(nom::Err::Failure(ParseError::new(
      input.clone(),
      error::ParseErrorKind::Native(format!(
        "negative hex literal '-0x{}' cannot have unsigned suffix '{}'",
        digits.fragment(),
        suffix.type_name()
      )),
    )));
  }
  let unsigned: u64 = u64::from_str_radix(digits.fragment(), 16).map_err(|_| {
    nom::Err::Failure(ParseError::new(
      input.clone(),
      error::ParseErrorKind::Native(format!("invalid hex literal '0x{}'", digits.fragment())),
    ))
  })?;
  let fits = match suffix {
    NumSuffix::I8 => unsigned <= if negative { 128 } else { 127 },
    NumSuffix::I16 => unsigned <= if negative { 32768 } else { 32767 },
    NumSuffix::I32 => unsigned <= if negative { 2147483648 } else { 2147483647 },
    NumSuffix::I64 => {
      unsigned
        <= if negative {
          9223372036854775808
        } else {
          9223372036854775807
        }
    }
    NumSuffix::U8 => unsigned <= 255,
    NumSuffix::U16 => unsigned <= 65535,
    NumSuffix::U32 => unsigned <= 4294967295,
    NumSuffix::U64 => true,
    NumSuffix::F32 | NumSuffix::F64 => false,
  };
  if !fits {
    return Err(nom::Err::Failure(ParseError::new(
      input.clone(),
      error::ParseErrorKind::Native(format!(
        "hex literal '0x{}' is out of range for '{}'",
        digits.fragment(),
        suffix.type_name()
      )),
    )));
  }
  let magnitude = unsigned as i64;
  let value = if negative {
    magnitude.wrapping_neg()
  } else {
    magnitude
  };
  Ok((input, num_suffix(value, suffix)))
}

/// The out-of-range failure for `num_literal` — a standalone fn rather
/// than a closure, because a closure cannot name the span's lifetime in
/// its return type and nom requires the error to borrow from it.
fn num_out_of_range<'a, X: Clone>(
  input: Span<'a, X>,
  text: &str,
  suffix: NumSuffix,
) -> nom::Err<E<'a, X>> {
  nom::Err::Failure(ParseError::new(
    input,
    error::ParseErrorKind::Native(format!(
      "numeric literal '{}' is out of range for '{}'",
      text,
      suffix.type_name()
    )),
  ))
}

/// Decimal integer literals, with an optional leading `-` and one of the
/// ten numeric suffixes. Three canonicalization rules (corpus-audited
/// clean before landing, so all three are honest parse errors rather
/// than behavior changes for existing code):
/// - integer digits with an `f32`/`f64` suffix are a FLOAT literal
///   (`33f64` is `33.0f64`), not a `Num` tagged with a float suffix —
///   the tagged shape was unreadable by every float consumer;
/// - a negative literal with an unsigned suffix is an error;
/// - every literal is range-validated against its suffix, and a
///   decimal `u64` above `i64::MAX` falls back to a `u64` parse and
///   bit-reinterprets into the shared i64 payload (the same maneuver
///   `hex_literal` always used) — so `18446744073709551615u64` and
///   `0xFFFFFFFFFFFFFFFFu64` finally agree on the payload `-1`.
fn num_literal<X: Clone>(input: Span<X>) -> Res<Term, X> {
  let (input, num_str) = recognize(pair(opt(char('-')), digit1)).parse(input)?;
  let (input, suffix) = num_suffix_parser(input)?;
  if matches!(suffix, NumSuffix::F32 | NumSuffix::F64) {
    let value: f64 = num_str.fragment().parse().unwrap_or(0.0);
    return Ok((input, float_suffix(round_f32(value, suffix), suffix)));
  }
  let negative = num_str.fragment().starts_with('-');
  if negative && unsigned_suffix(suffix) {
    return Err(nom::Err::Failure(ParseError::new(
      input.clone(),
      error::ParseErrorKind::Native(format!(
        "negative literal '{}' cannot have unsigned suffix '{}'",
        num_str.fragment(),
        suffix.type_name()
      )),
    )));
  }
  let value: i64 = if let Ok(v) = num_str.fragment().parse::<i64>() {
    v
  } else if suffix == NumSuffix::U64 && !negative {
    match num_str.fragment().parse::<u64>() {
      Ok(u) => u as i64,
      Err(_) => return Err(num_out_of_range(input, num_str.fragment(), suffix)),
    }
  } else {
    return Err(num_out_of_range(input, num_str.fragment(), suffix));
  };
  if !int_fits_suffix(value, suffix) {
    return Err(num_out_of_range(input, num_str.fragment(), suffix));
  }
  Ok((input, num_suffix(value, suffix)))
}

fn float_literal<X: Clone>(input: Span<X>) -> Res<Term, X> {
  let (input, s) = recognize((
    opt(char('-')),
    take_while(|c: char| c.is_ascii_digit()),
    char('.'),
    take_while(|c: char| c.is_ascii_digit()),
  ))
  .parse(input)?;
  let value: f64 = s.fragment().parse().unwrap_or(0.0);
  let (input, suffix) = float_suffix_parser(input)?;
  Ok((input, float_suffix(round_f32(value, suffix), suffix)))
}

fn float_suffix_parser<X: Clone>(input: Span<X>) -> Res<NumSuffix, X> {
  let (input, s) = recognize(opt(alt((tag("f32"), tag("f64"))))).parse(input)?;
  let suffix = if s.fragment().is_empty() {
    NumSuffix::F64
  } else {
    NumSuffix::from_suffix(s.fragment()).unwrap_or(NumSuffix::F64)
  };
  Ok((input, suffix))
}

fn lam_param<X: Clone>(input: Span<X>) -> Res<Param, X> {
  alt((
    map(identifier, |i| param(i, Hole)),
    delimited(
      (char('('), ws0),
      map(
        pair(
          terminated(identifier, ws0),
          pair(
            opt_type_annotation,
            opt(preceded((ws0, tag(":="), ws0), term_inner)),
          ),
        ),
        |(name, (typ, default))| param_with_default(name, typ, default),
      ),
      (
        ws0,
        context("closing parenthesis for function parameter", char(')')),
      ),
    ),
  ))
  .parse(input)
}

/// `lam_param`, but ALSO accepting a destructured form (`({ x, y } :
/// Type)`, requires an explicit type annotation -- same restriction
/// `def_param`'s own destructured alternative has, and for the same
/// reason: nothing else could resolve the pattern's target constructor
/// otherwise). `plans/implementations/struct-field-destructuring.md`'s
/// Phase 4 -- unlike Phase 3's `def_param`, this is NOT wired into
/// `lam_param` itself: `lam_param` has two OTHER call sites
/// (`class_parser`/`inductive_parser`) parsing a `class`/`type`
/// declaration's own GENERIC TYPE params, not value-level function
/// parameters -- destructuring a type variable is meaningless, so only
/// `lambda` (the actual `\x => ...` anonymous-function literal) gets
/// this alternative. Reuses `ParsedParam` (`def_param`'s own wrapper
/// type) rather than a duplicate lambda-specific one -- same shape,
/// same meaning.
fn lam_param_destructurable<X: Clone>(input: Span<X>) -> Res<ParsedParam, X> {
  alt((
    map(
      delimited(
        (char('('), ws0),
        separated_pair(struct_pattern_parser, ws0, type_annotation),
        (
          ws0,
          context("closing parenthesis for function parameter", char(')')),
        ),
      ),
      |(fp, typ)| {
        let name = Identifier::gensym("__struct_param");
        ParsedParam::Destructured(param(name, typ), fp)
      },
    ),
    map(lam_param, ParsedParam::Plain),
  ))
  .parse(input)
}

/// `#[arg]`-style attributes on a single named constructor parameter, e.g.
/// `compile (#[arg] verbose : Bool)` — consumed by `#[derive_cli]`
/// generation (`motes/clap/src/args.mo`'s `derive_cli_meta`). Only meaningful ahead of the
/// named-identifiers-with-type-annotation form below; the bare-type-only
/// form (`some (A)`) has no name to attach per-field metadata to.
fn cons_param<X: Clone>(input: Span<X>) -> Res<Vec<Param>, X> {
  alt((
    map(identifier, |t| vec![param(id(""), ivar(t))]),
    delimited(
      (char('('), ws0),
      map(
        (
          opt_attributes,
          ws0,
          alt((
            map(
              separated_pair(many1(terminated(identifier, ws0)), ws0, type_annotation),
              |(ids, typ)| {
                ids
                  .into_iter()
                  .map(|i| param(i, typ.clone()))
                  .collect::<Vec<Param>>()
              },
            ),
            map(type_expression, |t| vec![param(id(""), t)]),
          )),
        ),
        |(attrs, _, params): (Vec<Attribute>, _, Vec<Param>)| {
          if attrs.is_empty() {
            params
          } else {
            params
              .into_iter()
              .map(|p| param_with_attrs(p, attrs.clone()))
              .collect()
          }
        },
      ),
      (
        ws0,
        context("closing parenthesis for constructor parameter", char(')')),
      ),
    ),
  ))
  .parse(input)
}
fn cons_params<X: Clone>(input: Span<X>) -> Res<Vec<Param>, X> {
  fold_many0(
    terminated(cons_param, ws0),
    Vec::new,
    |mut acc: Vec<_>, mut items: Vec<_>| {
      acc.append(&mut items);
      acc
    },
  )
  .parse(input)
}

fn implicit_param<X: Clone>(input: Span<X>) -> Res<Vec<Param>, X> {
  delimited(
    (char('{'), ws0),
    map(
      separated_pair(many1(terminated(identifier, ws0)), ws0, type_annotation),
      |(ids, typ)| ids.into_iter().map(|i| param(i, typ.clone())).collect(),
    ),
    (
      ws0,
      context("closing brace for implicit parameters", char('}')),
    ),
  )
  .parse(input)
}

fn implicit_params<X: Clone>(input: Span<X>) -> Res<Vec<Param>, X> {
  fold_many0(
    terminated(implicit_param, ws0),
    Vec::new,
    |mut acc: Vec<_>, mut items: Vec<_>| {
      acc.append(&mut items);
      acc
    },
  )
  .parse(input)
}

/// A single `def`/`lam` parameter as parsed: either an ordinary explicit
/// param (`(x : T)`, unchanged), or a destructured one (`({ x, y } : T)`,
/// `plans/implementations/struct-field-destructuring.md`'s Phase 3) --
/// paired with the `FieldPattern` a wrapping `match` needs to actually
/// bind `x`/`y` from the gensym'd `Param` this variant also carries. Kept
/// as a thin wrapper (rather than adding a pattern slot to `Param` itself)
/// so every OTHER `Param` consumer (`Pi`/`Lam` construction, `eval.rs`
/// substitution, ...) needs no changes at all — a `Destructured` entry's
/// own `Param` is an ordinary, real binder by the time it reaches any of
/// them; only `def_parser` (see below) ever inspects the `FieldPattern`
/// half, to wrap the body in one extra `match` per `Destructured` param
/// before building the final `Lam` chain.
#[derive(Debug, Clone, PartialEq)]
enum ParsedParam {
  Plain(Param),
  Destructured(Param, FieldPattern),
}

fn def_param<X: Clone>(input: Span<X>) -> Res<Vec<ParsedParam>, X> {
  alt((
    // Destructured: `({ x, y } : Type)` -- exactly one gensym'd `Param`
    // (`Identifier::gensym`, same convention `raise_core.rs` uses for
    // synthetic binder names) paired with the parsed `FieldPattern`.
    // Reuses `struct_pattern_parser` (Phase 1's own match-case pattern
    // grammar) verbatim -- same `{ field, other := binder, .. }` syntax,
    // same reason to share the parser rather than duplicate it. Tried
    // FIRST: `{` can never start `identifier`, so this never backtracks
    // into (or is shadowed by) the plain alternative below.
    map(
      delimited(
        (char('('), ws0),
        separated_pair(struct_pattern_parser, ws0, type_annotation),
        (
          ws0,
          context("closing parenthesis for function parameters", char(')')),
        ),
      ),
      |(fp, typ)| {
        let name = Identifier::gensym("__struct_param");
        vec![ParsedParam::Destructured(param(name, typ), fp)]
      },
    ),
    // Existing: `(id+ : Type)`, unchanged.
    delimited(
      (char('('), ws0),
      map(
        separated_pair(many1(terminated(identifier, ws0)), ws0, type_annotation),
        |(ids, typ)| {
          ids
            .into_iter()
            .map(|i| ParsedParam::Plain(param(i, typ.clone())))
            .collect()
        },
      ),
      (
        ws0,
        context("closing parenthesis for function parameters", char(')')),
      ),
    ),
  ))
  .parse(input)
}
/// A `def`'s own top-level parameter list, in EITHER of two spellings:
/// one brace block (`{x : T, y : T2 := default}`, per `plans/
/// implementations/named-field-construction.md`'s Phase 3 -- tried
/// FIRST, via the same `struct_inner_parser` a `struct` declaration's own
/// body uses, so `:=` defaults are supported here the same way), or the
/// existing space-separated parenthesized groups (`(x : T) (y : T2)`,
/// unchanged, no `:=` support). `alt` backtracks cleanly to the second
/// alternative on the first alternative's failure (this position never
/// starts with `{` for the paren form, and `struct_inner_parser` itself
/// only commits past its own opening `{` on a genuine parse failure of
/// its *own* grammar afterward, not a mismatched leading character) --
/// unlike `lang/`'s own hand-written parser (see that plan's Phase 7),
/// `nom`'s combinators don't need an explicit resumption-point trick
/// here. Applies to the WHOLE parameter list at once, matching `struct`/
/// `type` constructors' own all-or-nothing brace-vs-paren convention --
/// no mixing the two forms in one `def`.
///
/// A single, comma-less field (`{ x : T }`) is NOT reachable here at all:
/// `implicit_params` (this file, run immediately before `def_params` in
/// `def_parser`) already consumes that exact shape as an implicit/forall
/// parameter, and `struct_inner_parser`'s own `many1` requires at least
/// one field regardless -- so the boundary case needs no extra
/// disambiguation logic in THIS function, only the (pre-existing,
/// unchanged) ordering of `implicit_params` before `def_params`.
fn def_params<X: Clone>(input: Span<X>) -> Res<Vec<ParsedParam>, X> {
  alt((
    // `terminated(.., ws0)`: mirrors the paren alternative's OWN trailing-
    // whitespace consumption below (`fold_many0(terminated(def_param,
    // ws0), ..)` eats the space after each param group as it goes) --
    // without this, the space between the closing `}` and this def's
    // `: ReturnType` annotation is left unconsumed, and `def_type_
    // annotation` (which does NOT skip leading whitespace itself) fails
    // immediately on it. This is the WHOLE-param-list brace-declaration
    // convenience (`named-field-construction.md`'s own Phase 3) -- an
    // entirely different feature from `def_param`'s OWN destructured
    // alternative just above (that one destructures ONE parenthesized
    // param's BINDER; this one spells the ENTIRE param list as one brace
    // block, no parens, no destructuring) -- never ambiguous with it: this
    // alternative only ever matches at the position `def_params` itself
    // starts (never inside an already-open `(`), so a `({ x, y } : T)`
    // destructured param can never be mistaken for it.
    terminated(
      map(struct_inner_parser, |fields: Vec<StructField>| {
        fields
          .into_iter()
          .map(|f| ParsedParam::Plain(stru_field_to_def_param(f)))
          .collect()
      }),
      ws0,
    ),
    fold_many0(
      terminated(def_param, ws0),
      Vec::new,
      |mut acc: Vec<_>, mut items: Vec<_>| {
        acc.append(&mut items);
        acc
      },
    ),
  ))
  .parse(input)
}

fn macro_call<X: Clone>(input: Span<X>) -> Res<Term, X> {
  let (input, name) = identifier(input)?;
  let (input, _) = char('!')(input)?;
  Ok((
    input,
    Term::Var {
      name: NameRef::Macro(name),
    },
  ))
}

/// An atomic term that does NOT include juxtaposition application, operator_var,
/// or type_expression. Guaranteed to terminate without recursive application parsing.
/// Used for application function and args.
fn term_inner<X: Clone>(input: Span<X>) -> Res<Term, X> {
  alt((
    // Raw strings must be tried before `variable`: `r` is a valid identifier,
    // so `r"..."` / `r#"..."#` would otherwise have `r` consumed as a bare
    // identifier and the opening `"...` left dangling. `raw_string_literal`
    // fails fast (one byte) for anything not starting with `r"` / `r#"`, so
    // a real identifier named `r` or `regex` falls through unchanged.
    raw_string_literal,
    quote_parser,
    do_parser,
    let_parser,
    if_parser,
    match_parser,
    ann_parser,
    macro_call,
    variable,
    literal,
    lambda,
    tuple_or_parens,
  ))
  .parse(input)
}

/// A non-application term — `type_expression`, `term_inner`, plus standalone operator references.
/// `type_expression` is tried before `term_inner` to match the old `base_term` ordering
/// where `type_expression` was before `variable`, ensuring type expressions like `A -> B`
/// are parsed correctly inside parens.
fn non_app_term<X: Clone>(input: Span<X>) -> Res<Term, X> {
  alt((
    // Raw strings are tried before `type_expression` (which would otherwise
    // parse the leading `r` as a type variable) and before `term_inner` (whose
    // `variable` arm would do the same as a term variable). `raw_string_literal`
    // fails fast for anything not starting with `r"` / `r#"`, so ordinary type
    // expressions and terms are unaffected.
    raw_string_literal,
    type_expression,
    term_inner,
    return_shorthand_parser,
    operator_var,
  ))
  .parse(input)
}

fn application<X: Clone>(input: Span<X>) -> Res<Term, X> {
  // The function position must be a name/path, macro call, or parenthesized expression.
  // Literals, lambdas, etc. cannot be function heads — without this restriction,
  // `12 x` would parse as `App(12, x)` instead of just `12` followed by `x`.
  //
  // Raw strings `r"..."` / `r#"..."#` are NOT application heads either: `r` is a
  // valid identifier, but the opening `"`/`#"` immediately follows it with no
  // whitespace, so `many1`'s `preceded(ws1, term_inner)` / `parens` cannot match
  // and `application` fails — `base_term` then falls through to `non_app_term`,
  // where `raw_string_literal` (placed ahead of `type_expression` and
  // `term_inner`) handles it. A bare `r` used as a real function variable
  // (e.g. `r x`, followed by whitespace) still parses as an application.
  let (input, fun) = alt((macro_call, variable, parens)).parse(input)?;
  // `f #Named.Instance args` -- an explicit dict hint. The host only needs
  // parse-level parity here (the dict-pass half is self-hosted): consume
  // and DISCARD the marker, so `f #Ins` with no further args must parse
  // too -- hence many0 when a hint was present, many1 otherwise.
  let (input, hint) = opt(preceded(
    ws1,
    preceded(
      tag("#"),
      preceded(
        ws0,
        alt((
          name_path_expression,
          map(identifier, |i| NamePath::new(vec![i])),
        )),
      ),
    ),
  ))
  .parse(input)?;
  let (input, args) = if hint.is_some() {
    let (input, args) = many0(alt((preceded(ws1, term_inner), parens))).parse(input)?;
    (input, args)
  } else {
    let (input, args) = many1(alt((preceded(ws1, term_inner), parens))).parse(input)?;
    (input, args)
  };

  Ok((input, apps(fun, args)))
}

fn lambda<X: Clone>(input: Span<X>) -> Res<Term, X> {
  let (input, _) = alt((tag("\\"), terminated(tag("fn"), ws1), tag("ꟛ"))).parse(input)?;
  let (input, _) = ws0(input)?;
  let (input, parsed_params) = many1(terminated(lam_param_destructurable, ws0)).parse(input)?;
  let (input, _) = ws0(input)?;
  let (input, _) = tag("=>")(input)?;
  let (input, _) = ws0(input)?;
  let (input, body) = term(input)?;

  // Same "wrap `body` once per destructured param, then `lams` the
  // whole thing" shape as `def_parser`'s own Phase 3 handling -- see its
  // own comment for why wrap order doesn't matter for correctness here.
  let mut body = body;
  for pp in parsed_params.iter().rev() {
    if let ParsedParam::Destructured(param, fp) = pp {
      body = match_term(
        var_id(param.name.clone()),
        vec![case_with_field_pattern(id(""), fp.clone(), body)],
      );
    }
  }
  let params: Vec<Param> = parsed_params.iter().map(parsed_param_as_param).collect();

  Ok((input, lams(params, body)))
}

fn assignment_operator<X: Clone>(input: Span<X>) -> Res<(), X> {
  map(preceded(ws0, tag(":=")), |_| ()).parse(input)
}

fn parens<X: Clone>(input: Span<X>) -> Res<Term, X> {
  delimited(
    terminated(tag("("), ws0),
    term,
    preceded(ws0, context("closing parenthesis for expression", tag(")"))),
  )
  .parse(input)
}

fn tuple_or_parens<X: Clone>(input: Span<X>) -> Res<Term, X> {
  let (input, _) = (char('('), ws0).parse(input)?;
  let (input, first) = term(input)?;
  let (input, _) = ws0(input)?;
  let (input, has_comma) = opt(char(',')).parse(input)?;
  if has_comma.is_some() {
    let (input, _) = ws0(input)?;
    let (input, mut rest) = many0(terminated(term, (ws0, opt(char(',')), ws0))).parse(input)?;
    let mut elements = vec![first];
    elements.append(&mut rest);
    let (input, _) = (ws0, char(')')).parse(input)?;
    Ok((input, desugar_tuple_literal(elements)))
  } else {
    let (input, _) = char(')')(input)?;
    Ok((input, first))
  }
}

fn desugar_tuple_literal(elements: Vec<Term>) -> Term {
  let pair = pvar(vec!["Pair", "pair"]);
  let mut iter = elements.into_iter().rev();
  let last = iter.next().unwrap();
  let mut acc = last;
  for elem in iter {
    acc = app(app(pair.clone(), elem), acc);
  }
  acc
}

/// A match case's constructor name: `mk`, `AType.mk`, or `a::AType.mk`.
///
/// Returns the constructor's BARE last segment plus its OWNER when the
/// source qualified it. The owner excludes the constructor's own name
/// (`a::AType.mk` -> `a::AType`), matching `MatchCase.typ_name`.
///
/// The `::` form is what names a type across modules, and it is the only
/// spelling that can tell two modules' same-named types apart -- dropping
/// it (as a plain identifier chain did) left a qualified pattern
/// unparseable and the qualifier discarded when it did parse.
fn constructor_name<X: Clone>(input: Span<X>) -> Res<(Identifier, Option<NamePath>), X> {
  match qualified_name_expression(input.clone()) {
    Ok((rest, qn)) => {
      // The LAST name segment is the constructor; everything before it is
      // the owner, carried together with its written module half.
      let con = qn.name.last().clone();
      let mut owner_segs: Vec<Identifier> = qn.module.segments().to_vec();
      owner_segs.extend(qn.name.segments().iter().take(qn.name.len() - 1).cloned());
      Ok((rest, (con, Some(NamePath::new(owner_segs)))))
    }
    Err(_) => {
      let (rest, first) = identifier(input)?;
      let (rest, more) = many0(preceded((ws0, char('.'), ws0), identifier)).parse(rest)?;
      if more.is_empty() {
        Ok((rest, (first, None)))
      } else {
        let con = more.last().unwrap().clone();
        // Every dotted segment but the last is the owner.
        let owner_tail: Vec<Identifier> = more[..more.len() - 1].to_vec();
        if owner_tail.is_empty() {
          Ok((rest, (con, None)))
        } else {
          let mut owner: Vec<Identifier> = vec![first];
          owner.extend(owner_tail);
          Ok((rest, (con, Some(NamePath::new(owner)))))
        }
      }
    }
  }
}

/// One `field` / `field := binder` item inside a `{ ... }` match-case
/// pattern (`struct_pattern_parser`), mirroring `struct_val_field_parser`
/// but with an identifier binder instead of an arbitrary term. Punning
/// (`field` alone) yields `(field, field)`.
fn field_pattern_item<X: Clone>(input: Span<X>) -> Res<(Identifier, Identifier), X> {
  map(
    pair(
      identifier,
      opt(preceded((ws0, assignment_operator, ws0), identifier)),
    ),
    |(name, rename)| match rename {
      Some(binder) => (name, binder),
      None => (name.clone(), name),
    },
  )
  .parse(input)
}

/// `{ field, other := binder, .. }` -- a field-pattern destructuring
/// clause, shared by bare (`{ ... }`) and named-constructor
/// (`ConsName { ... }`) match-case forms and by parameter-position
/// destructuring (Phase 3/4). Mirrors `struct_or_update_parser`'s
/// brace-content style. `many0` (not `many1`, unlike `struct_inner_parser`)
/// -- `{ }` alone (destructuring a zero-field constructor) is legal here.
fn struct_pattern_parser<X: Clone>(input: Span<X>) -> Res<FieldPattern, X> {
  delimited(
    (char('{'), ws0),
    map(
      pair(
        many0(terminated(field_pattern_item, (ws0, opt(char(',')), ws0))),
        opt(terminated(tag(".."), ws0)),
      ),
      |(fields, rest)| FieldPattern {
        fields,
        rest: rest.is_some(),
      },
    ),
    (ws0, context("closing brace for field pattern", char('}'))),
  )
  .parse(input)
}

/// Bare `{ ... }` match-case pattern -- no constructor name. Parses to
/// `case_with_field_pattern(id(""), ..)`, reusing the codebase's existing
/// "anonymous"/"no name" convention (see `cons_param`'s own unnamed-field
/// case) as the placeholder resolved at elaboration time against the
/// scrutinee's sole constructor.
fn match_case_bare_field_pattern<X: Clone>(input: Span<X>) -> Res<MatchCase, X> {
  map(
    separated_pair(struct_pattern_parser, (ws0, tag("=>"), ws0), term),
    |(fp, value)| case_with_field_pattern(id(""), fp, value),
  )
  .parse(input)
}

/// `ConsName { ... }` match-case pattern -- the Rust-enum-struct-variant
/// case, legal against any constructor (of any inductive) whose params
/// are all named.
fn match_case_named_field_pattern<X: Clone>(input: Span<X>) -> Res<MatchCase, X> {
  map(
    separated_pair(
      separated_pair(constructor_name, ws0, struct_pattern_parser),
      (ws0, tag("=>"), ws0),
      term,
    ),
    |(((name, owner), fp), value)| case_with_field_pattern_owned(name, fp, owner, value),
  )
  .parse(input)
}

/// The pre-existing, purely positional match-case pattern (`mk x y =>
/// ...`), unchanged.
fn match_case_positional<X: Clone>(input: Span<X>) -> Res<MatchCase, X> {
  map(
    separated_pair(
      separated_pair(constructor_name, ws0, many0(terminated(identifier, ws0))),
      (ws0, tag("=>"), ws0),
      term,
    ),
    |(((name, owner), args), value)| case_owned(name, args, owner, value),
  )
  .parse(input)
}

/// Three alternatives, tried in order, no ambiguity: bare-`{`-first
/// (starts on `{`, distinct from the other two which both start on
/// `identifier`); then named+brace vs. named+positional, which diverge
/// right after `constructor_name` (`{` vs. an identifier or `=>`) --
/// `constructor_name` itself is cheap to re-parse on backtrack (a plain
/// identifier chain, no nested `alt`).
fn match_case_parser<X: Clone>(input: Span<X>) -> Res<MatchCase, X> {
  alt((
    match_case_bare_field_pattern,
    match_case_named_field_pattern,
    match_case_positional,
  ))
  .parse(input)
}

fn match_parser<X: Clone>(input: Span<X>) -> Res<Term, X> {
  let (input, _) = tag("match")(input)?;
  let (input, _) = ws0(input)?;
  let (input, value) = term(input)?;
  let (input, _) = ws0(input)?;
  let (input, _) = tag("{")(input)?;
  let (input, cases) =
    many1(delimited(ws0, match_case_parser, (ws0, opt(char(','))))).parse(input)?;
  let (input, _) = ws0(input)?;
  let (input, _) = context("closing brace for match body", tag("}")).parse(input)?;

  Ok((input, match_term(value, cases)))
}

enum DoStatement {
  Let {
    name: Identifier,
    value: Term,
    typ: Term,
  },
  Bind {
    name: Identifier,
    value: Term,
    typ: Term,
  },
  Return {
    value: Term,
  },
  Expr {
    value: Term,
  },
}

fn do_statement<X: Clone>(input: Span<X>) -> Res<DoStatement, X> {
  alt((
    map(
      preceded((tag("return"), ws1), (term, opt(char(';')))),
      |(value, _)| DoStatement::Return { value },
    ),
    map(
      (
        delimited(
          (tag("let"), ws1),
          (terminated(name, ws0), opt_type_annotation),
          delimited(ws0, tag("<-"), ws0),
        ),
        terminated(term, opt(char(';'))),
      ),
      |((name, typ), value)| DoStatement::Bind { name, value, typ },
    ),
    map(
      (
        delimited(
          (tag("let"), ws1),
          (terminated(name, ws0), opt_type_annotation),
          delimited(ws0, assignment_operator, ws0),
        ),
        terminated(term, opt(char(';'))),
      ),
      |((name, typ), value)| DoStatement::Let { name, value, typ },
    ),
    map((term, opt(char(';'))), |(value, _)| DoStatement::Expr {
      value,
    }),
  ))
  .parse(input)
}

/// Custom parser for do block statements that preserves error positions.
/// Unlike many0(preceded(ws0, do_statement)), this parser doesn't reset
/// the input position when a statement fails to parse, ensuring errors
/// point to the actual problem location rather than an earlier position.
/// This parser does NOT consume the closing brace - it leaves that for the caller.
fn do_statements_parser<X: Clone>(input: Span<X>) -> Res<Vec<DoStatement>, X> {
  let mut input = input;
  let mut stmts = Vec::new();

  loop {
    // Consume leading whitespace
    let (new_input, _) = ws0(input)?;
    input = new_input;

    // Try to parse a statement
    match preceded(ws0, do_statement).parse(input.clone()) {
      Ok((new_input, stmt)) => {
        stmts.push(stmt);
        input = new_input;
      }
      Err(e) => {
        // If we failed to parse a statement, check if it's because we hit the closing brace
        // or if it's a real error that should be propagated
        if char::<_, E<X>>('}')(input.clone()).is_ok() {
          // We're at the closing brace, stop successfully
          break;
        } else {
          // Real error - propagate it with its position preserved
          return Err(e);
        }
      }
    }
  }

  Ok((input, stmts))
}

fn do_parser<X: Clone>(input: Span<X>) -> Res<Term, X> {
  let (input, _) = tag("do")(input)?;
  let (input, _) = ws1(input)?;
  let (input, _) = char('{')(input)?;
  let (input, _) = ws0(input)?;

  let (input, stmts) = do_statements_parser(input)?;

  let (input, _) = ws0(input)?;
  let (input, _) = context("closing brace for do block", char('}')).parse(input)?;

  let body = desugar_do_statements(stmts);
  Ok((input, body))
}

/// `return expr` as a standalone term, meaning exactly what
/// `do { return expr }` already means there — a one-statement `do`
/// block reduced through the SAME `desugar_do_statements` `do_parser`
/// itself calls, so this is a new grammar ENTRY POINT into existing
/// semantics, not a new semantic path.
///
/// Registered in `non_app_term`'s `alt` (below), NOT in `term_inner`
/// itself, even though `non_app_term` is *built from* `term_inner` —
/// deliberately: `application`'s own bare-argument continuation
/// (`many1(alt((preceded(ws1, term_inner), parens)))`) reaches
/// `term_inner` directly, and registering this alternative THERE broke
/// a real, pre-existing do-block shape (confirmed by a real test
/// failure, `test_def_do_block_bind`): `let x <- get_value` followed on
/// the next line by `return x` desugars `get_value` through plain
/// `term`, which threads through `application` — with `return ...`
/// registered as a bare `term_inner` alternative, `application`'s arg
/// loop no longer stops at `return` the way it used to (nothing there
/// could previously start a valid bare argument), so it silently
/// swallowed the FOLLOWING `return x` as an extra unparenthesized
/// argument to `get_value` instead of leaving it for the do-block's own
/// next-statement parsing. Putting it in `non_app_term` instead keeps
/// it reachable everywhere `term`/`base_term` is (a def's body, an
/// `if`/`match` branch, a lambda body, ...) — matching every position
/// the full `do { ... }` form is already legal in — WITHOUT also making
/// it a valid bare application argument; `f (return x)`, fully
/// parenthesized, still works fine regardless (parens route through
/// `term` in full, independent of `application`'s own bare-arg
/// restriction).
fn return_shorthand_parser<X: Clone>(input: Span<X>) -> Res<Term, X> {
  let (input, value) = preceded((tag("return"), ws1), term).parse(input)?;
  Ok((
    input,
    desugar_do_statements(vec![DoStatement::Return { value }]),
  ))
}

fn desugar_do_statements(stmts: Vec<DoStatement>) -> Term {
  let mut stmts_iter = stmts.into_iter().rev();

  let mut body = match stmts_iter.next() {
    Some(DoStatement::Return { value }) => app(pvar(vec!["Monad", "pure"]), value),
    Some(DoStatement::Expr { value }) => value,
    Some(DoStatement::Let { name, value, typ }) => {
      lets(vec![LetVar { name, typ, value }], Term::Hole)
    }
    Some(DoStatement::Bind { name, value, typ }) => {
      let body = Term::Hole;
      let lambda_body = lets(
        vec![LetVar {
          name: name.clone(),
          typ: typ.clone(),
          value: Term::Hole,
        }],
        body,
      );
      let lambda = lam(param(name, typ), lambda_body);
      app(app(pvar(vec!["Monad", "bind"]), value), lambda)
    }
    None => Term::Hole,
  };

  for stmt in stmts_iter {
    match stmt {
      DoStatement::Return { value } => {
        body = app(pvar(vec!["Monad", "pure"]), value);
      }
      DoStatement::Expr { value } => {
        let underscore = param(id("_"), Term::Hole);
        let lambda = lam(underscore, body);
        body = app(app(pvar(vec!["Monad", "bind"]), value), lambda);
      }
      DoStatement::Let { name, value, typ } => {
        body = lets(vec![LetVar { name, typ, value }], body);
      }
      DoStatement::Bind { name, value, typ } => {
        let lambda = lam(param(name, typ), body);
        body = app(app(pvar(vec!["Monad", "bind"]), value), lambda);
      }
    }
  }

  body
}

fn ann_parser<X: Clone>(input: Span<X>) -> Res<Term, X> {
  delimited(
    (char('('), ws0),
    map(
      separated_pair(term, (ws0, char(':'), ws0), type_expression),
      |(term, typ)| Term::Ann {
        term: Box::new(term),
        typ: Box::new(typ),
      },
    ),
    (
      ws0,
      context("closing parenthesis for type annotation", char(')')),
    ),
  )
  .parse(input)
}

fn if_parser<X: Clone>(input: Span<X>) -> Res<Term, X> {
  let (input, _) = tag("if")(input)?;
  let (input, _) = ws0(input)?;
  let (input, value) = term(input)?;
  let (input, _) = ws0(input)?;
  let (input, _) = tag("then")(input)?;
  let (input, _) = ws0(input)?;
  let (input, then) = term(input)?;
  let (input, _) = ws0(input)?;
  let (input, _) = tag("else")(input)?;
  let (input, _) = ws0(input)?;
  let (input, els) = term(input)?;

  Ok((input, if_term(value, then, els)))
}

fn let_parser<X: Clone>(input: Span<X>) -> Res<Term, X> {
  let (input, _) = tag("let")(input)?;
  let (input, _) = ws1(input)?;
  let (input, let_vars) = many1(map(
    preceded(
      ws0,
      (
        terminated(
          (name, preceded(ws0, opt_type_annotation)),
          (ws0, assignment_operator),
        ),
        delimited(ws0, term, (ws0, opt(char(';')))),
      ),
    ),
    |((name, typ), value)| LetVar { name, typ, value },
  ))
  .parse(input)?;
  let (input, _) = ws0(input)?;
  let (input, _) = tag("in")(input)?;
  let (input, _) = ws1(input)?;
  let (input, term) = term(input)?;

  Ok((input, lets(let_vars, term)))
}

fn infix_symbol<X: Clone>(input: Span<X>) -> Res<Operator, X> {
  let (input, op) = alt([
    tag(">>="),
    tag("<*>"),
    tag("<|>"),
    tag("=="),
    tag("!="),
    tag(">="),
    tag("<="),
    tag(">>"),
    tag("<<"),
    tag("|>"),
    tag("<|"),
    tag("++"),
    tag("&&"),
    tag("||"),
    tag(">"),
    tag("<"),
    tag("="),
    tag("*"),
    tag("/"),
    tag("+"),
    tag("-"),
    tag("."),
    // No built-in meaning (unlike every other symbol above, which is
    // wired to a native or a prelude `infix` binding) — freed up from its
    // old role as the `@[...]` legacy attribute delimiter (see
    // `attribute_parser`) so library code can bind it to any function via
    // `infix (@) := someFunction`.
    tag("@"),
  ])
  .parse(input)?;

  Ok((input, Operator::new(op.into_fragment().into())))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Associativity {
  Left,
  Right,
}

fn operator_precedence(op: &Operator) -> Option<(u8, Associativity)> {
  match op.as_str() {
    "|>" => Some((5, Associativity::Left)),
    "<|" => Some((5, Associativity::Right)),
    ">>=" => Some((10, Associativity::Right)),
    "." => Some((12, Associativity::Right)),
    "<*>" => Some((15, Associativity::Left)),
    "<|>" => Some((20, Associativity::Left)),
    "||" => Some((25, Associativity::Right)),
    "&&" => Some((30, Associativity::Right)),
    "==" | "!=" | "=" | "<" | ">" | "<=" | ">=" => Some((40, Associativity::Left)),
    "++" | "@" => Some((50, Associativity::Right)),
    ">>" | "<<" => Some((60, Associativity::Left)),
    "+" | "-" => Some((65, Associativity::Left)),
    "*" | "/" => Some((70, Associativity::Left)),
    _ => None,
  }
}

fn operator<X: Clone>(input: Span<X>) -> Res<NameRef, X> {
  alt((
    map(infix_symbol, NameRef::Op),
    map(delimited(char('`'), identifier, char('`')), |i| {
      NameRef::Id(i)
    }),
  ))
  .parse(input)
}

/// A `use` path. `::` is the only spelling -- the corpus migration is
/// complete, so a dotted path is a parse error (the self-hosted mirror,
/// `use_path_sep` in `lang/src/parser.mo`, is `::`-only for the same
/// reason).
///
/// `use` is the ONLY form that takes `::`. `open` operates on names, not
/// files, and dotted names in expressions (`List.cons`, `x.field`,
/// `String.length`) stay dotted forever -- the separator is what tells a
/// module path apart from a name path at parse time, with no scope
/// knowledge needed. See plans/implementations/qualified-names.md.
///
/// Whitespace handling matches `path_expression` so `lang :: types`
/// parses like `lang::types`.
fn use_path_expression<X: Clone>(input: Span<X>) -> Res<ModulePath, X> {
  map(
    separated_pair(
      terminated(identifier, ws0),
      tag("::"),
      preceded(
        ws0,
        alt((
          use_path_expression,
          map(identifier, |i| ModulePath::new(vec![i])),
        )),
      ),
    ),
    |(left, right)| ModulePath::new(vec![left]).extend(right),
  )
  .parse(input)
}

/// A `.`-separated name path in expression position (`List.cons`,
/// `x.fun`). The name half of a reference — see
/// plans/implementations/qualified-names.md.
fn name_path_expression<X: Clone>(input: Span<X>) -> Res<NamePath, X> {
  map(
    separated_pair(
      terminated(identifier, ws0),
      tag("."),
      preceded(
        ws0,
        alt((
          name_path_expression,
          map(identifier, |i| NamePath::new(vec![i])),
        )),
      ),
    ),
    |(left, right)| NamePath::new(vec![left]).extend(right),
  )
  .parse(input)
}

/// A `::`-qualified reference in expression position:
/// `ident ("::" ident)+ ("." ident)*`. The LAST `::` is the
/// module/name boundary — `std::list::List.cons` parses as module
/// `[std, list]`, name `[List, cons]` with no scope knowledge.
/// Once the `.`-separated name part begins, a further `::` is a parse
/// error ("write `a::b::c.d`").
fn qualified_name_expression<X: Clone>(input: Span<X>) -> Res<QualifiedName, X> {
  let (input, first) = identifier(input)?;
  // The `::`-chain after `first`; ≥ 1 segment (a bare identifier never
  // reaches this parser — `variable` tries the simpler forms first).
  let (input, chain) = many1(preceded((ws0, tag("::")), preceded(ws0, identifier))).parse(input)?;
  // The tail alternatives mirror `name_path_expression`'s own inner
  // `alt`: that parser requires a `.` of its own, so on a SINGLE-segment
  // tail (`List.cons`) it fails, `opt` restores the input, and `.cons`
  // is left in the stream to be re-read as an infix `.` application.
  let (input, dotted) = opt(preceded(
    (ws0, tag(".")),
    preceded(
      ws0,
      alt((
        name_path_expression,
        map(identifier, |i| NamePath::new(vec![i])),
      )),
    ),
  ))
  .parse(input)?;
  if dotted.is_some() {
    // Once the name part is dotted, `::` can no longer follow.
    if let Ok((rest, _)) = (ws0, tag("::")).parse(input.clone()) {
      if rest
        .fragment()
        .trim_start()
        .starts_with(|c: char| c.is_alphabetic() || c == '_')
      {
        return Err(nom::Err::Error(ParseError::new(
          input,
          error::ParseErrorKind::Native(
            "once the name part begins, segments are `.`-separated — write `a::b::c.d`".into(),
          ),
        )));
      }
    }
  }

  // The module half is `first` plus every `::` segment except the last,
  // which seeds the name half.
  let n = chain.len();
  let name_seed = chain.last().expect("`::` chain is nonempty").clone();
  let name = match dotted {
    Some(tail) => NamePath::new(vec![name_seed]).extend(tail),
    None => NamePath::new(vec![name_seed]),
  };
  let mut module = vec![first];
  module.extend(chain.into_iter().take(n - 1));
  Ok((
    input,
    QualifiedName {
      module: ModulePath::new(module),
      name,
    },
  ))
}

fn quote_parser<X: Clone>(input: Span<X>) -> Res<Term, X> {
  preceded(
    (tag("quote"), ws1, char('{'), ws0),
    terminated(
      term,
      (
        ws0,
        context("closing brace for quoted expression", char('}')),
      ),
    ),
  )
  .map(|t| Term::Quote { term: Box::new(t) })
  .parse(input)
}

fn base_term<X: Clone>(input: Span<X>) -> Res<Term, X> {
  alt((sort_parser, application, non_app_term)).parse(input)
}

fn parse_expr<X: Clone>(input: Span<X>, min_prec: u8) -> Res<Term, X> {
  let (input, mut lhs) = base_term(input)?;
  let (mut input, _) = ws0(input)?;

  loop {
    let peek_input = input.clone();
    let (_, op_name) = match operator(peek_input) {
      Ok(r) => r,
      Err(_) => break,
    };

    let NameRef::Op(op) = op_name else { break };
    let Some((prec, assoc)) = operator_precedence(&op) else {
      break;
    };

    if prec < min_prec {
      break;
    }

    let (new_input, _) = operator(input)?;
    let (new_input, _) = ws0(new_input)?;

    let next_prec = match assoc {
      Associativity::Left => prec + 1,
      Associativity::Right => prec,
    };

    let (new_input, rhs) = parse_expr(new_input, next_prec)?;
    let (new_input, _) = ws0(new_input)?;

    lhs = opr(lhs, NameRef::Op(op), rhs);
    input = new_input;
  }

  Ok((input, lhs))
}

fn binop<X: Clone>(input: Span<X>) -> Res<Term, X> {
  parse_expr(input, 0)
}

fn literal<X: Clone>(input: Span<X>) -> Res<Term, X> {
  alt((
    list_literal,
    string_literal,
    char_literal,
    hex_literal,
    float_literal,
    num_literal,
    struct_or_update_parser,
  ))
  .parse(input)
}

fn list_literal<X: Clone>(input: Span<X>) -> Res<Term, X> {
  delimited(
    (char('['), ws0),
    map(
      many0(terminated(term, (ws0, opt(char(',')), ws0))),
      |elements: Vec<Term>| desugar_list_literal(elements),
    ),
    (ws0, context("closing bracket for list literal", char(']'))),
  )
  .parse(input)
}

fn desugar_list_literal(elements: Vec<Term>) -> Term {
  let empty = pvar(vec!["FromListLiteral", "empty"]);
  elements.into_iter().rev().fold(empty, |acc, elem| {
    app(app(pvar(vec!["FromListLiteral", "cons"]), elem), acc)
  })
}

pub fn term<X: Clone>(input: Span<X>) -> Res<Term, X> {
  let module = (&*input.info.module_context).clone();
  let (input, start) = info(input)?;
  let (input, term) = binop(input)?;
  let (input, end) = info(input)?;
  let loc = SourceRange::new(start.into(), end.into());

  Ok((input, ctx(term, loc, module)))
}

fn def_name<X: Clone>(input: Span<X>) -> Res<NamePath, X> {
  alt((name_path_expression, map(name, NamePath::single))).parse(input)
}

fn wrap_args(args: Vec<AttrArg>) -> AttrArg {
  if args.len() == 1 {
    args.into_iter().next().unwrap()
  } else {
    AttrArg::Group(args)
  }
}

fn attr_arg_parser<X: Clone>(input: Span<X>) -> Res<Vec<AttrArg>, X> {
  alt((
    // Named args block: {name := value, name2 := value2,}
    delimited(
      (char('{'), ws0),
      many1(terminated(
        preceded(
          ws0,
          (identifier, ws0, tag(":="), ws0, attr_arg_parser).map(|(name, _, _, _, args)| {
            AttrArg::Named {
              name,
              value: Box::new(wrap_args(args)),
            }
          }),
        ),
        opt(char(',')),
      )),
      (
        ws0,
        context("closing brace for attribute named arguments", char('}')),
      ),
    ),
    // Group block: [item1, item2,] — each item parsed with full attr_arg_parser
    delimited(
      (char('['), ws0),
      many1(terminated(preceded(ws0, attr_arg_parser), opt(char(',')))),
      (
        ws0,
        context("closing bracket for attribute group", char(']')),
      ),
    )
    .map(|vecs| vec![AttrArg::Group(vecs.into_iter().flatten().collect())]),
    // Single positional arg: "string", 42, ident
    map(
      alt((
        map(string_literal, |t| {
          if let Term::Lit {
            value: Literal::Str { value: s },
          } = t
          {
            AttrArg::Str(s)
          } else {
            AttrArg::Str(String::new())
          }
        }),
        map(i64, AttrArg::Num),
        map(identifier, AttrArg::Ident),
      )),
      |arg| vec![arg],
    ),
  ))
  .parse(input)
}

/// `pub`/`priv` visibility prefix on a declaration. Defaults to
/// `Visibility::PackagePrivate` when omitted. Parsed after attributes,
/// before the declaration keyword: `attributes? visibility? keyword ...`.
/// Does not apply to `use`/`open` — `use` keeps its own binary `pub use`
/// handling (see `use_parser`, which already puts `pub` after attributes);
/// `open` has no visibility at all.
fn vis_parser<X: Clone>(input: Span<X>) -> Res<Visibility, X> {
  map(
    opt(alt((
      map(terminated(tag("pub"), ws1), |_| Visibility::Pub),
      map(terminated(tag("priv"), ws1), |_| Visibility::Priv),
    ))),
    |v| v.unwrap_or_default(),
  )
  .parse(input)
}

/// `#[...]` is the (only) annotation syntax — see `attr_arg_parser` for
/// its content grammar.
fn attribute_parser<X: Clone>(input: Span<X>) -> Res<Attribute, X> {
  let (input, start) = info(input)?;
  let (input, _) = tag("#[")(input)?;
  let (input, _) = ws0(input)?;
  let (input, (name, args_vecs)) = (name, many0(preceded(ws1, attr_arg_parser))).parse(input)?;
  let (input, _) = ws0(input)?;
  let (input, _) = context("closing bracket for attribute", tag("]")).parse(input)?;
  let (input, end) = info(input)?;
  Ok((
    input,
    Attribute {
      name,
      args: args_vecs.into_iter().flatten().collect(),
      source_location: SourceRange::new(start.into(), end.into()),
    },
  ))
}

/// `#![mote { name := "x", deps := [init, std] }]` — the file-level INNER
/// attribute, i.e. `attribute_parser` with a `!` after the `#`.
///
/// Deliberately parsed as an ordinary declaration (`Decl::MoteAttr`)
/// rather than handled by `decls_parser`'s loop: that is what lets a
/// MISPLACED one reach `validate_mote_attr_position`
/// (`lang/src/module.mo`, the SELF-HOSTED compiler) as a real diagnostic
/// instead of stopping the parse at whichever position it appears. The host
/// itself only parses it — there is no module-level metadata-validation pass
/// here — and `Module::add_decl` ignores the variant.
///
/// Note the args shape: Rust's `attr_arg_parser` returns a `Vec` per call,
/// so a `{ ... }` block FLATTENS its `AttrArg::Named` entries directly
/// onto `attr.args`; `lang/src/parser.mo`'s `attr_arg_named_close` does
/// the same. A bracketed `[...]` group is one `AttrArg::Group` under both
/// parsers. Readers that accept either shape (`Mote.mote_attr_flatten`,
/// `lang/src/mote.mo`) still work.
///
/// A remaining divergence: Rust's named block is `many1`, so an
/// empty `#![mote {}]` fails here but parses self-hosted. No real file
/// writes one (it declares nothing), and the reader treats "no named
/// args" as "no fields set" either way.
fn mote_attr_parser(input: Span) -> Res<Decl> {
  let (input, start) = info(input)?;
  let (input, _) = tag("#![")(input)?;
  let (input, _) = ws0(input)?;
  let (input, (name, args_vecs)) = (name, many0(preceded(ws1, attr_arg_parser))).parse(input)?;
  let (input, _) = ws0(input)?;
  let (input, _) = context("closing bracket for file attribute", tag("]")).parse(input)?;
  let (input, end) = info(input)?;
  Ok((
    input,
    Decl::MoteAttr {
      attr: Attribute {
        name,
        args: args_vecs.into_iter().flatten().collect(),
        source_location: SourceRange::new(start.into(), end.into()),
      },
    },
  ))
}

fn opt_attributes<X: Clone>(input: Span<X>) -> Res<Vec<Attribute>, X> {
  // `ws0` before each attribute allows stacking (`#[a]\n#[b]\ndef ...` or
  // `#[a] #[b] def ...`) — the trailing `ws0` before the declaration
  // keyword (already present in each caller) handles the gap after the
  // last attribute.
  many0(preceded(ws0, attribute_parser)).parse(input)
}

fn def_parser(input: Span) -> Res<Def> {
  let (input, attrs) = opt_attributes(input)?;
  let (input, _) = ws0(input)?;
  let (input, vis) = vis_parser(input)?;
  let (input, _) = ws0(input)?;
  let (input, _) = tag("def")(input)?;
  let (input, _) = ws1(input)?;
  let (input, name) = def_name(input)?;
  let (input, _) = ws0(input)?;
  let (input, type_cons) =
    map(opt(all_type_cons_parser), |t| t.unwrap_or_default()).parse(input)?;
  let (input, _) = ws0(input)?;
  let (input, implicit_params) = implicit_params(input)?;
  let (input, _) = ws0(input)?;
  let (input, params) = def_params(input)?;
  let (input, return_typ) = def_type_annotation(input)?;
  let (input, _) = ws0(input)?;

  let is_native = attrs.iter().any(|a| a.name.as_str() == "native");

  // `#[extern "c" ...]` — codegen-only declarations. Only the self-hosted
  // compiler lowers these: `#[extern]` into a C-ABI wrapper plus link
  // flags (codegen/emit.mo, lang/main.mo's link_libs). The Rust host
  // has no C bridge at all, so it records the attribute and parses the def
  // as an ordinary `Term::Ntv` under the def's own name — enough for
  // ffi_example-style motes to LOAD and type-check (`module_warnings`
  // emits `extern_attr_warnings` for each one at load time), while
  // actually evaluating such a def fails with `unknown native: <name>`
  // from `exec_native`'s fallback arm.
  //
  // `#[export "c"]` is deliberately NOT in this set: an exported def has a
  // real Monad body (the self-hosted compiler exports its own symbol, it
  // does not synthesize a foreign binding), so it parses as an ordinary
  // def with the attribute retained. Treating it as a body-less codegen
  // attribute would leave the `:= ...` body unconsumed and fail the whole
  // file's parse.
  //
  // `#[cubical "..."]` takes the same body-less shape for the same
  // reason at one remove: the cubical primitives (the `with Cubical`
  // block in init/src/prelude.mo) are BODY-LESS marker defs, and the
  // Rust host has no cubical checker — it only needs the declaration to
  // load and type-check as an opaque signature. The marker's string is
  // the self-hosted checker's binding key (`build_scope_def`,
  // lang/src/scope.mo); the host never reads it.
  let is_codegen_attr = attrs
    .iter()
    .any(|a| a.name.as_str() == "extern" || a.name.as_str() == "cubical");
  if is_codegen_attr {
    let plain_params: Vec<Param> = params.iter().map(parsed_param_as_param).collect();
    let native_name = name.last().clone();
    let mut def = def_with_native(native_name, name.clone(), plain_params, return_typ, attrs)
      .map_err(|e| {
        nom::Err::Failure(ParseError::new(
          input.clone(),
          error::ParseErrorKind::Native(e),
        ))
      })?;
    def.vis = vis;
    return Ok((input, def));
  }

  let (input, term) = if is_native {
    let native_name = attrs
      .iter()
      .find(|a| a.name.as_str() == "native")
      .and_then(|a| {
        a.args.iter().find_map(|arg| match arg {
          AttrArg::Ident(id) => Some(id.clone()),
          AttrArg::Str(s) => Some(Identifier::new(s.clone())),
          AttrArg::Named { name, value } if name.as_str() == "name" => {
            if let AttrArg::Ident(id) = value.as_ref() {
              Some(id.clone())
            } else {
              None
            }
          }
          _ => None,
        })
      })
      .ok_or_else(|| {
        nom::Err::Failure(ParseError::new(
          input.clone(),
          error::ParseErrorKind::Native("native attribute requires a name".into()),
        ))
      })?;

    // A native def has no Monad-level body to wrap in a `match` -- a
    // destructured param here degrades to an ordinary (un-destructured)
    // param under its own gensym'd name, which is harmless: a native's
    // params are dispatched by builtin ID, never referenced by name in
    // the (nonexistent) body, so there's nothing for the destructuring to
    // actually do here regardless.
    let plain_params: Vec<Param> = params.iter().map(parsed_param_as_param).collect();
    let mut def = def_with_native(native_name, name.clone(), plain_params, return_typ, attrs)
      .map_err(|e| {
        nom::Err::Failure(ParseError::new(
          input.clone(),
          error::ParseErrorKind::Native(e),
        ))
      })?;
    def.vis = vis;
    return Ok((input, def));
  } else if input.fragment().starts_with("{") {
    let (input, _) = char('{')(input)?;
    let (input, _) = ws0(input)?;
    let (input, stmts) = do_statements_parser(input)?;
    let (input, _) = ws0(input)?;
    let (input, _) = context("closing brace for function body", char('}')).parse(input)?;
    let body = desugar_do_statements(stmts);
    (input, body)
  } else if !input.fragment().trim_start().starts_with(":=")
    && !input.fragment().trim_start().starts_with("{")
  {
    // Bare body-less declaration (`def f : T` with no `:= body`): the
    // self-hosted reference accepts these (std/src/arr.mo's unreachable
    // `Arr.get_empty` arm is the standing use), so the bootstrap host must
    // parse them too. Record an opaque signature — the same shape
    // `#[cubical]` markers take: the def loads and type-checks, and
    // evaluating it fails loudly as an unknown native.
    let plain_params: Vec<Param> = params.iter().map(parsed_param_as_param).collect();
    let native_name = name.last().clone();
    let mut def = def_with_native(native_name, name.clone(), plain_params, return_typ, attrs)
      .map_err(|e| {
        nom::Err::Failure(ParseError::new(
          input.clone(),
          error::ParseErrorKind::Native(e),
        ))
      })?;
    def.vis = vis;
    return Ok((input, def));
  } else {
    let (input, _) = assignment_operator(input)?;
    let (input, _) = ws0(input)?;
    let (input, term) = term(input)?;
    (input, term)
  };

  // Wrap `term` in one `match` per destructured param -- `plans/
  // implementations/struct-field-destructuring.md`'s Phase 3 -- BEFORE
  // `lams` wraps it in the final `Lam` chain below. Uses the bare form
  // (`case_with_field_pattern(id(""), fp, ..)`) verbatim, reusing Phase
  // 1/2's own match-case machinery: works for structs and, for free, any
  // other sole-constructor `type`, resolved dynamically at elaboration
  // time. Order among multiple destructured params doesn't matter for
  // correctness here: `term` at this point is still a NAMED `Term`
  // (`var(param.name)`/free identifier references resolve by name, not
  // yet by de-Bruijn position -- that only happens much later, in
  // `lower_core.rs`), so a destructured param's own gensym'd scrutinee
  // variable resolves correctly by ordinary lexical scoping regardless of
  // which wrap ends up physically innermost/outermost; they bind disjoint
  // names unless the user reuses a field name across two params, which
  // shadows exactly as normal scoping would.
  let mut term = term;
  for pp in params.iter().rev() {
    if let ParsedParam::Destructured(param, fp) = pp {
      term = match_term(
        var_id(param.name.clone()),
        vec![case_with_field_pattern(id(""), fp.clone(), term)],
      );
    }
  }

  let plain_params: Vec<Param> = params.iter().map(parsed_param_as_param).collect();
  if plain_params.is_empty() {
    let mut typ = return_typ;
    if !implicit_params.is_empty() {
      typ = foralls(implicit_params, typ);
    }
    let mut d = def(name, type_cons, typ, term, attrs);
    d.vis = vis;
    Ok((input, d))
  } else {
    let mut full_typ = return_typ;
    for param in plain_params.iter().rev() {
      full_typ = pi_named(param.name.clone(), (*param.typ).clone(), full_typ);
    }
    if !implicit_params.is_empty() {
      full_typ = foralls(implicit_params, full_typ);
    }
    let body = lams(plain_params, term);
    let mut d = def(name, type_cons, full_typ, body, attrs);
    d.vis = vis;
    Ok((input, d))
  }
}

/// Project a `ParsedParam` down to the plain `Param` it wraps either way
/// -- used wherever a def's param LIST shape (`Pi`-type-building,
/// `lams`, a native's own param list) is being assembled, which only
/// ever needs each param's name/type, never its
/// `FieldPattern` half (that's consumed separately, by the
/// destructuring-`match`-wrapping loop above).
fn parsed_param_as_param(pp: &ParsedParam) -> Param {
  match pp {
    ParsedParam::Plain(p) => p.clone(),
    ParsedParam::Destructured(p, _) => p.clone(),
  }
}

fn macro_param<X: Clone>(input: Span<X>) -> Res<Vec<Param>, X> {
  alt((
    // Untyped param: identifier
    map(identifier, |i| vec![param(i, Hole)]),
    // Typed param in parens: (x : Type) — for disambiguation
    delimited(
      (char('('), ws0),
      map(
        separated_pair(many1(terminated(identifier, ws0)), ws0, type_annotation),
        |(ids, typ)| ids.into_iter().map(|i| param(i, typ.clone())).collect(),
      ),
      (
        ws0,
        context("closing parenthesis for macro parameter", char(')')),
      ),
    ),
  ))
  .parse(input)
}

fn macro_params<X: Clone>(input: Span<X>) -> Res<Vec<Param>, X> {
  fold_many0(
    terminated(macro_param, ws0),
    Vec::new,
    |mut acc: Vec<_>, mut items: Vec<_>| {
      acc.append(&mut items);
      acc
    },
  )
  .parse(input)
}

fn defs_block_parser(input: Span) -> Res<Vec<Decl>> {
  let (input, _) = tag("decls")(input)?;
  let (input, _) = ws0(input)?;
  let (input, _) = char('{')(input)?;
  let (input, _) = ws0(input)?;
  let (decls, remaining) = decls_until_end(input);
  let (remaining, _) = ws0(remaining)?;
  let (remaining, _) = context("closing brace for decls block", char('}')).parse(remaining)?;
  Ok((remaining, decls))
}

/// Parse declarations until the input no longer starts with a valid declaration.
fn decls_until_end(mut input: Span) -> (Vec<Decl>, Span) {
  let mut decls = Vec::new();
  loop {
    let saved = input.clone();
    match decl_parser_no_macro(input) {
      Ok((rest, decl)) => {
        decls.push(decl);
        input = rest;
      }
      Err(_) => return (decls, saved),
    }
  }
}

fn decl_gen_parser(input: Span) -> Res<Decl> {
  let (input, attributes) = opt_attributes(input)?;
  let (input, _) = ws0(input)?;
  let (input, _) = tag("defmacro")(input)?;
  let (input, _) = ws1(input)?;
  let (input, name) = def_name(input)?;
  let (input, _) = ws0(input)?;
  let (input, params) = macro_params(input)?;
  let (input, _) = ws0(input)?;
  let (input, _) = assignment_operator(input)?;
  let (input, _) = ws0(input)?;
  let (input, decls) = defs_block_parser(input)?;
  Ok((
    input,
    Decl::DeclGen(DeclGenDef {
      name,
      params,
      decls,
      attributes,
    }),
  ))
}

/// Like `term_inner`, but rejects anything shaped like the head of a
/// *new* macro-call declaration (`identifier!`, no space before `!`) —
/// both the bare-macro-name-reference alternative (`macro_call`, which
/// parses `name!` on its own — with no arguments — as an atomic `Term`)
/// and, via the leading lookahead below, an ordinary `variable`/path
/// parse of the same identifier.
///
/// Used specifically for decl-level macro-call argument parsing
/// (`macro_call_decl_parser`) below: since that parser has no terminator
/// and just keeps consuming `ws1`-separated atoms until one fails to
/// parse, a *following* top-level `other_macro! arg` declaration would
/// otherwise get silently swallowed as extra arguments to THIS call —
/// either as a `macro_call` atom directly, or (once that alternative is
/// removed) as an ordinary `variable` parse of `other_macro` that simply
/// stops right before the `!`, leaving the decl list to choke on a lone
/// `!` where it expects a new declaration. A parenthesized nested call
/// (`outer! (inner! x)`) is unaffected, since `tuple_or_parens` is still
/// in this list and the lookahead only inspects the immediate, unparenthesized
/// input.
fn macro_call_decl_arg<X: Clone>(input: Span<X>) -> Res<Term, X> {
  let (input, _) = peek(not(pair(identifier, char('!')))).parse(input)?;
  alt((
    quote_parser,
    do_parser,
    let_parser,
    if_parser,
    match_parser,
    ann_parser,
    variable,
    literal,
    lambda,
    tuple_or_parens,
  ))
  .parse(input)
}

fn macro_call_decl_parser(input: Span) -> Res<Decl> {
  // Use peek to check that the identifier is followed by `!` before consuming
  let (input, _) = peek(pair(identifier, char('!'))).parse(input)?;
  let (input, name) = identifier(input)?;
  let (input, _) = char('!')(input)?;
  let (input, args) = fold_many0(
    preceded(ws1, macro_call_decl_arg),
    Vec::new,
    |mut acc: Vec<Term>, arg| {
      acc.push(arg);
      acc
    },
  )
  .parse(input)?;
  Ok((input, Decl::MacroCall { name, args }))
}

fn defmacro_parser(input: Span) -> Res<Def> {
  let (input, attributes) = opt_attributes(input)?;
  let (input, _) = ws0(input)?;
  let (input, vis) = vis_parser(input)?;
  let (input, _) = tag("defmacro")(input)?;
  let (input, _) = ws1(input)?;
  let (input, name) = def_name(input)?;
  let (input, _) = ws0(input)?;
  let (input, params) = macro_params(input)?;
  let (input, _) = ws0(input)?;
  let (input, _) = assignment_operator(input)?;
  let (input, _) = ws0(input)?;
  let (input, term) = term(input)?;
  if params.is_empty() {
    let mut d = def(name, vec![], Hole, term, attributes);
    d.vis = vis;
    Ok((input, d))
  } else {
    let body = lams(params, term);
    let mut d = def(name, vec![], Hole, body, attributes);
    d.vis = vis;
    Ok((input, d))
  }
}

fn infix_parser(input: Span) -> Res<Infix> {
  let (input, vis) = vis_parser(input)?;
  let (input, _) = tag("infix")(input)?;
  let (input, _) = ws1(input)?;
  let (input, operator) = operator_parens(input)?;
  let (input, _) = ws0(input)?;
  let (input, _) = assignment_operator(input)?;
  let (input, _) = ws0(input)?;
  let (input, name) = def_name(input)?;

  let mut i = infix(operator, name);
  i.vis = vis;
  Ok((input, i))
}

fn class_def_parser<X: Clone>(input: Span<X>) -> Res<ClassDef, X> {
  let (input, doc) = opt(doc_comment).parse(input)?;
  let (input, _) = multispace0(input)?;
  let (input, attrs) = opt_attributes(input)?;
  let (input, _) = tag("def")(input)?;
  let (input, _) = ws1(input)?;
  let (input, name) = name(input)?;
  let (input, _) = ws0(input)?;
  let (input, constraints) = opt(all_type_cons_parser).parse(input)?;
  let (input, _) = ws0(input)?;
  let (input, implicit_params) = implicit_params(input)?;
  let (input, _) = ws0(input)?;
  let (input, params) = cons_params(input)?;
  let (input, return_typ) = def_type_annotation(input)?;
  let (input, _) = ws0(input)?;
  let (input, default) = opt(preceded((assignment_operator, ws0), term)).parse(input)?;
  let constraints = constraints.unwrap_or_else(Vec::new);

  let full_return_typ = if implicit_params.is_empty() {
    return_typ
  } else {
    foralls(implicit_params, return_typ)
  };

  if params.is_empty() {
    Ok((
      input,
      class_def(name, full_return_typ, default, constraints, attrs, doc),
    ))
  } else {
    let full_typ = pi_typs(
      params.iter().map(|p| *p.typ.clone()).collect::<Vec<_>>(),
      full_return_typ,
    );
    let default_term = default.map(|d| lams(params, d));
    Ok((
      input,
      class_def(name, full_typ, default_term, constraints, attrs, doc),
    ))
  }
}

fn class_inner_parser(input: Span) -> Res<Vec<ClassDef>> {
  delimited(
    (char('{'), ws0),
    many1(class_def_parser),
    (ws0, context("closing brace for class body", char('}'))),
  )
  .parse(input)
}

fn type_cons_parser<X: Clone>(input: Span<X>) -> Res<TypeConstraint, X> {
  map(
    separated_pair(def_name, ws1, many1(terminated(identifier, ws0))),
    |(class, args)| type_constraint(class, args),
  )
  .parse(input)
}

fn all_type_cons_parser<X: Clone>(input: Span<X>) -> Res<Vec<TypeConstraint>, X> {
  delimited(
    (char('['), ws0),
    many1(terminated(type_cons_parser, (ws0, opt(char(',')), ws0))),
    (
      ws0,
      context("closing bracket for type constraints", char(']')),
    ),
  )
  .parse(input)
}

fn class_parser(input: Span) -> Res<Inductive> {
  let (input, attrs) = opt_attributes(input)?;
  let (input, _) = ws0(input)?;
  let (input, vis) = vis_parser(input)?;
  let (input, _) = ws0(input)?;
  let (input, _) = tag("class")(input)?;
  let (input, _) = ws0(input)?;
  let (input, constraints) = opt(all_type_cons_parser).parse(input)?;
  let (input, _) = ws0(input)?;
  let (input, name) = def_name(input)?;
  let (input, _) = ws0(input)?;
  // Zero or more `{u : Universe}` / `{u}` / `{S : Type}` groups after the
  // class name, then zero or more params. All are dropped: `u` becomes a
  // level binder only because a `Sort u` in the surviving params mentions
  // it (mirrors the def parser's own implicit-clause handling), and an
  // instance-determined `S` stays free in the methods, which is how the
  // host already reads it. The self-hosted checker keeps `S`
  // (`Class.determined`).
  let (input, _head_binders) = many0(terminated(
    delimited(
      (tag("{"), ws0),
      terminated(
        identifier,
        opt(preceded((ws0, tag(":")), preceded(ws0, type_expression))),
      ),
      (ws0, tag("}")),
    ),
    ws0,
  ))
  .parse(input)?;
  let (input, _) = ws0(input)?;
  let (input, params) = many0(terminated(lam_param, ws0)).parse(input)?;
  // Optional result sort: `class Inhabited (a : Sort u) : Sort (max 1 u)`.
  // Threaded into `class()`'s `Inductive.typ`; a BARE symbolic level uses the
  // inductive result-sort approximation (bottom), everything else the normal
  // type-expression parser.
  let (input, kind) = opt(preceded(
    (char(':'), ws0),
    alt((inductive_sort_parser, type_expression)),
  ))
  .parse(input)?;
  let (input, _) = ws0(input)?;
  let (input, defs) = class_inner_parser(input)?;

  let mut ind = class(
    name,
    constraints.unwrap_or_else(Vec::new),
    params,
    defs,
    attrs,
    kind,
  );
  ind.vis = vis;
  Ok((input, ind))
}

fn instance_inner_parser(input: Span) -> Res<Vec<Def>> {
  delimited(
    (char('{'), ws0),
    many1(delimited(ws0, def_parser, ws0)),
    (ws0, context("closing brace for instance body", char('}'))),
  )
  .parse(input)
}

fn instance_parser(input: Span) -> Res<Instance> {
  let (input, attrs) = opt_attributes(input)?;
  let (input, _) = ws0(input)?;
  let (input, vis) = vis_parser(input)?;
  let (input, _) = ws0(input)?;
  let (input, _) = tag("instance")(input)?;
  let (input, _) = ws0(input)?;
  let (input, implicit_params) = implicit_params(input)?;
  let (input, _) = ws0(input)?;
  let (input, constraints) = opt(all_type_cons_parser).parse(input)?;
  let (input, _) = ws0(input)?;
  let (input, name) = opt(terminated(def_name, (ws0, char(':')))).parse(input)?;
  let (input, _) = ws0(input)?;
  let (input, class_name) = def_name(input)?;
  let (input, _) = ws0(input)?;
  let (input, args) = many0(terminated(term_inner, ws0)).parse(input)?;
  let (input, defs) = instance_inner_parser(input)?;

  let mut inst = instance(
    name,
    class_name,
    constraints.unwrap_or_else(Vec::new),
    implicit_params,
    args,
    defs,
    attrs,
  );
  inst.vis = vis;
  Ok((input, inst))
}

#[derive(Clone, Debug)]
struct InductiveExtra {
  induct_type: Term,
  induct_name: ModulePath,
}
/// A constructor's field list, in EITHER of two spellings: a brace block
/// (`{ radius : F64, border : Bool }`, per `plans/implementations/
/// struct-field-destructuring.md`'s Phase 0 -- tried FIRST, via the same
/// `struct_inner_parser` a `struct` declaration's own body uses, mirroring
/// `def_params`'s own already-landed brace alternative just above), or
/// the existing space-separated parenthesized groups (`(radius : F64)
/// (border : Bool)`, unchanged). No ambiguity: a bare `{` right after a
/// constructor name (plus its optional implicit params) is a hard parse
/// error today (`cons_params` matches zero groups and leaves the `{`
/// unconsumed), so this alternative is purely additive. `:=` defaults are
/// rejected in the brace form (`fields_to_cons_params`, `core/src/
/// term.rs`) -- an ordinary constructor has no construction path that
/// would ever apply one.
fn cons_params_braces<X: Clone>(input: Span<X>) -> Res<Vec<Param>, X> {
  let (input, fields) = struct_inner_parser(input)?;
  match fields_to_cons_params(fields) {
    Ok(params) => Ok((input, params)),
    Err(name) => Err(nom::Err::Failure(ParseError::new(
      input,
      error::ParseErrorKind::Native(format!(
        "constructor field '{}' has a default value, which is not supported on a bare `type` constructor (only `struct` bodies support field defaults)",
        name.as_str()
      )),
    ))),
  }
}

fn cons_params_or_braces<X: Clone>(input: Span<X>) -> Res<Vec<Param>, X> {
  alt((cons_params_braces, cons_params)).parse(input)
}

fn constructor_parser<'a>(
  input: Span<'a, InductiveExtra>,
) -> Res<'a, InductConstructor, InductiveExtra> {
  let extra = input.extra().clone();
  let (input, name) = identifier(input)?;
  let (input, _) = ws0(input)?;
  let (input, implicit_params) = implicit_params(input)?;
  let (input, params) = set_res_extra(
    cons_params_or_braces(input.map_extra(|_| ())),
    extra.clone(),
  )?;
  let (input, return_typ) = opt_type_annotation(input)?;
  let (input, _) = ws0(input)?;

  let return_typ = return_typ.replace_hole(|| extra.induct_type.clone());
  if params.is_empty() {
    Ok((
      input,
      induct_constructor(extra.induct_name.clone().into(), name, return_typ, params),
    ))
  } else {
    // Named Pi binders, the same fold `def_parser` uses above -- NOT
    // `pi_typs`, whose binders are anonymous (`arg_name: None`).
    //
    // A constructor's parameter list is a dependent telescope: a later
    // field's type may mention an earlier field, as in `Sigma`'s
    // `mk (fst : A) (snd : B fst)`. With an anonymous binder `fst` is
    // not bound at all, so `free_vars` reports it free and
    // `elaborate_inductive` silently generalizes it into a bogus
    // `forall (fst : Sort 1)` unrelated to the first field. The
    // constructor then type-checks and means nothing: `Sigma.mk t0 f0`
    // fails with `Fam vs. (_ _)` even though it is well typed.
    // A positional field (`err E`) has no name to bind, and binding it
    // as `Some("")` would put an empty identifier into scope; keep those
    // anonymous, exactly as before.
    let mut full_typ = return_typ;
    for param in params.iter().rev() {
      full_typ = if param.name.as_str().is_empty() {
        Term::Pi {
          arg_name: None,
          arg: Box::new((*param.typ).clone()),
          ret: Box::new(full_typ),
        }
      } else {
        pi_named(param.name.clone(), (*param.typ).clone(), full_typ)
      };
    }
    if !implicit_params.is_empty() {
      full_typ = foralls(implicit_params, full_typ);
    }
    Ok((
      input,
      induct_constructor(extra.induct_name.clone().into(), name, full_typ, params),
    ))
  }
}

fn inductive_inner_parser<'a>(
  input: Span<'a, InductiveExtra>,
) -> Res<'a, Vec<InductConstructor>, InductiveExtra> {
  delimited(
    (char('{'), ws0),
    many0(terminated(constructor_parser, (ws0, opt(char(',')), ws0))),
    (
      ws0,
      context("closing brace for type constructors", char('}')),
    ),
  )
  .parse(input)
}

pub(crate) fn inductive_parser(input: Span) -> Res<Inductive> {
  let (input, attrs) = opt_attributes(input)?;
  let (input, _) = ws0(input)?;
  let (input, vis) = vis_parser(input)?;
  let (input, _) = ws0(input)?;
  let (input, _) = tag("type")(input)?;
  let (input, _) = ws0(input)?;
  let (input, constraints) = opt(all_type_cons_parser).parse(input)?;
  let (input, _) = ws0(input)?;
  let (input, name) = def_name(input)?;
  let (input, _) = ws0(input)?;
  // Optional `{u : Universe}` / `{u}` level clause. Ambiguous with a
  // constructor body (`type Unit { unit }`), so it is accepted only when
  // the token AFTER the `}` can continue a type header — `(`, `{`, `:`, or
  // a real (non-keyword) identifier, the same guard the self-hosted
  // `type_params_universe_continue` applies. The clause is dropped; `u`
  // is a level binder because a surviving `Sort u` mentions it.
  let before_universe = input.clone();
  let (after, universe) = opt(delimited(
    (tag("{"), ws0),
    terminated(
      identifier,
      opt(preceded((ws0, tag(":")), preceded(ws0, tag("Universe")))),
    ),
    (ws0, tag("}")),
  ))
  .parse(input)?;
  let (after_ws, _) = ws0(after.clone())?;
  let punct_start: Res<Span> = peek(alt((tag("("), tag("{"), tag(":")))).parse(after_ws.clone());
  let ident_start: Res<Identifier> = peek(identifier).parse(after_ws);
  let continues = punct_start.is_ok() || ident_start.is_ok();
  let input = if universe.is_some() && continues {
    after
  } else {
    before_universe
  };
  let (input, _) = ws0(input)?;
  let (input, params) = many0(terminated(lam_param, ws0)).parse(input)?;
  let (input, typ) = opt_inductive_type_annotation(input)?;
  let (input, _) = ws0(input)?;
  let induct_type = if params.is_empty() {
    mpvar(NamePath::from(name.clone()))
  } else {
    apps(
      mpvar(NamePath::from(name.clone())),
      params.iter().map(|p| var_id(p.name.clone())).collect(),
    )
  };
  let (input, constructors) = set_res_extra(
    inductive_inner_parser(input.map_extra(|_| InductiveExtra {
      induct_type,
      induct_name: name.clone().into(),
    })),
    (),
  )?;

  let mut ind = inductive(
    name,
    constraints.unwrap_or_else(Vec::new),
    params,
    typ,
    constructors,
    attrs,
  );
  ind.vis = vis;
  Ok((input, ind))
}

fn struct_field_parser<X: Clone>(input: Span<X>) -> Res<StructField, X> {
  let (input, name) = identifier(input)?;
  let (input, _) = ws0(input)?;
  let (input, typ) = def_type_annotation(input)?;
  let (input, _) = ws0(input)?;
  let (input, default) = opt(preceded((assignment_operator, ws0), term)).parse(input)?;

  Ok((input, stru_field(name, typ, default)))
}

fn struct_inner_parser<X: Clone>(input: Span<X>) -> Res<Vec<StructField>, X> {
  delimited(
    (char('{'), ws0),
    many1(terminated(struct_field_parser, (ws0, opt(char(',')), ws0))),
    (ws0, context("closing brace for struct fields", char('}'))),
  )
  .parse(input)
}

fn struct_parser<X: Clone>(input: Span<X>) -> Res<Inductive, X> {
  let (input, attrs) = opt_attributes(input)?;
  let (input, _) = ws0(input)?;
  let (input, vis) = vis_parser(input)?;
  let (input, _) = ws0(input)?;
  let (input, _) = tag("struct")(input)?;
  let (input, _) = ws0(input)?;
  let (input, constraints) =
    map(opt(all_type_cons_parser), |t| t.unwrap_or_default()).parse(input)?;
  let (input, _) = ws0(input)?;
  let (input, name) = def_name(input)?;
  let (input, _) = ws0(input)?;
  let (input, params) = cons_params(input)?;
  let (input, fields) = struct_inner_parser(input)?;

  let mut ind = stru(name, constraints, params, fields, attrs);
  ind.vis = vis;
  Ok((input, ind))
}

fn struct_val_field_parser<X: Clone>(input: Span<X>) -> Res<(Identifier, Term), X> {
  let (input, name) = identifier(input)?;
  let (input, _) = ws0(input)?;
  let (input, value) = preceded((assignment_operator, ws0), term).parse(input)?;

  Ok((input, (name, value)))
}

/// The base of a `{ base with field := v }`: a `variable` (so a bare name
/// or a `.`-separated path like `st.selection`), or a parenthesized
/// expression. Mirrors the self-hosted parser's own `struct_update_base`
/// (`lang/src/parser.mo`, whose base is `variable`) -- `identifier` alone
/// was the whole rule, so neither a field-access base nor a call result
/// could be a base at all.
fn parse_struct_update_base<X: Clone>(input: Span<X>) -> Res<Term, X> {
  alt((
    variable,
    delimited((char('('), ws0), term, (ws0, char(')'))),
  ))
  .parse(input)
}

fn parse_struct_update<X: Clone>(input: Span<X>) -> Res<Term, X> {
  let (input, base) = parse_struct_update_base(input)?;
  let (input, _) = ws0(input)?;
  let (input, _) = tag("with")(input)?;
  let (input, _) = ws0(input)?;
  let (input, fields) = many0(terminated(
    struct_val_field_parser,
    (ws0, opt(char(',')), ws0),
  ))
  .parse(input)?;
  let (input, _) = ws0(input)?;
  let (input, _) = context("closing brace for struct update", char('}')).parse(input)?;
  Ok((
    input,
    Term::Lit {
      value: Literal::StructUpdate {
        base: Box::new(base),
        fields: fields.into_iter().collect(),
      },
    },
  ))
}

fn struct_or_update_parser<X: Clone>(input: Span<X>) -> Res<Term, X> {
  let (input, _) = char('{')(input)?;
  let (input, _) = ws0(input)?;
  alt((
    parse_struct_update,
    map(
      (
        many0(terminated(
          struct_val_field_parser,
          (ws0, opt(char(',')), ws0),
        )),
        opt(terminated(preceded((char(':'), ws0), type_expression), ws0)),
        context("closing brace for struct literal", char('}')),
      ),
      |(fields, type_name, _)| Term::Lit {
        value: Literal::StructLit {
          fields: fields.into_iter().collect(),
          type_name: type_name.map(Box::new),
        },
      },
    ),
  ))
  .parse(input)
}

/// The name position of a `use Module { ... }` item: an ordinary
/// identifier, or a `.`-separated dotted *spelling* (`List.length`)
/// naming a dotted declaration.
///
/// The segments are joined back into a SINGLE `Identifier` whose text
/// still contains the dots, deliberately. A brace item's job is to match
/// a declaration's own spelled name, and both implementations key their
/// name tables by that rendering (the self-hosted `def_refs` is a
/// `HashMap String ScopeDef`; the host compares against `NamePath`'s
/// `Display`). Keeping the item as one opaque spelling means no AST
/// change and no split/join mismatch — a consumer that needs a real
/// `NamePath` splits it back on `.` (`spelling_segments`,
/// `core/src/term/module.rs`).
///
/// Adjacency is strict: no whitespace is allowed around the `.`, so
/// `{a, b}` and the sub-module forms are untouched and the parser never
/// backtracks over whitespace it has already consumed.
fn use_item_name<X: Clone>(input: Span<X>) -> Res<Identifier, X> {
  map(
    separated_list1(tag("."), identifier),
    |segments: Vec<Identifier>| {
      id(
        &segments
          .iter()
          .map(|s| s.as_str())
          .collect::<Vec<&str>>()
          .join("."),
      )
    },
  )
  .parse(input)
}

/// A single item inside a `use Module { ... }` brace filter, e.g. `name`,
/// `List.length`, `name as alias`, `*`, or a nested `name { items }`
/// sub-module import.
/// Tried in this order: `*` first (unambiguous), then sub-module-with-rename
/// before sub-module before rename before plain name, since each is a
/// strict prefix of the previous.
///
/// The sub-module forms keep a PLAIN `identifier` for their name: a
/// sub-module is a file, so it is always one segment and can never be
/// dotted. That ordering is what makes `use M {Sub.x}` land on `Name`
/// (the dotted spelling of a declaration) while `use M {Sub {x}}` lands
/// on `SubModule`.
fn use_brace_item(input: Span) -> Res<UseItem> {
  alt((
    map(char('*'), |_| UseItem::Glob),
    map(
      (
        identifier,
        preceded((ws1, tag("as"), ws1), identifier),
        preceded(ws0, use_brace_items),
      ),
      |(name, alias, items)| UseItem::SubModuleRename { name, alias, items },
    ),
    map(
      (identifier, preceded(ws0, use_brace_items)),
      |(name, items)| UseItem::SubModule { name, items },
    ),
    map(
      (use_item_name, preceded((ws1, tag("as"), ws1), identifier)),
      |(name, alias)| UseItem::Rename(name, alias),
    ),
    map(use_item_name, UseItem::Name),
  ))
  .parse(input)
}

fn use_brace_items(input: Span) -> Res<Vec<UseItem>> {
  delimited(
    (char('{'), ws0),
    many0(terminated(use_brace_item, (ws0, opt(char(',')), ws0))),
    context("closing brace for use filter", char('}')),
  )
  .parse(input)
}

fn use_brace_filter(input: Span) -> Res<UseFilter> {
  map(use_brace_items, UseFilter::Items).parse(input)
}

/// Optional `{ items }` filter after a `use Module`. Absent braces yield
/// `UseFilter::Bare` (deprecated bare use — see `bare_use_warnings`).
fn use_opt_filter(input: Span) -> Res<UseFilter> {
  let (after_ws, _) = ws0(input.clone())?;
  if let Ok((input, filter)) = use_brace_filter.parse(after_ws) {
    return Ok((input, filter));
  }
  // No brace filter found — return the ORIGINAL (pre-`ws0`) position, not
  // the whitespace-advanced one, so `Use.source_location.end` (computed by
  // the caller right after this) stops precisely after the module path
  // instead of swallowing trailing blank lines/comments looking for a `{`
  // that isn't there. The next declaration's own leading-whitespace-skip
  // (`decls_space_parser`) still consumes that gap, same as for every
  // other declaration kind — nothing is left unparsed.
  Ok((input, UseFilter::Bare))
}

fn use_parser(input: Span) -> Res<Use> {
  let (input, attrs) = opt_attributes(input)?;
  let (input, _) = ws0(input)?;
  let (input, start) = info(input)?;
  let (input, public) = opt(terminated(tag("pub"), ws1)).parse(input)?;
  let public = public.is_some();
  let (input, _) = tag("use")(input)?;
  let (input, _) = ws1(input)?;
  let (input, module_path) =
    alt((use_path_expression, map(identifier, ModulePath::single))).parse(input)?;
  let (input, filter) = use_opt_filter(input)?;
  let (input, end) = info(input)?;
  let source_location = SourceRange::new(start.into(), end.into());
  Ok((
    input,
    Use {
      module_path,
      source_location,
      filter,
      public,
      attributes: attrs,
    },
  ))
}

/// Shared by plain `open` and scoped `open ... in decl`: the module path
/// plus an optional `{ names }`/`{*}` filter (braces are optional for
/// `open`, unlike the now-mandatory braces on `use`; a bare `open Module`
/// still parses but is deprecated — see `bare_open_warnings` — in favor of
/// the explicit `open Module {*}`).
fn open_module_path_and_filter(input: Span) -> Res<(NamePath, OpenFilter)> {
  let (input, path) =
    alt((name_path_expression, map(identifier, NamePath::single))).parse(input)?;
  let (input, filter) = opt(preceded(
    ws0,
    delimited(
      (char('{'), ws0),
      alt((
        map(terminated(char('*'), ws0), |_| OpenFilter::Glob),
        map(
          many0(terminated(identifier, (ws0, opt(char(',')), ws0))),
          OpenFilter::Only,
        ),
      )),
      context("closing brace for open filter", char('}')),
    ),
  ))
  .parse(input)?;
  let filter = filter.unwrap_or(OpenFilter::All);
  Ok((input, (path, filter)))
}

/// The declaration kinds a scoped `open Module in <decl>` may wrap.
fn scoped_open_inner_decl(input: Span) -> Res<Decl> {
  alt((
    map(def_parser, Decl::Def),
    map(class_parser, Decl::Type),
    map(instance_parser, Decl::Ins),
    map(struct_parser, Decl::Type),
    map(inductive_parser, Decl::Type),
  ))
  .parse(input)
}

/// Parses both plain `open Module [{names}]` and scoped
/// `open Module [{names}] in <decl>`, since they share the `open` prefix
/// and module-path/filter parsing.
fn open_parser(input: Span) -> Res<Decl> {
  let (input, attrs) = opt_attributes(input)?;
  let (input, _) = ws0(input)?;
  let (input, start) = info(input)?;
  let (input, _) = tag("open")(input)?;
  let (input, _) = ws1(input)?;
  let (input, (path, filter)) = open_module_path_and_filter(input)?;
  let (input, scoped) =
    opt(preceded((ws1, tag("in"), ws1), scoped_open_inner_decl)).parse(input)?;
  let (input, end) = info(input)?;
  let source_location = SourceRange::new(start.into(), end.into());

  match scoped {
    Some(decl) => Ok((
      input,
      Decl::ScopedOpen {
        path,
        filter,
        attributes: attrs,
        decl: Box::new(decl),
      },
    )),
    None => Ok((
      input,
      Decl::Open(Open {
        path,
        source_location,
        filter,
        attributes: attrs,
      }),
    )),
  }
}

/// `with Dotted.Name { ... }` — a name-prefixing declaration block whose
/// bodies also see the block's own names bare (the self-hosted
/// `ParseLowerCtx.opened` semantics). Every named declaration inside gets
/// `Dotted.Name.` prepended to its name; the block is carried as
/// `Decl::WithBody`, and the loader/checkers open `path` for each inner
/// declaration only, so the implicit open stops at the brace. Nested blocks
/// compose through `Decl::prefixed`.
///
/// `terminated(tag("with"), ws1)` for the keyword boundary — plain
/// `tag("with")` would misbind `withdraw ...` as a block.
fn with_decl_parser(input: Span) -> Res<Decl> {
  let (input, _) = terminated(tag("with"), ws1).parse(input)?;
  let (input, prefix) = def_name(input)?;
  let (input, _) = ws0(input)?;
  let (input, _) = char('{')(input)?;
  let (input, _) = ws0(input)?;
  let (decls, remaining) = decls_until_end(input);
  let (remaining, _) = ws0(remaining)?;
  let (remaining, _) = context("closing brace for with block", char('}')).parse(remaining)?;
  Ok((
    remaining,
    Decl::WithBody {
      path: prefix.clone(),
      decls: decls
        .into_iter()
        .map(|d| Decl::prefixed(&prefix, d))
        .collect(),
    },
  ))
}

/// Same declaration grammar `decl_parser` uses, minus its own leading
/// doc-comment/location bookkeeping — used for `decls { ... }` decl-gen
/// macro template bodies (`defs_block_parser`). Despite the name (kept for
/// historical reasons — it originally excluded decl-level macro calls
/// entirely), it now DOES include `macro_call_decl_parser`: templates need
/// to be able to call other decl-gen macros, including the built-in
/// reflection intrinsic (`reflect_type_info!`) that drives the `derive_*!`
/// macros in `std/derive.mo` — `defmacro derive_lens (T : Type) := decls {
/// reflect_type_info! T derive_lens_meta }` needs
/// `reflect_type_info! T derive_lens_meta` to parse as an ordinary nested
/// `Decl::MacroCall` here.
fn decl_parser_no_macro(input: Span) -> Res<Decl> {
  let (input, decl) = alt((
    mote_attr_parser,
    map(use_parser, Decl::Use),
    open_parser,
    decl_gen_parser,
    map(defmacro_parser, Decl::DefMacro),
    map(def_parser, Decl::Def),
    map(class_parser, Decl::Type),
    map(instance_parser, Decl::Ins),
    map(struct_parser, Decl::Type),
    map(inductive_parser, Decl::Type),
    map(infix_parser, Decl::Infix),
    with_decl_parser,
    macro_call_decl_parser,
  ))
  .parse(input)?;
  Ok((input, decl))
}

fn decl_parser(input: Span) -> Res<SourceContext<Decl>> {
  let (input, opt_doc) = decls_space_parser(input)?;
  let (input, _) = ws0(input)?;
  let (input, start) = info(input)?;
  let (input, decl) = alt((
    mote_attr_parser,
    map(use_parser, Decl::Use),
    open_parser,
    decl_gen_parser,
    map(defmacro_parser, Decl::DefMacro),
    map(def_parser, Decl::Def),
    map(class_parser, Decl::Type),
    map(instance_parser, Decl::Ins),
    map(struct_parser, Decl::Type),
    map(inductive_parser, Decl::Type),
    map(infix_parser, Decl::Infix),
    with_decl_parser,
    macro_call_decl_parser,
  ))
  .parse(input)?;
  let (input, end) = info(input)?;
  let loc = SourceRange::new(start.into(), end.into());
  Ok((input, SourceContext::new(loc, decl, opt_doc)))
}

/// Consumes whitespace and doc comments (///) but NOT regular // comments
/// This is used between declarations to preserve docstrings
fn decls_space_parser<X: Clone>(input: Span<X>) -> Res<Option<Documentation>, X> {
  let (input, leading) =
    many0(alt((multispace1, line_comment_not_doc, block_comment))).parse(input)?;
  let (input, doc) = opt(doc_comment).parse(input)?;
  let (input, _) = many0(alt((multispace1, line_comment_not_doc, block_comment))).parse(input)?;
  let _ = leading;
  Ok((input, doc))
}

#[derive(Debug, Clone)]
pub enum ReplInput {
  Decls(Decl),
  Term(Term),
  // TODO Command,
}

impl Display for ReplInput {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    match self {
      ReplInput::Decls(defs) => write!(f, "{defs:#?}"),
      ReplInput::Term(term) => write!(f, "{term}"),
    }
  }
}

pub fn repl_parser(input: &str) -> Result<ReplInput, ReplParserError> {
  let (_, r) = delimited(
    ws0,
    alt((
      map(term, ReplInput::Term),
      map(decl_parser, |t| ReplInput::Decls(t.value)),
    )),
    ws0,
  )
  .parse(input.into())
  .finish()
  .map_err(|r| ReplParserError {
    source: input.to_string(),
    error: r.into(),
  })?;
  Ok(r)
}

fn decls_parser(input: Span) -> Res<ParsedModule> {
  let (input, module_doc) = opt(doc_comment).parse(input)?;
  let (input, mut decls) = many0(decl_parser).parse(input)?;
  let (input, _) = ws0(input)?;
  // many0 discards the inner error from the last failed decl_parser.
  // If there's remaining input, re-run decl_parser to capture its error
  // (which includes context from inner delimiter parsers) for display.
  if !input.fragment().is_empty() {
    return match decl_parser(input) {
      Err(e) => Err(e),
      Ok((rest, decl)) => {
        decls.push(decl);
        let (rest, _) = ws0(rest)?;
        let (rest, _) = eof(rest)?;
        Ok((rest, ParsedModule { decls, module_doc }))
      }
    };
  }
  let (input, _) = eof(input)?;
  Ok((input, ParsedModule { decls, module_doc }))
}

pub fn parse_file(input: &str) -> Result<ParsedModule, ParseFileError> {
  parse_file_with_path(input, &Default::default())
}

#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ModuleContext {
  pub path: ModulePath,
  pub file: Option<std::path::PathBuf>,
}

impl ModuleContext {
  pub fn new(path: ModulePath, file: Option<std::path::PathBuf>) -> Self {
    Self { path, file }
  }
}

pub fn parse_file_with_path(
  input: &str,
  context: &ModuleContext,
) -> Result<ParsedModule, ParseFileError> {
  let span = Span::new(input, context.clone());
  match decls_parser(span).finish() {
    Ok((_, decls)) => Ok(decls),
    Err(e) => {
      let err: OwnedError = e.into();
      Err(ParseFileError {
        source: input.to_string(),
        error: err,
        context: context.clone(),
      })
    }
  }
}
