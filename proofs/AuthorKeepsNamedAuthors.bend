# proofs of laws/AuthorKeepsNamedAuthors.bend
import Base
import ../src/record.bend as R
import ../src/shard.bend as S
import ../src/filter.bend as F
import ../src/excerpt.bend as E
import ../src/answer.bend as An
import ../laws/AuthorKeepsNamedAuthors.bend as Laws
import ../laws/FilterComesBeforeTheBudget.bend as L1
import ../laws/defs/AnsweredParagraphs.bend as D2
import ./FilterComesBeforeTheBudget.bend as P1
import ./SinceDropsOldExcerpts.bend as P2
import ./lemmas/BoolFacts.bend as M1
import ./lemmas/TakeAndAppend.bend as M2
import ./lemmas/TextOrder.bend as M3

# with no since the lines that fit are those of the authors
law fitting_by:
  for ps: List<&2, S.Shard.Line()>
  for +name: String
  for +who: List<&2, String>
  {D2.fitting(ps, None{}, name <> who) == Laws.kept_by(ps, name <> who) : List<&2, S.Shard.Line()>}

def fitting_by(ps, name, who):
  match ps:
    case Nil{}:
      {==}
    case Con{(R.Record{+id, +ts, +src, +au, +th, +pt, +rps, +ptr}, +pa), +rest}:
      P2.fitting_put(D2.one_of(name <> who, au), (R.Record{id, ts, src, au, th, pt, rps, ptr}, pa),
        D2.fitting(rest, None{}, name <> who), Laws.kept_by(rest, name <> who), fitting_by(rest, name, who))

def Laws.author_excerpts(hits, rs, name, who, sh, hs, numbers, labels):
  Equal.trans(List<&2, S.Shard.Line()>,
    D2.lines_named(sh, D2.of_shard(sh, An.Answer.only(rs, hits, None{}, name <> who))),
    D2.fitting(D2.lines_named(sh, D2.of_shard(sh, rs)), None{}, name <> who),
    Laws.kept_by(D2.lines_named(sh, D2.of_shard(sh, rs)), name <> who),
    L1.fitting_alone(hits, rs, None{}, name <> who, sh, hs, numbers, labels),
    fitting_by(D2.lines_named(sh, D2.of_shard(sh, rs)), name, who))

# excerpts that all fit are by one of the authors
law fit_by:
  for xs: List<&2, E.Ex>
  for +since: Maybe<&2, String>
  for +name: String
  for +who: List<&2, String>
  for h: {D2.all_fit(xs, since, name <> who) == True{} : Bool}
  {Laws.all_by(xs, name <> who) == True{} : Bool}

def fit_by(xs, since, name, who, h):
  match xs:
    case Nil{}:
      {==}
    case Con{E.Ex{R.Record{+id, +ts, +src, +au, +th, +pt, +rps, +ptr}, _ps}, +rest}:
      +hh = h
      +own = Bool.and(D2.in_time(since, ts), D2.one_of(name <> who, au))
      M2.and_tt(D2.one_of(name <> who, au), Laws.all_by(rest, name <> who),
        M1.and_r(D2.in_time(since, ts), D2.one_of(name <> who, au),
          M1.and_l(own, D2.all_fit(rest, since, name <> who), hh)),
        fit_by(rest, since, name, who, M1.and_r(own, D2.all_fit(rest, since, name <> who), hh)))

def Laws.author_none_other(hits, rs, since, name, who, names, budget, per):
  fit_by(D2.delivered(An.Answer.of(hits, rs, since, name <> who, names, budget, per)), since, name, who,
    L1.none_else_delivered(hits, rs, since, name <> who, names, budget, per))

# one of them ahead of the others
def part_same(
  name: String,
  +xs: List<&2, String>,
  +ys: List<&2, String>,
  e: {xs == ys : List<&2, String>}
) -> {F.Filter.who.piece(name, xs) == Laws.part.put(name, ys) : List<&2, String>}:
  match name:
    case SNil{}:
      e
    case SCon{+c, +t}:
      Equal.cong(List<&2, String>, List<&2, String>, zs => SCon{c, t} <> zs, xs, ys, e)

# the pieces as the source takes them are the law's
def parts_same(ps: List<&2, String>) -> {F.Filter.who.pieces(ps) == Laws.parts(ps) : List<&2, String>}:
  match ps:
    case Nil{}:
      {==}
    case Con{+piece, +rest}:
      part_same(String.trim(piece), F.Filter.who.pieces(rest), Laws.parts(rest), parts_same(rest))

# no or behind a value changes it
def or_none(b: Bool) -> {Bool.or(b, False{}) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# or, whichever two are taken first
def or_assoc(a: Bool, b: Bool, c: Bool) -> {Bool.or(a, Bool.or(b, c)) == Bool.or(Bool.or(a, b), c) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# an author is one of names with a name behind them when it is one of them,
# or that name
def one_behind(
  names: List<&2, String>,
  +whole: String,
  +author: String
) -> {D2.one_of(List.append(&2, String, names, [whole]), author)
  == Bool.or(D2.one_of(names, author), String.eq(author, whole)) : Bool}:
  match names:
    case Nil{}:
      or_none(String.eq(author, whole))
    case Con{+name, +rest}:
      %Equal.sym(Bool, D2.one_of(List.append(&2, String, rest, [whole]), author),
        Bool.or(D2.one_of(rest, author), String.eq(author, whole)), one_behind(rest, whole, author))
        : {Bool.or(String.eq(author, name), _)
          == Bool.or(Bool.or(String.eq(author, name), D2.one_of(rest, author)), String.eq(author, whole)) : Bool}
      or_assoc(String.eq(author, name), D2.one_of(rest, author), String.eq(author, whole))

# when the whole is one of the names already, naming it says nothing more
def there(
  b: Bool,
  +names: List<&2, String>,
  +whole: String,
  +author: String,
  e: {String.eq(author, whole) == b : Bool},
  h: {D2.one_of(names, whole) == True{} : Bool}
) -> {D2.one_of(names, author) == Bool.or(D2.one_of(names, author), b) : Bool}:
  match b:
    case True{}:
      %Equal.sym(String, author, whole, M3.eq_true(author, whole, e))
        : {D2.one_of(names, _) == Bool.or(D2.one_of(names, _), True{}) : Bool}
      %Equal.sym(Bool, D2.one_of(names, whole), True{}, h) : {_ == Bool.or(_, True{}) : Bool}
      {==}
    case False{}:
      Equal.sym(Bool, Bool.or(D2.one_of(names, author), False{}), D2.one_of(names, author),
        or_none(D2.one_of(names, author)))

# the names, with the whole behind them or not
def whole_by(
  b: Bool,
  +names: List<&2, String>,
  +whole: String,
  +author: String,
  e: {F.Filter.named(names, whole) == b : Bool}
) -> {D2.one_of(Bool.pick(List<&2, String>, b, names, List.append(&2, String, names, [whole])), author)
  == Bool.or(D2.one_of(names, author), String.eq(author, whole)) : Bool}:
  match b:
    case True{}:
      there(String.eq(author, whole), names, whole, author, {==},
        Equal.trans(Bool, D2.one_of(names, whole), F.Filter.named(names, whole), True{},
          Equal.sym(Bool, F.Filter.named(names, whole), D2.one_of(names, whole), P1.named_eq(names, whole)), e))
    case False{}:
      one_behind(names, whole, author)

# the names of a value whose pieces are names
def names_whole(
  names: List<&2, String>,
  +whole: String,
  +author: String
) -> {D2.one_of(F.Filter.who.whole(names, whole), author)
  == Bool.or(D2.one_of(names, author),
    Bool.and(Bool.not(List.is_empty(&2, String, names)), String.eq(author, whole))) : Bool}:
  match names:
    case Nil{}:
      {==}
    case Con{+name, +rest}:
      whole_by(F.Filter.named(name <> rest, whole), name <> rest, whole, author, {==})

def Laws.author_value_names(text, author):
  %parts_same(String.split(text, ','))
    : {D2.one_of(F.Filter.who(Some{text}), author)
      == Bool.or(D2.one_of(_, author),
        Bool.and(Bool.not(List.is_empty(&2, String, _)), String.eq(author, String.trim(text)))) : Bool}
  names_whole(F.Filter.who.pieces(String.split(text, ',')), String.trim(text), author)

def Laws.author_value_example(_u):
  {==}
