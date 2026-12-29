# proofs of laws/AuthorKeepsNamedAuthors.bend
import Base
import ../src/record.bend as R
import ../src/shard.bend as S
import ../src/excerpt.bend as E
import ../src/answer.bend as An
import ../laws/AuthorKeepsNamedAuthors.bend as Laws
import ../laws/FilterComesBeforeTheBudget.bend as L1
import ../laws/defs/AnsweredParagraphs.bend as D2
import ./FilterComesBeforeTheBudget.bend as P1
import ./SinceDropsOldExcerpts.bend as P2
import ./lemmas/BoolFacts.bend as M1
import ./lemmas/TakeAndAppend.bend as M2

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

def Laws.author_value_example(_u):
  {==}
