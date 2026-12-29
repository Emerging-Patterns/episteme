# proofs of laws/SinceDropsOldExcerpts.bend
import Base
import ../src/record.bend as R
import ../src/shard.bend as S
import ../src/excerpt.bend as E
import ../src/answer.bend as An
import ../laws/FilterComesBeforeTheBudget.bend as L1
import ../laws/SinceDropsOldExcerpts.bend as Laws
import ../laws/defs/AnsweredParagraphs.bend as D2
import ../laws/defs/Specification.bend as D1
import ./FilterComesBeforeTheBudget.bend as P1
import ./lemmas/BoolFacts.bend as M1
import ./lemmas/TakeAndAppend.bend as M2

# a test and true is the test
def and_true(b: Bool) -> {Bool.and(b, True{}) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# a line kept by its fit is one put by the filter
def fitting_put(
  b: Bool,
  -line: S.Shard.Line(),
  -a: List<&2, S.Shard.Line()>,
  -c: List<&2, S.Shard.Line()>,
  e: {a == c : List<&2, S.Shard.Line()>}
) -> {D2.fitting.if(b, line, a) == List.filter.put(S.Shard.Line(), line, c, b) : List<&2, S.Shard.Line()>}:
  match b:
    case True{}:
      Equal.cong(List<&2, S.Shard.Line()>, List<&2, S.Shard.Line()>, x => line <> x, a, c, e)
    case False{}:
      e

# with no authors the lines that fit are those at or after the since
law fitting_after:
  for ps: List<&2, S.Shard.Line()>
  for +since: String
  {D2.fitting(ps, Some{since}, []) == Laws.kept_after(ps, since) : List<&2, S.Shard.Line()>}

def fitting_after(ps, since):
  match ps:
    case Nil{}:
      {==}
    case Con{(R.Record{+id, +ts, +src, +au, +th, +pt, +rps, +ptr}, +pa), +rest}:
      +line = {(R.Record{id, ts, src, au, th, pt, rps, ptr}, pa) : S.Shard.Line()}
      %Equal.sym(Bool, Bool.and(D1.at_or_after(ts, since), True{}), D1.at_or_after(ts, since),
        and_true(D1.at_or_after(ts, since)))
        : {D2.fitting.if(_, line, D2.fitting(rest, Some{since}, []))
          == List.filter.put(S.Shard.Line(), line, Laws.kept_after(rest, since), D1.at_or_after(ts, since))
          : List<&2, S.Shard.Line()>}
      fitting_put(D1.at_or_after(ts, since), line, D2.fitting(rest, Some{since}, []), Laws.kept_after(rest, since),
        fitting_after(rest, since))

def Laws.since_excerpts(hits, rs, since, sh, hs, numbers, labels):
  Equal.trans(List<&2, S.Shard.Line()>,
    D2.lines_named(sh, D2.of_shard(sh, An.Answer.only(rs, hits, Some{since}, []))),
    D2.fitting(D2.lines_named(sh, D2.of_shard(sh, rs)), Some{since}, []),
    Laws.kept_after(D2.lines_named(sh, D2.of_shard(sh, rs)), since),
    L1.fitting_alone(hits, rs, Some{since}, [], sh, hs, numbers, labels),
    fitting_after(D2.lines_named(sh, D2.of_shard(sh, rs)), since))

# excerpts that all fit are none before the since
law fit_after:
  for xs: List<&2, E.Ex>
  for +since: String
  for +who: List<&2, String>
  for h: {D2.all_fit(xs, Some{since}, who) == True{} : Bool}
  {Laws.none_before(xs, since) == True{} : Bool}

def fit_after(xs, since, who, h):
  match xs:
    case Nil{}:
      {==}
    case Con{E.Ex{R.Record{+id, +ts, +src, +au, +th, +pt, +rps, +ptr}, _ps}, +rest}:
      +hh = h
      +own = Bool.and(D1.at_or_after(ts, since), D2.by_one(who, au))
      M2.and_tt(D1.at_or_after(ts, since), Laws.none_before(rest, since),
        M1.and_l(D1.at_or_after(ts, since), D2.by_one(who, au), M1.and_l(own, D2.all_fit(rest, Some{since}, who), hh)),
        fit_after(rest, since, who, M1.and_r(own, D2.all_fit(rest, Some{since}, who), hh)))

def Laws.since_none_old(hits, rs, since, who, names, budget, per):
  fit_after(D2.delivered(An.Answer.of(hits, rs, Some{since}, who, names, budget, per)), since, who,
    L1.none_else_delivered(hits, rs, Some{since}, who, names, budget, per))
