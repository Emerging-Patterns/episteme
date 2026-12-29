# A question with a since `t` is answered with the paragraphs at or after it
# alone. What its readers named of a shard is taken for exactly those
# paragraphs, in order, whose record's `ts` is not before `t`, and no excerpt
# whose `ts` is before `t` is printed or filed, whatever a reader named and
# whichever authors the question names as well. That the others are dropped
# before the budget is spent, not after, is
# laws/FilterComesBeforeTheBudget.bend.
import Base
import ../src/shard.bend as S
import ../src/excerpt.bend as E
import ../src/read.bend as Rd
import ../src/answer.bend as An
import ./defs/AnsweredParagraphs.bend as D2
import ./defs/ListMembership.bend as D3
import ./defs/Specification.bend as D1

# the time of a paragraph beside its record
def ln.ts(line: S.Shard.Line()) -> String:
  match line:
    case (rec, _pa):
      D1.rec.ts(rec)

# the paragraphs of ps, in order, whose record is at or after since
def kept_after(ps: List<&2, S.Shard.Line()>, +since: String) -> List<&2, S.Shard.Line()>:
  match ps:
    case Nil{}:
      []
    case Con{+line, rest}:
      List.filter.put(S.Shard.Line(), line, kept_after(rest, since), D1.at_or_after(ln.ts(line), since))

# True when no excerpt of xs has a ts before since
def none_before(xs: List<&2, E.Ex>, +since: String) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      Bool.and(Bool.not(String.is_lt(D1.ex.ts(x), since)), none_before(rest, since))

# LAW: a since keeps exactly the named paragraphs at or after it, in order
law since_excerpts:
  for +hits: List<&2, S.Shard>
  for +rs: List<&2, Rd.Read>
  for +since: String
  for +sh: S.Shard
  for hs: D3.Elem(S.Shard, sh, hits)
  for numbers: {D2.own_numbers(hits) == True{} : Bool}
  for labels: {D2.own_labels(S.Shard.labels(sh)) == True{} : Bool}
  {D2.lines_named(sh, D2.of_shard(sh, An.Answer.only(rs, hits, Some{since}, [])))
    == kept_after(D2.lines_named(sh, D2.of_shard(sh, rs)), since) : List<&2, S.Shard.Line()>}

# LAW: no excerpt before the since is printed or filed
law since_none_old:
  for +hits: List<&2, S.Shard>
  for +rs: List<&2, Rd.Read>
  for +since: String
  for +who: List<&2, String>
  for +names: List<&2, Rd.Name>
  for +budget: U32
  for +per: U32
  {none_before(D2.delivered(An.Answer.of(hits, rs, Some{since}, who, names, budget, per)), since) == True{} : Bool}
