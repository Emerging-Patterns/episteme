# A question may name authors: `episteme ask --author <names>`, and the
# `author` argument of the server's `ask` tool
# (laws/ToolQueryIsCliQuery.bend). `Filter.who(value)` reads the value: with
# none the question names no author; else it names the value's pieces
# between commas, each with its surrounding whitespace trimmed, the empty
# ones dropped, in order, and then the whole value, trimmed, when it holds a
# comma: a name may hold one ("Smith, J."), and asked for by its pieces
# alone it was not found while those of others were ("Smith", "J.").
# `author_value_names` says it for every value and every author: the authors
# named are the pieces and the whole. A name that holds a comma is found
# when it is the whole value, not as one of several.
#
# A question that names at least one author is answered with the paragraphs
# of those authors alone, their names compared whole. What its readers named
# of a shard is taken for exactly those paragraphs, in order, whose record's
# author is one of `who`, and no excerpt by another author is printed or
# filed, whatever a reader named and whatever since the question has as well.
# So a question about what one speaker said is answered with that speaker's
# paragraphs or with none. That the others' are dropped before the budget is
# spent, not after, is laws/FilterComesBeforeTheBudget.bend. A record's
# author is what the input that gave it says.
#
# The run's readers are told the authors in the run notice
# (laws/RunNoticeNamesShards.bend); a question that names none is asked
# exactly as before (laws/NoAuthorChangesNothing.bend).
import Base
import ../src/record.bend as R
import ../src/shard.bend as S
import ../src/filter.bend as F
import ../src/excerpt.bend as E
import ../src/read.bend as Rd
import ../src/answer.bend as An
import ./defs/AnsweredParagraphs.bend as D2
import ./defs/ListMembership.bend as D3
import ./defs/Specification.bend as D1

# the author of a record
def rec.author(rec: R.Record) -> String:
  match rec:
    case R.Record{_id, _ts, _source, author, _thread, _parent, _rps, _ptr}:
      author

# the author of a paragraph beside its record
def ln.author(line: S.Shard.Line()) -> String:
  match line:
    case (rec, _pa):
      rec.author(rec)

# the paragraphs of ps, in order, whose record's author is one of who
def kept_by(ps: List<&2, S.Shard.Line()>, +who: List<&2, String>) -> List<&2, S.Shard.Line()>:
  match ps:
    case Nil{}:
      []
    case Con{+line, rest}:
      List.filter.put(S.Shard.Line(), line, kept_by(rest, who), D2.one_of(who, ln.author(line)))

# True when every excerpt of xs is by one of who
def all_by(xs: List<&2, E.Ex>, +who: List<&2, String>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      Bool.and(D2.one_of(who, rec.author(D1.ex.rec(x))), all_by(rest, who))

# LAW: a question that names authors keeps exactly their named paragraphs, in
# order
law author_excerpts:
  for +hits: List<&2, S.Shard>
  for +rs: List<&2, Rd.Read>
  for +name: String
  for +who: List<&2, String>
  for +sh: S.Shard
  for hs: D3.Elem(S.Shard, sh, hits)
  for numbers: {D2.own_numbers(hits) == True{} : Bool}
  for labels: {D2.own_labels(S.Shard.labels(sh)) == True{} : Bool}
  {D2.lines_named(sh, D2.of_shard(sh, An.Answer.only(rs, hits, None{}, name <> who)))
    == kept_by(D2.lines_named(sh, D2.of_shard(sh, rs)), name <> who) : List<&2, S.Shard.Line()>}

# LAW: no excerpt by another author is printed or filed
law author_none_other:
  for +hits: List<&2, S.Shard>
  for +rs: List<&2, Rd.Read>
  for +since: Maybe<&2, String>
  for +name: String
  for +who: List<&2, String>
  for +names: List<&2, Rd.Name>
  for +budget: U32
  for +per: U32
  {all_by(D2.delivered(An.Answer.of(hits, rs, since, name <> who, names, budget, per)), name <> who) == True{} : Bool}

# a name ahead of the others, unless it is empty
def part.put(+name: String, rest: List<&2, String>) -> List<&2, String>:
  match name:
    case SNil{}:
      rest
    case SCon{_c, _t}:
      name <> rest

# the pieces of a value, trimmed, without the empty ones
def parts(ps: List<&2, String>) -> List<&2, String>:
  match ps:
    case Nil{}:
      []
    case Con{piece, rest}:
      part.put(String.trim(piece), parts(rest))

# LAW: the authors a value names are its pieces between commas and, when it
# has any, the whole of it
law author_value_names:
  for +text: String
  for +author: String
  {D2.one_of(F.Filter.who(Some{text}), author)
    == Bool.or(D2.one_of(parts(String.split(text, ',')), author),
      Bool.and(Bool.not(List.is_empty(&2, String, parts(String.split(text, ',')))),
        String.eq(author, String.trim(text)))) : Bool}

# LAW: examples: the value's pieces between commas, trimmed, the empty ones
# dropped, then the whole; a value without a comma names one author, and one
# of commas alone none
law author_value_example:
  for u: Unit
  {[F.Filter.who(Some{" noah, agent ,"}), F.Filter.who(Some{" noah "}), F.Filter.who(Some{" , ,"})]
    == [["noah", "agent", "noah, agent ,"], ["noah"], []] : List<&2, List<&2, String>>}
