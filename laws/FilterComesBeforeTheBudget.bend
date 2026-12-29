# A question may say from when on (`--since`) and by whom (`--author`). It
# then asks for the records that fit: at or after the since, and by one of
# the authors, each when it has them. Its answer is the best of the
# paragraphs of those records, up to the budget: what does not fit is left
# out before the budget is spent, and takes nothing of it.
#
# A reader ranks whole shards, and a shard holds records of many days and
# speakers. `Filter.others(sh, since, who)` is the labels of the shard's
# paragraphs whose record does not fit, and `Answer.only(rs, hits, since,
# who)` is the reads without those, each kept label with its rank
# (`Read.without`, laws/QuestionsRunWhileIngestWrites.bend, laws
# `seen_ranked` and `seen_unranked`). What a read so left names is exactly
# what it named of the records that fit, in the same order (`fitting_alone`).
# `Answer.of` is the answer of a question, and it is that of a question with
# neither since nor authors over the reads so left (`answer_of_the_fitting`):
# the ranks, the budget, the pages after the first and the run files
# (laws/BestRankedArePrinted.bend, laws/NextBestAreInPages.bend) never see
# the rest. So nothing is printed only when no label a reader named fits, or
# those that do are more than a question prints with none ranked before the
# rest. No excerpt it prints or files is of a record that does not fit,
# whatever a reader returned (`none_else_delivered`). With neither, nothing
# is left out (`unfiltered_as_named`).
#
# A reader has a depth of its own, and would spend it on what does not fit:
# so the run notice says the authors (laws/RunNoticeNamesShards.bend) and,
# after its other fields, the since: `Read.dated` is `Read.announce`
# (laws/DepthLimitsARankedRun.bend) and one more field, `"since"`, the time
# records' `ts` are compared with (`since_is_said_last`, `no_since_as_before`).
# A reader that ranks the run (deploy/f2) then takes no paragraph of a record
# before it. One that does not know the field, or is sent each shard's text,
# names the others as well; they are left out all the same, and the footer
# says how many, since what they took of the reader's depth is missing from
# the answer (`left_out_is_said`, `none_left_out`).
#
# What is assumed here: `fitting_alone` is for a shard whose paragraphs have
# each a label of their own, as fewer than 2^32 have. Not proved: that a
# reader keeps to the since is the reader's; `tests/serve.sh` checks that the
# fixture reader is told it, and the answer of one that does not know it.
# also rests on: laws/QuestionsRunWhileIngestWrites.bend
import Base
import ../src/para.bend as P
import ../src/record.bend as R
import ../src/shard.bend as S
import ../src/filter.bend as F
import ../src/excerpt.bend as E
import ../src/read.bend as Rd
import ../src/answer.bend as An
import ./defs/AnsweredParagraphs.bend as D2
import ./defs/ListMembership.bend as D3
import ./defs/Specification.bend as D1
import ezjson@1.6.0.0/main.bend as Json
import ezjson@1.6.0.0/src/value.bend as Value

# --- the records that fit ---

# LAW: the code's test of a record is this one
law fits_is_fits:
  for since: Maybe<&2, String>
  for who: List<&2, String>
  for rec: R.Record
  {F.Filter.fits(since, who, rec) == D2.fits(since, who, rec) : Bool}

# --- what is left of a read ---

# LAW: what the reads name of a shard, without the labels of the others, is
# exactly what they named of its records that fit, in the same order
law fitting_alone:
  for +hits: List<&2, S.Shard>
  for +rs: List<&2, Rd.Read>
  for +since: Maybe<&2, String>
  for +who: List<&2, String>
  for +sh: S.Shard
  for hs: D3.Elem(S.Shard, sh, hits)
  for numbers: {D2.own_numbers(hits) == True{} : Bool}
  for labels: {D2.own_labels(S.Shard.labels(sh)) == True{} : Bool}
  {D2.lines_named(sh, D2.of_shard(sh, An.Answer.only(rs, hits, since, who)))
    == D2.fitting(D2.lines_named(sh, D2.of_shard(sh, rs)), since, who) : List<&2, S.Shard.Line()>}

# --- the answer ---

# LAW: the answer of a question with a since or authors is the answer of one
# with neither over the reads without what does not fit
law answer_of_the_fitting:
  for +hits: List<&2, S.Shard>
  for +rs: List<&2, Rd.Read>
  for +since: Maybe<&2, String>
  for +who: List<&2, String>
  for names: List<&2, Rd.Name>
  for +budget: U32
  for +per: U32
  {An.Answer.of(hits, rs, since, who, names, budget, per)
    == An.Answer.over(hits, An.Answer.only(rs, hits, since, who), names, budget, per,
      An.Answer.left(Nat.sub(An.Answer.count(rs), An.Answer.count(An.Answer.only(rs, hits, since, who)))))
    : An.Got}

# LAW: with neither since nor authors every read is taken as it came
law unfiltered_as_named:
  for +hits: List<&2, S.Shard>
  for +rs: List<&2, Rd.Read>
  for names: List<&2, Rd.Name>
  for +budget: U32
  for +per: U32
  {An.Answer.of(hits, rs, None{}, [], names, budget, per) == An.Answer.over(hits, rs, names, budget, per, "")
    : An.Got}

# LAW: no excerpt of a record that does not fit is printed or filed,
# whatever a reader returned
law none_else_delivered:
  for +hits: List<&2, S.Shard>
  for +rs: List<&2, Rd.Read>
  for +since: Maybe<&2, String>
  for +who: List<&2, String>
  for names: List<&2, Rd.Name>
  for +budget: U32
  for +per: U32
  {D2.all_fit(D2.delivered(An.Answer.of(hits, rs, since, who, names, budget, per)), since, who) == True{} : Bool}

# a record of the source c, of one paragraph of nine characters
def day(id: String, ts: String, author: String) -> S.Item:
  S.Item{R.Record{id, ts, "c", author, "", "", [P.Para{1, 0, 9, "nine long"}], ""}, 1, 1}

# three records, of three days, the middle one by b
def days() -> List<&2, S.Item>:
  [day("c@1", "2026-01-01T00:00:00.000Z", "a"), day("c@2", "2026-01-02T00:00:00.000Z", "b"),
    day("c@3", "2026-01-03T00:00:00.000Z", "a")]

# the record ids of excerpts
def ids(xs: List<&2, E.Ex>) -> List<&2, String>:
  match xs:
    case Nil{}:
      []
    case Con{x, rest}:
      D1.rec.id(D1.ex.rec(x)) <> ids(rest)

# the record ids of the excerpts an answer prints
def printed(got: An.Got) -> List<&2, String>:
  match got:
    case An.Got{xs, _rs, _names, _unknown, _all, _whole, _pages, _ends}:
      ids(xs)

# the answer, of a budget that fits one paragraph, of a reader that ranks
# the oldest of the three first
def oldest_first(since: Maybe<&2, String>, who: List<&2, String>) -> List<&2, String>:
  printed(An.Answer.of([S.Shard{1, days(), ["c"], 40, True{}}],
    [Rd.Read{1, "u", ["p1", "p2", "p3"], [1, 2, 3], True{}, "", 0, 0, 0, 0}], since, who, [], 9, 100))

# LAW: an example: the one paragraph printed is the best ranked of those
# that fit, however many ranked before it do not
law best_that_fits_example:
  for u: Unit
  {[oldest_first(None{}, []), oldest_first(Some{"2026-01-02T00:00:00.000Z"}, []),
      oldest_first(None{}, ["b"]), oldest_first(Some{"2026-01-02T00:00:00.000Z"}, ["a"]),
      oldest_first(Some{"2026-01-03T00:00:00.000Z"}, ["b"])]
    == [["c@1"], ["c@2"], ["c@2"], ["c@3"], []] : List<&2, List<&2, String>>}

# --- what is said of it ---

# LAW: the footer says how many labels were left out when some were
law left_out_is_said:
  for more: Nat
  {String.starts_with(An.Answer.left(1n+more), "left out, as before --since or not by an --author: ")
    == True{} : Bool}

# LAW: and says nothing when none was
law none_left_out:
  for u: Unit
  {An.Answer.left(0n) == "" : String}

# --- what the readers are told ---

# LAW: a question with no since is announced exactly as before
law no_since_as_before:
  for names: List<&2, Rd.Name>
  for question: String
  for who: List<&2, String>
  for depth: Maybe<&2, U32>
  {Rd.Read.dated(names, question, who, depth, None{}) == Rd.Read.announce(names, question, who, depth)
    : Value.Json}

# LAW: a since is announced after every other field
law since_is_said_last:
  for names: List<&2, Rd.Name>
  for question: String
  for who: List<&2, String>
  for depth: Maybe<&2, U32>
  for at: String
  {Rd.Read.dated(names, question, who, depth, Some{at})
    == Json.obj(List.append(&1, String & Value.Json,
      Rd.Read.announce.fields(Rd.Read.notice.fields(question, Rd.Read.notice.names(names), who), depth),
      [("since", Json.str(at))])) : Value.Json}

# LAW: an example: the notice of a question that says all it can
law notice_example:
  for u: Unit
  {Json.print(Rd.Read.dated([Rd.Name{"c", 1}], "q", ["a"], Some{5}, Some{"2026-01-02T00:00:00.000Z"}))
    == "{\"question\":\"q\",\"shards\":[{\"source\":\"c\",\"n\":1}],\"authors\":[\"a\"],\"depth\":5,\"since\":\"2026-01-02T00:00:00.000Z\"}"
    : String}
