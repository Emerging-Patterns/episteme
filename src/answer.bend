# episteme/src/answer: what a question answers with, from what its readers
# named: the labels of the paragraphs it does not ask for, those before its
# since or by an author it does not name, left out first, then the best
# ranked of the rest that fit the budget, and the pages after them
# (laws/FilterComesBeforeTheBudget.bend). Pure: no IO.
import Base
import ./shard.bend as S
import ./filter.bend as F
import ./excerpt.bend as E
import ./read.bend as Rd
import ./rank.bend as Rk

# a question's run before delivery: the excerpts it prints, merged in time
# order, its reads in shard order with only their printed labels, the run's
# shards' own names, how many labels the shards do not have, the excerpts
# of all the readers named and the question asks for, whether the run is
# whole (it prints them all), the excerpts of each page after the first, and
# the lines its footer ends with
type Got is Data:
  Got{xs: List<&2, E.Ex>, rs: List<&2, Rd.Read>, names: List<&2, Rd.Name>, unknown: U32,
    all: List<&2, E.Ex>, whole: Bool, pages: List<&2, List<&2, E.Ex>>, ends: List<&2, String>}

# --- what the question does not ask for ---

# the shards of a run that hold paragraphs a question with this since and
# these authors does not ask for, and the labels of those
def Answer.outs(
  hits: List<&2, S.Shard>,
  +since: Maybe<&2, String>,
  +who: List<&2, String>
) -> List<&2, Rd.Out>:
  match hits:
    case Nil{}:
      []
    case Con{+sh, rest}:
      Rd.Read.out.put(F.Filter.others(sh, since, who), Rd.Read.n(sh), Answer.outs(rest, since, who))

# the reads rs of the shards hits without the labels of the paragraphs a
# question with this since and these authors does not ask for; as they came
# when it has neither
def Answer.only(
  rs: List<&2, Rd.Read>,
  hits: List<&2, S.Shard>,
  since: Maybe<&2, String>,
  who: List<&2, String>
) -> List<&2, Rd.Read>:
  match since who:
    case None{} Nil{}:
      rs
    case since who:
      Rd.Read.without(rs, Answer.outs(hits, since, who))

# how many labels reads named
def Answer.count(rs: List<&2, Rd.Read>) -> Nat:
  match rs:
    case Nil{}:
      0n
    case Con{rd, rest}:
      Nat.add(List.length(&2, String, Rd.Read.labels(Some{rd})), Answer.count(rest))

# the line of a footer that says how many of the paragraphs the readers
# named the question does not ask for, "" when none: a reader that was told
# the since and the authors and takes them names none, one that does not
# spends on those what it could have named of the others
def Answer.left(count: Nat) -> String:
  match count:
    case 0n:
      ""
    case 1n+more:
      String.concat(["left out, as before --since or not by an --author: ", Nat.show(1n+more),
        " of the paragraphs the readers named; others that match may be missing"])

# --- what is printed ---

# the excerpts of reads, merged
def Answer.merged(got: List<&2, List<&2, E.Ex>> & U32) -> List<&2, E.Ex>:
  (lists, _strays) = got
  E.Excerpt.merge(lists)

# each page's excerpts, the pages given as their reads
def Answer.pages(pages: List<&2, List<&2, Rd.Read>>, +hits: List<&2, S.Shard>) -> List<&2, List<&2, E.Ex>>:
  match pages:
    case Nil{}:
      []
    case Con{rs, rest}:
      Answer.merged(Rd.Read.excerpts(hits, rs)) <> Answer.pages(rest, hits)

# the answer that prints the excerpts xs of the narrowed reads near, of the
# excerpts of all the reads (full), beside whether it is whole, the pages
# after the first and the line left
def Answer.got(
  +xs: List<&2, E.Ex>,
  full: List<&2, List<&2, E.Ex>> & U32,
  near: List<&2, Rd.Read>,
  names: List<&2, Rd.Name>,
  whole: Bool,
  pages: List<&2, List<&2, E.Ex>>,
  left: String
) -> Got:
  (every, unknown) = full
  +all = E.Excerpt.merge(every)
  Got{xs, near, names, unknown, all, whole, pages, [Rd.Read.unprinted(xs, all), left]}

# the answer of the reads rs of the shards hits, all of whose labels the
# question asks for: it prints the excerpts of the best ranked that fit the
# budget (Rank.narrow), and holds those of rs as they came and those of each
# page after the first (Rank.rest, at most 99 pages)
def Answer.over(
  +hits: List<&2, S.Shard>,
  +rs: List<&2, Rd.Read>,
  names: List<&2, Rd.Name>,
  +budget: U32,
  +per: U32,
  left: String
) -> Got:
  +items = Rk.Rank.items(hits, rs)
  +near = Rk.Rank.narrow(rs, items, budget, per)
  Answer.got(Answer.merged(Rd.Read.excerpts(hits, near)), Rd.Read.excerpts(hits, rs), near, names,
    Rk.Rank.whole(items, budget, per),
    Answer.pages(Rk.Rank.rest(rs, items, 99n, budget, per), hits), left)

# the answer of a question with this since and these authors, from the reads
# rs of the shards hits: that of the labels it asks for alone
def Answer.of(
  +hits: List<&2, S.Shard>,
  +rs: List<&2, Rd.Read>,
  since: Maybe<&2, String>,
  who: List<&2, String>,
  names: List<&2, Rd.Name>,
  +budget: U32,
  +per: U32
) -> Got:
  +on = Answer.only(rs, hits, since, who)
  Answer.over(hits, on, names, budget, per, Answer.left(Nat.sub(Answer.count(rs), Answer.count(on))))
