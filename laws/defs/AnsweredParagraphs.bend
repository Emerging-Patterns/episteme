# which records a question with a since and authors asks for, what a read
# names of a shard, and what an answer delivers
import Base
import ../../src/record.bend as R
import ../../src/shard.bend as S
import ../../src/excerpt.bend as E
import ../../src/read.bend as Rd
import ../../src/answer.bend as An
import ./Specification.bend as D1

# --- the records that fit ---

# True when ts is at or after the since, or there is none
def in_time(since: Maybe<&2, String>, +ts: String) -> Bool:
  match since:
    case None{}:
      True{}
    case Some{+at}:
      D1.at_or_after(ts, at)

# True when author is one of who
def one_of(who: List<&2, String>, +author: String) -> Bool:
  match who:
    case Nil{}:
      False{}
    case Con{name, rest}:
      Bool.or(String.eq(author, name), one_of(rest, author))

# True when author is one of who, or who names none
def by_one(who: List<&2, String>, +author: String) -> Bool:
  match who:
    case Nil{}:
      True{}
    case Con{name, rest}:
      one_of(name <> rest, author)

# True when the record fits the since and the authors
def fits(since: Maybe<&2, String>, who: List<&2, String>, rec: R.Record) -> Bool:
  match rec:
    case R.Record{_id, ts, _source, author, _thread, _parent, _paras, _ptr}:
      Bool.and(in_time(since, ts), by_one(who, author))

# --- what a read names ---

# line ahead of rest when its record fits
def fitting.if(fit: Bool, line: S.Shard.Line(), rest: List<&2, S.Shard.Line()>) -> List<&2, S.Shard.Line()>:
  match fit:
    case True{}:
      line <> rest
    case False{}:
      rest

# the lines of ps, in order, whose record fits
def fitting(
  ps: List<&2, S.Shard.Line()>,
  +since: Maybe<&2, String>,
  +who: List<&2, String>
) -> List<&2, S.Shard.Line()>:
  match ps:
    case Nil{}:
      []
    case Con{line, rest}:
      match line:
        case (+rec, pa):
          fitting.if(fits(since, who, rec), (rec, pa), fitting(rest, since, who))

# the excerpts of a resolve
def resolved(got: List<&2, E.Ex> & U32) -> List<&2, E.Ex>:
  match got:
    case (xs, _k):
      xs

# the paragraphs of the shard that labels name, each beside its record
def lines_named(sh: S.Shard, labels: List<&2, String>) -> List<&2, S.Shard.Line()>:
  D1.lines(resolved(E.Excerpt.resolve(sh, labels)))

# True when each label is of one paragraph alone
def own_labels(labels: List<&2, S.Shard.Label()>) -> Bool:
  match labels:
    case Nil{}:
      True{}
    case Con{lab, +rest}:
      match lab:
        case (+l, _at):
          Bool.and(Bool.not(D1.labelled(l, rest)), own_labels(rest))

# the labels resolved on a shard of the reads of a run
def of_shard(sh: S.Shard, rs: List<&2, Rd.Read>) -> List<&2, String>:
  Rd.Read.labels(Rd.Read.find(Rd.Read.n(sh), rs))

# True when a shard of ss has the number num
def numbered(+num: U32, ss: List<&2, S.Shard>) -> Bool:
  match ss:
    case Nil{}:
      False{}
    case Con{sh, rest}:
      Bool.or(U32.is_eq(Rd.Read.n(sh), num), numbered(num, rest))

# True when each shard has a number of its own
def own_numbers(ss: List<&2, S.Shard>) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{sh, +rest}:
      Bool.and(Bool.not(numbered(Rd.Read.n(sh), rest)), own_numbers(rest))

# --- what an answer delivers ---

# the excerpts an answer prints, those it files, and those of its pages
def delivered(got: An.Got) -> List<&2, E.Ex>:
  match got:
    case An.Got{xs, _rs, _names, _unknown, all, _whole, pages, _ends}:
      List.append(&2, E.Ex, xs, List.append(&2, E.Ex, all, List.concat(&2, E.Ex, pages)))

# True when the record of each excerpt of xs fits
def all_fit(xs: List<&2, E.Ex>, +since: Maybe<&2, String>, +who: List<&2, String>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      Bool.and(fits(since, who, D1.ex.rec(x)), all_fit(rest, since, who))
