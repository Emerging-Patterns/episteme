# episteme/src/live: which version of a record is current. The log is
# append-only, so a record is changed by appending a later record with the
# same id, and removed by appending a removal: a record with its id whose
# pointer is "removed". The current records of a list are the last record of
# each id, unless that one is a removal; a source's shards hold its current
# records, a changed one where its earlier version was (`Live.next`), and
# `show` finds the record an id means (`Live.meant`): the one its source holds
# when it names one, else the last that any holds (`Live.anywhere`). A batch
# that changes a record holds a removal of its id ahead of the new version, so
# a batch of a source that changes or removes a record holds a removal. Pure:
# no IO.
import Base
import ./record.bend as R
import ./shard.bend as S

# a record's id
def Live.id(rec: R.Record) -> String:
  match rec:
    case R.Record{id, _ts, _source, _author, _thread, _parent, _paras, _ptr}:
      id

# a record's pointer
def Live.ptr(rec: R.Record) -> String:
  match rec:
    case R.Record{_id, _ts, _source, _author, _thread, _parent, _paras, ptr}:
      ptr

# the pointer of a removal
def Live.removed() -> String:
  "removed"

# True when a record is a removal: its pointer is "removed"
def Live.gone(+rec: R.Record) -> Bool:
  String.eq(Live.ptr(rec), Live.removed())

# True when some record of xs is a removal: its source's shards are then
# packed again from its current records, never extended
def Live.marked(xs: List<&2, R.Record>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{+x, rest}:
      Bool.or(Live.gone(x), Live.marked(rest))

# True when id is the id of some record of xs
def Live.has(+id: String, xs: List<&2, R.Record>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{x, rest}:
      Bool.or(String.eq(Live.id(x), id), Live.has(id, rest))

# x ahead of rest unless a later record has its id or it is a removal
def Live.put(later: Bool, gone: Bool, rec: R.Record, rest: List<&2, R.Record>) -> List<&2, R.Record>:
  match later:
    case True{}:
      rest
    case False{}:
      match gone:
        case True{}:
          rest
        case False{}:
          rec <> rest

# the current records of xs, in order: each record of xs that no later
# record of xs has the id of, unless it is a removal
def Live.of(xs: List<&2, R.Record>) -> List<&2, R.Record>:
  match xs:
    case Nil{}:
      []
    case Con{+x, +rest}:
      Live.put(Live.has(Live.id(x), rest), Live.gone(x), x, Live.of(rest))

# what a record with the id gives: the find in the rest when a later record
# has the id, none when it is a removal, else the record
def Live.found(
  later: Bool,
  gone: Bool,
  rec: R.Record,
  next: Maybe<&2, R.Record>
) -> Maybe<&2, R.Record>:
  match later:
    case True{}:
      next
    case False{}:
      match gone:
        case True{}:
          None{}
        case False{}:
          Some{rec}

# what the find at x gives: when x has the id, what Live.found says, the
# later records' ids checked only then; else the find in the rest
def Live.found.at(
  hit: Bool,
  later: Unit -> Bool,
  gone: Bool,
  rec: R.Record,
  next: Maybe<&2, R.Record>
) -> Maybe<&2, R.Record>:
  match hit:
    case True{}:
      Live.found(later(Unit{}), gone, rec, next)
    case False{}:
      next

# the current record of xs with the id, or none when there is none or the
# last record with it is a removal: what `show` prints, in one pass over
# the log, where Live.of would be quadratic
def Live.find(+id: String, xs: List<&2, R.Record>) -> Maybe<&2, R.Record>:
  match xs:
    case Nil{}:
      None{}
    case Con{+x, +rest}:
      Live.found.at(String.eq(Live.id(x), id), _u => Live.has(Live.id(x), rest),
        Live.gone(x), x, Live.find(id, rest))

# --- an id that several sources have ---

# True when some record of xs is of the source
def Live.sourced(+src: String, xs: List<&2, R.Record>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{x, rest}:
      Bool.or(String.eq(S.Shard.src(x), src), Live.sourced(src, rest))

# what the records after rec give, else rec unless its source is done with it
def Live.anywhere.or(after: Maybe<&2, R.Record>, past: Bool, rec: R.Record) -> Maybe<&2, R.Record>:
  match after past:
    case Some{later} _:
      Some{later}
    case None{} True{}:
      None{}
    case None{} False{}:
      Some{rec}

# of the records xs with one id, in log order, the last that its source holds
# still: it is no removal, and no later one is of its source. None when no
# source holds the id
def Live.anywhere(xs: List<&2, R.Record>) -> Maybe<&2, R.Record>:
  match xs:
    case Nil{}:
      None{}
    case Con{+x, +rest}:
      Live.anywhere.or(Live.anywhere(rest), Bool.or(Live.gone(x), Live.sourced(S.Shard.src(x), rest)), x)

# --- the source an id names ---

# what the text from chr on gives: the text before its last "@" when the
# rest has one, "" when chr is the last "@", else none
def Live.cut.if(at: Bool, chr: Char, got: Maybe<&2, String>) -> Maybe<&2, String>:
  match got:
    case Some{before}:
      Some{SCon{chr, before}}
    case None{}:
      Bool.pick(Maybe<&2, String>, at, Some{""}, None{})

# the text before the last "@" of str, or none when it has no "@": the
# source a record id names when the id is <source>@<key> with no "@" in
# the key
def Live.source(str: String) -> Maybe<&2, String>:
  match str:
    case SNil{}:
      None{}
    case SCon{+chr, rest}:
      Live.cut.if(Char.is_eq(chr, '@'), chr, Live.source(rest))

# got, else what follows
def Live.or(got: Maybe<&2, R.Record>, next: Maybe<&2, R.Record>) -> Maybe<&2, R.Record>:
  match got:
    case Some{rec}:
      Some{rec}
    case None{}:
      next

# of the records xs the current one with the id in the source src, when that
# has one; else, as without a source, the last that any source holds, xs being
# those with the id
def Live.meant(src: Maybe<&2, String>, id: String, +xs: List<&2, R.Record>) -> Maybe<&2, R.Record>:
  match src:
    case None{}:
      Live.anywhere(xs)
    case Some{named}:
      Live.or(Live.find(id, S.Shard.only(named, xs)), Live.anywhere(xs))

# --- records by their ids ---

# records split in two by a bit of a number made of their ids, each part by
# the next bit, down to the few whose numbers end in the same bits. A source
# has tens of thousands of records and a batch thousands, so a record is
# looked up among those few and not compared with every one
type Tree is Data:
  Tip{recs: List<&2, R.Record>}
  Fork{even: Tree, odd: Tree}

# how many bits a tree is split by
def Live.deep() -> Nat:
  12n

# a number made of all of an id
def Live.number(id: String) -> U32:
  match id:
    case SNil{}:
      0
    case SCon{chr, rest}:
      U32.add(Char.to_u32(chr), U32.mul(31, Live.number(rest)))

# the part of a tree for one value of a bit
def Live.part(tree: Tree, odd: Bool) -> Tree:
  match tree odd:
    case Tip{recs} _:
      Tip{recs}
    case Fork{_even, part} True{}:
      part
    case Fork{part, _odd} False{}:
      part

# the tree whose part for the bit's value is part, and the other
def Live.join(odd: Bool, part: Tree, other: Tree) -> Tree:
  match odd:
    case True{}:
      Fork{other, part}
    case False{}:
      Fork{part, other}

# the records of a tree that is split no further
def Live.tip(tree: Tree) -> List<&2, R.Record>:
  match tree:
    case Tip{recs}:
      recs
    case Fork{_even, _odd}:
      []

# whether a number is odd
def Live.odd(num: U32) -> Bool:
  U32.is_eq(U32.and(num, 1), 1)

# the tree with rec, whose number is num, ahead of the records it is among
def Live.plant(deep: Nat, +num: U32, rec: R.Record, +tree: Tree) -> Tree:
  match deep:
    case 0n:
      Tip{rec <> Live.tip(tree)}
    case 1n+less:
      +odd = Live.odd(num)
      Live.join(odd, Live.plant(less, U32.shr(num), rec, Live.part(tree, odd)), Live.part(tree, Bool.not(odd)))

# the records of a tree among which one of the number num is
def Live.among(deep: Nat, +num: U32, tree: Tree) -> List<&2, R.Record>:
  match deep:
    case 0n:
      Live.tip(tree)
    case 1n+less:
      Live.among(less, U32.shr(num), Live.part(tree, Live.odd(num)))

# the tree with one more record, ahead of those near it
def Live.grow(+x: R.Record, tree: Tree) -> Tree:
  Live.plant(Live.deep(), Live.number(Live.id(x)), x, tree)

# the tree of records
def Live.tree(xs: List<&2, R.Record>) -> Tree:
  match xs:
    case Nil{}:
      Tip{[]}
    case Con{x, rest}:
      Live.grow(x, Live.tree(rest))

# the records of a tree among which all with the id are, in order
def Live.near(id: String, tree: Tree) -> List<&2, R.Record>:
  Live.among(Live.deep(), Live.number(id), tree)

# --- reading a source's records back from its shards ---

# True when a line's record id is the one the line before was of
def Live.same(last: Maybe<&2, String>, +id: String) -> Bool:
  match last:
    case None{}:
      False{}
    case Some{prev}:
      String.eq(id, prev)

# the record of a line ahead of the rest unless the line before was of it
def Live.firsts.if(same: Bool, rec: R.Record, rest: List<&2, R.Record>) -> List<&2, R.Record>:
  match same:
    case True{}:
      rest
    case False{}:
      rec <> rest

# the records of lines, in order, each once at the first of its run of
# lines; last is the id of the line before them
def Live.firsts(ls: List<&2, S.Shard.Line()>, last: Maybe<&2, String>) -> List<&2, R.Record>:
  match ls:
    case Nil{}:
      []
    case Con{line, rest}:
      match line:
        case (+rec, _pa):
          Live.firsts.if(Live.same(last, Live.id(rec)), rec,
            Live.firsts(rest, Some{Live.id(rec)}))

# the paragraphs of shards, in order, each beside its record
def Live.lines(ss: List<&2, S.Shard>) -> List<&2, S.Shard.Line()>:
  match ss:
    case Nil{}:
      []
    case Con{sh, rest}:
      match sh:
        case S.Shard{_n, items, _sources, _chars, _frozen}:
          List.append(&2, S.Shard.Line(), S.Shard.lines(items), Live.lines(rest))

# the records a source's shards hold, in order, each once
def Live.held(ss: List<&2, S.Shard>) -> List<&2, R.Record>:
  Live.firsts(Live.lines(ss), None{})

# --- a batch applied to a source's current records ---

# what a current record becomes after a batch, ahead of rest: itself when
# the batch names no record with its id, else the batch's last version of
# the id, nothing when that is a removal
def Live.kept.one(
  named: Bool,
  rec: R.Record,
  last: Maybe<&2, R.Record>,
  rest: List<&2, R.Record>
) -> List<&2, R.Record>:
  match named:
    case False{}:
      rec <> rest
    case True{}:
      match last:
        case None{}:
          rest
        case Some{y}:
          y <> rest

# the records m after the batch ys, each at its place: a record whose id ys
# names in its last version, or gone when that is a removal, every other as
# it was
def Live.kept(m: List<&2, R.Record>, +ys: List<&2, R.Record>) -> List<&2, R.Record>:
  match m:
    case Nil{}:
      []
    case Con{+r, rest}:
      Live.kept.one(Live.has(Live.id(r), ys), r, Live.find(Live.id(r), ys), Live.kept(rest, ys))

# rec ahead of rest unless it has the id
def Live.less.if(hit: Bool, rec: R.Record, rest: List<&2, R.Record>) -> List<&2, R.Record>:
  match hit:
    case True{}:
      rest
    case False{}:
      rec <> rest

# the records of zs whose id is not id, in order
def Live.less(+id: String, zs: List<&2, R.Record>) -> List<&2, R.Record>:
  match zs:
    case Nil{}:
      []
    case Con{+z, rest}:
      Live.less.if(String.eq(Live.id(z), id), z, Live.less(id, rest))

# the records of zs whose id no record of m has, in order
def Live.added(m: List<&2, R.Record>, zs: List<&2, R.Record>) -> List<&2, R.Record>:
  match m:
    case Nil{}:
      zs
    case Con{r, rest}:
      Live.added(rest, Live.less(Live.id(r), zs))

# a source's current records m after the batch ys: m with each record at
# its place in the last version ys gives its id, less those ys removes, then
# the current records of ys whose ids m lacks
def Live.next(+m: List<&2, R.Record>, +ys: List<&2, R.Record>) -> List<&2, R.Record>:
  List.append(&2, R.Record, Live.kept(m, ys), Live.added(m, Live.of(ys)))

# Live.kept of the records whose tree is tree
def Live.kept.by(m: List<&2, R.Record>, +tree: Tree) -> List<&2, R.Record>:
  match m:
    case Nil{}:
      []
    case Con{+r, rest}:
      +few = Live.near(Live.id(r), tree)
      Live.kept.one(Live.has(Live.id(r), few), r, Live.find(Live.id(r), few), Live.kept.by(rest, tree))

# records by their ids beside those of them that are current
type Now is Data:
  Now{tree: Tree, recs: List<&2, R.Record>}

# one more record ahead: it is current when none of the others has its id and
# it is no removal
def Live.now.put(+x: R.Record, got: Now) -> Now:
  match got:
    case Now{+tree, recs}:
      Now{Live.grow(x, tree), Live.put(Live.has(Live.id(x), Live.near(Live.id(x), tree)), Live.gone(x), x, recs)}

# records by their ids beside Live.of them
def Live.now(xs: List<&2, R.Record>) -> Now:
  match xs:
    case Nil{}:
      Now{Live.tree([]), []}
    case Con{x, rest}:
      Live.now.put(x, Live.now(rest))

# the records of zs whose id none of a tree has, in order: Live.added of the
# records whose tree it is
def Live.added.by(zs: List<&2, R.Record>, +tree: Tree) -> List<&2, R.Record>:
  match zs:
    case Nil{}:
      []
    case Con{+z, rest}:
      Live.less.if(Live.has(Live.id(z), Live.near(Live.id(z), tree)), z, Live.added.by(rest, tree))

# the records m after the batch whose records by their ids, and whose current
# ones, now holds
def Live.next.in(+m: List<&2, R.Record>, now: Now) -> List<&2, R.Record>:
  match now:
    case Now{tree, recs}:
      List.append(&2, R.Record, Live.kept.by(m, tree), Live.added.by(recs, Live.tree(m)))

# Live.next, each record looked up among the few its id leads to and not
# compared with every one of the other list
def Live.next.by(+m: List<&2, R.Record>, ys: List<&2, R.Record>) -> List<&2, R.Record>:
  Live.next.in(m, Live.now(ys))

# a source's shards packed again, from shard 1, from the records they hold
# after the batch ys
def Live.repack(+cap: U32, ss: List<&2, S.Shard>, ys: List<&2, R.Record>) -> List<&2, S.Shard>:
  S.Shard.pack(cap, 1, Live.next.by(Live.held(ss), ys))

# --- the record a source's shards hold ---
#
# what `show` asks while the notes are behind the shards, and an ingest that
# compares its input with the shards

# rec when it has the id, else the first of the rest with it
def Live.pick.if(hit: Bool, rec: R.Record, rest: Maybe<&2, R.Record>) -> Maybe<&2, R.Record>:
  match hit:
    case True{}:
      Some{rec}
    case False{}:
      rest

# the first record of xs with the id, or none: what `show` takes from the
# records a source's shards hold
def Live.pick(+id: String, xs: List<&2, R.Record>) -> Maybe<&2, R.Record>:
  match xs:
    case Nil{}:
      None{}
    case Con{+x, rest}:
      Live.pick.if(String.eq(Live.id(x), id), x, Live.pick(id, rest))

# the record the records waiting give for the id when some of them have it,
# else the first with it among held
def Live.latest.if(
  has: Bool,
  id: String,
  waiting: List<&2, R.Record>,
  held: List<&2, R.Record>
) -> Maybe<&2, R.Record>:
  match has:
    case True{}:
      Live.find(id, waiting)
    case False{}:
      Live.pick(id, held)

# the current record with the id of a source of which the log's last records
# are not packed yet: when some of them have the id, what they give, else
# the first with it among the records its shards hold
def Live.latest(+id: String, +waiting: List<&2, R.Record>, held: List<&2, R.Record>) -> Maybe<&2, R.Record>:
  Live.latest.if(Live.has(id, waiting), id, waiting, held)
