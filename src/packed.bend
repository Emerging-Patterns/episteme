# episteme/src/packed: what a question finds in a source's directory while
# an ingest writes it. A source's shards are its numbered frozen shards and
# its tail (src/shard.bend); its `sizes` file says which of them a question
# reads (`Held`), and is written last, whole or not at all, so a question
# sees the shards of before a batch or of after it
# (laws/QuestionsRunWhileIngestWrites.bend). Pure: no IO.
import Base
import ./para.bend as P
import ./record.bend as R
import ./shard.bend as S
import ./excerpt.bend as E
import ezjson@1.6.0.0/main.bend as Json
import ezjson@1.6.0.0/src/value.bend as Value

# a shard's size: its code points, its paragraphs, the latest ts among its
# records ("" when it holds none), and how many records start in it (its
# items from a record's first paragraph)
type Sz is Data:
  Sz{chars: U32, paras: U32, last: String, recs: U32}

# the shards of a source a question reads: the last log batch holding one of
# its records packed, the batch that last packed it again from shard 1 (0
# when none did), the sizes of its frozen shards 1, 2, ... and the size of
# its tail, numbered one more than they are
type Held is Data:
  Held{covered: U32, swap: U32, frozen: List<&2, Sz>, tail: Sz}

# --- sizes ---

# 1 for an item from its record's first paragraph, else 0
def Packed.start(it: S.Item) -> U32:
  match it:
    case S.Item{_rec, from, _upto}:
      Bool.pick(U32, U32.is_eq(from, 1), 1, 0)

# how many records start among items
def Packed.starts(its: List<&2, S.Item>) -> U32:
  match its:
    case Nil{}:
      0
    case Con{it, rest}:
      U32.add(Packed.start(it), Packed.starts(rest))

# the later of two ts: string order is time order
def Packed.later(+one: String, +two: String) -> String:
  Bool.pick(String, String.is_ge(one, two), one, two)

# the latest ts among the records of items, at least floor
def Packed.last(its: List<&2, S.Item>, +floor: String) -> String:
  match its:
    case Nil{}:
      floor
    case Con{it, rest}:
      match it:
        case S.Item{rec, _from, _upto}:
          Packed.last(rest, Packed.later(E.Excerpt.ts(rec), floor))

# how many paragraphs items hold: as many as a shard of them has labels
# (laws/QuestionsRunWhileIngestWrites.bend, size_labels)
def Packed.paras(its: List<&2, S.Item>) -> Nat:
  match its:
    case Nil{}:
      0n
    case Con{it, rest}:
      Nat.add(List.length(&2, P.Para, S.Shard.item.paras(it)), Packed.paras(rest))

# a shard's size
def Packed.size(sh: S.Shard) -> Sz:
  match sh:
    case S.Shard{_n, +items, _sources, chars, _frozen}:
      Sz{chars, U32.from_nat(Packed.paras(items)), Packed.last(items, ""), Packed.starts(items)}

# whether a shard is frozen
def Packed.is_frozen(sh: S.Shard) -> Bool:
  match sh:
    case S.Shard{_n, _items, _sources, _chars, frozen}:
      frozen

# sz ahead of rest when keep
def Packed.keep(keep: Bool, sz: Sz, rest: List<&2, Sz>) -> List<&2, Sz>:
  match keep:
    case True{}:
      sz <> rest
    case False{}:
      rest

# the sizes of the frozen shards of ss, in order
def Packed.frozen(ss: List<&2, S.Shard>) -> List<&2, Sz>:
  match ss:
    case Nil{}:
      []
    case Con{+sh, rest}:
      Packed.keep(Packed.is_frozen(sh), Packed.size(sh), Packed.frozen(rest))

# the size of sh unless it is frozen, else what the rest gives
def Packed.open.if(frozen: Bool, sh: S.Shard, rest: Sz) -> Sz:
  match frozen:
    case True{}:
      rest
    case False{}:
      Packed.size(sh)

# the size of the tail among ss, its first shard that is not frozen; that of
# an empty shard when every one is
def Packed.open(ss: List<&2, S.Shard>) -> Sz:
  match ss:
    case Nil{}:
      Sz{0, 0, "", 0}
    case Con{+sh, rest}:
      Packed.open.if(Packed.is_frozen(sh), sh, Packed.open(rest))

# the set of a source whose frozen shards before ss have the sizes old: ss
# are the shards written after them, the tail last
def Packed.set(covered: U32, swap: U32, old: List<&2, Sz>, +ss: List<&2, S.Shard>) -> Held:
  Held{covered, swap, List.append(&2, Sz, old, Packed.frozen(ss)), Packed.open(ss)}

# the set of a source with no shards yet
def Packed.none() -> Held:
  Held{0, 0, [], Sz{0, 0, "", 0}}

# the set after the shards ss, the tail last, were written after the frozen
# ones of st, covering the batch covered
def Packed.next(st: Held, covered: U32, ss: List<&2, S.Shard>) -> Held:
  match st:
    case Held{_covered, swap, frozen, _tail}:
      Packed.set(covered, swap, frozen, ss)

# the set of a source the batch covered packed again from shard 1 into ss:
# it names that batch
def Packed.again(+covered: U32, ss: List<&2, S.Shard>) -> Held:
  Packed.set(covered, covered, [], ss)

# the set of a source that was st before an ingest was cut short, made of its
# files: the sizes szs of its frozen shards and its tail sh, which covers the
# batch covered
def Packed.mended(st: Held, covered: U32, szs: List<&2, Sz>, sh: S.Shard) -> Held:
  match st:
    case Held{_covered, swap, _frozen, _tail}:
      Packed.set(covered, swap, szs, [sh])

# the sizes of a set's frozen shards
def Packed.sizes(st: Held) -> List<&2, Sz>:
  match st:
    case Held{_covered, _swap, frozen, _tail}:
      frozen

# the batch that last packed a source again from shard 1, 0 when none did
# or its sizes file holds no set
def Packed.swap(got: Maybe<&2, Held>) -> U32:
  match got:
    case None{}:
      0
    case Some{Held{_covered, swap, _frozen, _tail}}:
      swap

# whether a source is still the one a question began with: its sizes file,
# read now, names the swap that did
def Packed.still(now: Maybe<&2, Held>, swap: U32) -> Bool:
  U32.is_eq(Packed.swap(now), swap)

# --- the sizes file ---

# a size as a JSON value: [chars, paras, last, recs]
def Packed.sz.json(sz: Sz) -> Value.Json:
  match sz:
    case Sz{chars, paras, last, recs}:
      Json.arr([Json.num(U32.show(chars)), Json.num(U32.show(paras)), Json.str(last),
        Json.num(U32.show(recs))])

# sizes as JSON values
def Packed.szs.json(szs: List<&2, Sz>) -> List<&2, Value.Json>:
  match szs:
    case Nil{}:
      []
    case Con{sz, rest}:
      Packed.sz.json(sz) <> Packed.szs.json(rest)

# a set as the text of a source's sizes file
def Packed.text(st: Held) -> String:
  match st:
    case Held{covered, swap, frozen, tail}:
      Json.print(Json.obj([("covered", Json.num(U32.show(covered))),
        ("swap", Json.num(U32.show(swap))), ("frozen", Json.arr(Packed.szs.json(frozen))),
        ("tail", Packed.sz.json(tail))])) ++ "\n"

# a size of its four values, or None when one is missing
def Packed.sz.all(
  chars: Maybe<&2, U32>,
  paras: Maybe<&2, U32>,
  last: Maybe<&2, String>,
  recs: Maybe<&2, U32>
) -> Maybe<&2, Sz>:
  match chars paras last recs:
    case Some{c} Some{p} Some{t} Some{r}:
      Some{Sz{c, p, t, r}}
    case _ _ _ _:
      None{}

# a size of JSON values, or None when they are not the four of one
def Packed.sz.of(js: List<&2, Value.Json>) -> Maybe<&2, Sz>:
  match js:
    case Con{chars, Con{paras, Con{last, Con{recs, Nil{}}}}}:
      Packed.sz.all(Json.as_u32(chars), Json.as_u32(paras), Json.as_str(last), Json.as_u32(recs))
    case _:
      None{}

# a size read from a JSON value, or None when it is no array of one
def Packed.sz.read(got: Maybe<&2, List<&2, Value.Json>>) -> Maybe<&2, Sz>:
  match got:
    case None{}:
      None{}
    case Some{js}:
      Packed.sz.of(js)

# a size ahead of more, or None when either is missing
def Packed.sz.cons(got: Maybe<&2, Sz>, more: Maybe<&2, List<&2, Sz>>) -> Maybe<&2, List<&2, Sz>>:
  match got more:
    case Some{sz} Some{szs}:
      Some{sz <> szs}
    case _ _:
      None{}

# the sizes among JSON values, or None when a value is none
def Packed.szs.of(js: List<&2, Value.Json>) -> Maybe<&2, List<&2, Sz>>:
  match js:
    case Nil{}:
      Some{[]}
    case Con{+item, rest}:
      Packed.sz.cons(Packed.sz.read(S.Shard.arr(item)), Packed.szs.of(rest))

# the sizes of a JSON array of them, or None when it is none
def Packed.szs.read(got: Maybe<&2, List<&2, Value.Json>>) -> Maybe<&2, List<&2, Sz>>:
  match got:
    case None{}:
      None{}
    case Some{js}:
      Packed.szs.of(js)

# a set of its four fields, or None when one is missing
def Packed.set.of(
  covered: Maybe<&2, U32>,
  swap: Maybe<&2, U32>,
  frozen: Maybe<&2, List<&2, Sz>>,
  tail: Maybe<&2, Sz>
) -> Maybe<&2, Held>:
  match covered swap frozen tail:
    case Some{c} Some{s} Some{f} Some{t}:
      Some{Held{c, s, f, t}}
    case _ _ _ _:
      None{}

# the set of a parsed sizes file, or None when it holds none
def Packed.read.of(got: Maybe<&2, Value.Json>) -> Maybe<&2, Held>:
  match got:
    case None{}:
      None{}
    case Some{+js}:
      Packed.set.of(Json.as_u32(Json.get(js, "covered")), Json.as_u32(Json.get(js, "swap")),
        Packed.szs.read(S.Shard.arr(Json.get(js, "frozen"))),
        Packed.sz.read(S.Shard.arr(Json.get(js, "tail"))))

# the set a sizes file's text holds, or None when it holds none: a source
# written before its sizes file said what its tail is has an array there
def Packed.read(text: String) -> Maybe<&2, Held>:
  Packed.read.of(Json.parse(text))

# the sizes of a parsed array of them, none when it is none
def Packed.old.of(got: Maybe<&2, Value.Json>) -> List<&2, Sz>:
  match got:
    case None{}:
      []
    case Some{+js}:
      Maybe.default(&2, List<&2, Sz>, Packed.szs.read(S.Shard.arr(js)), [])

# the sizes in a file written before a source's sizes file held its set: an
# array of them, none when the text is no such array
def Packed.old(text: String) -> List<&2, Sz>:
  Packed.old.of(Json.parse(text))

# --- a shard by its number ---

# whether a shard is the one numbered num
def Packed.is(sh: S.Shard, num: U32) -> Bool:
  match sh:
    case S.Shard{n, _items, _sources, _chars, _frozen}:
      U32.is_eq(n, num)

# what was read to find the shard numbered num of a source: the text of its
# tail.json, "" when the shard was frozen as the reading began, and, read
# after it, that of the file of its number, "" when there is none
type Texts is Data:
  Texts{num: U32, tail: String, file: String}

# the shard of a tail.json's parsed text, or None
def Packed.tail.of(got: Maybe<&2, Value.Json>) -> Maybe<&2, S.Shard>:
  match got:
    case None{}:
      None{}
    case Some{js}:
      S.Shard.of_value(Json.get(js, "shard"))

# the tail sh when hit, else the shard file is the text of
def Packed.found.if(hit: Bool, sh: S.Shard, file: String) -> Maybe<&2, S.Shard>:
  match hit:
    case True{}:
      Some{sh}
    case False{}:
      S.Shard.of_json(file)

# the shard numbered num: the tail when it has that number, else the one
# file, that number's, is the text of
def Packed.found.or(tail: Maybe<&2, S.Shard>, num: U32, file: String) -> Maybe<&2, S.Shard>:
  match tail:
    case None{}:
      S.Shard.of_json(file)
    case Some{+sh}:
      Packed.found.if(Packed.is(sh, num), sh, file)

# the shard in the texts read to find it, or None
def Packed.found(ts: Texts) -> Maybe<&2, S.Shard>:
  match ts:
    case Texts{num, tail, file}:
      Packed.found.or(Packed.tail.of(Json.parse(tail)), num, file)

# the shard in each of the texts, in order
def Packed.each(tss: List<&2, Texts>) -> List<&2, Maybe<&2, S.Shard>>:
  match tss:
    case Nil{}:
      []
    case Con{ts, rest}:
      Packed.found(ts) <> Packed.each(rest)

# half of a number, rounded up
def Packed.half(num: Nat) -> Nat:
  U32.to_nat(U32.shr(U32.inc(U32.from_nat(num))))

# Packed.each, the texts cut in two cuts times and the halves read side by
# side: `a b = f(x) g(y)` hands the two calls to two of the runtime's threads
# (laws/ShardsAreReadSideBySide.bend)
def Packed.fork(cuts: Nat, +tss: List<&2, Texts>) -> List<&2, Maybe<&2, S.Shard>>:
  match cuts:
    case 0n:
      Packed.each(tss)
    case 1n++less:
      +half = Packed.half(List.length(&2, Texts, tss))
      a b = Packed.fork(less, List.take(&2, Texts, tss, half)) Packed.fork(less, List.drop(&2, Texts, tss, half))
      List.append(&2, Maybe<&2, S.Shard>, a, b)

# --- a source packed again ---

# whether two paragraphs are the same
def Packed.same.para(one: P.Para, two: P.Para) -> Bool:
  match one two:
    case P.Para{an, as, ae, at} P.Para{bn, bs, be, bt}:
      Bool.and(U32.is_eq(an, bn), Bool.and(U32.is_eq(as, bs), Bool.and(U32.is_eq(ae, be), String.eq(at, bt))))

# whether two lists of paragraphs are the same
def Packed.same.paras(ones: List<&2, P.Para>, twos: List<&2, P.Para>) -> Bool:
  match ones twos:
    case Nil{} Nil{}:
      True{}
    case Con{one, rest} Con{two, more}:
      Bool.and(Packed.same.para(one, two), Packed.same.paras(rest, more))
    case _ _:
      False{}

# whether two records are the same in every field
def Packed.same.rec(one: R.Record, two: R.Record) -> Bool:
  match one two:
    case R.Record{a1, a2, a3, a4, a5, a6, a7, a8} R.Record{b1, b2, b3, b4, b5, b6, b7, b8}:
      Bool.and(String.eq(a1, b1), Bool.and(String.eq(a2, b2), Bool.and(String.eq(a3, b3), Bool.and(String.eq(a4, b4),
        Bool.and(String.eq(a5, b5), Bool.and(String.eq(a6, b6),
        Bool.and(Packed.same.paras(a7, b7), String.eq(a8, b8))))))))

# whether two items are the same
def Packed.same.item(one: S.Item, two: S.Item) -> Bool:
  match one two:
    case S.Item{ar, af, au} S.Item{br, bf, bu}:
      Bool.and(U32.is_eq(af, bf), Bool.and(U32.is_eq(au, bu), Packed.same.rec(ar, br)))

# whether two lists of items are the same
def Packed.same.items(ones: List<&2, S.Item>, twos: List<&2, S.Item>) -> Bool:
  match ones twos:
    case Nil{} Nil{}:
      True{}
    case Con{one, rest} Con{two, more}:
      Bool.and(Packed.same.item(one, two), Packed.same.items(rest, more))
    case _ _:
      False{}

# whether two lists of texts are the same
def Packed.same.texts(ones: List<&2, String>, twos: List<&2, String>) -> Bool:
  match ones twos:
    case Nil{} Nil{}:
      True{}
    case Con{one, rest} Con{two, more}:
      Bool.and(String.eq(one, two), Packed.same.texts(rest, more))
    case _ _:
      False{}

# whether two shards are frozen and the same
def Packed.same(one: S.Shard, two: S.Shard) -> Bool:
  match one two:
    case S.Shard{an, ai, as, ac, True{}} S.Shard{bn, bi, bs, bc, True{}}:
      Bool.and(U32.is_eq(an, bn), Bool.and(U32.is_eq(ac, bc), Bool.and(Packed.same.texts(as, bs),
        Packed.same.items(ai, bi))))
    case _ _:
      False{}

# where a shard of a source packed again comes from: the file the source has
# for the number, or its own, saved
type Put is Data:
  Link{num: U32}
  Save{sh: S.Shard}

# the number of a shard
def Packed.num(sh: S.Shard) -> U32:
  match sh:
    case S.Shard{n, _items, _sources, _chars, _frozen}:
      n

# a shard linked when same, else saved
def Packed.put(same: Bool, sh: S.Shard) -> Put:
  match same:
    case True{}:
      Link{Packed.num(sh)}
    case False{}:
      Save{sh}

# where each of the shards news of a source packed again comes from, olds
# being those it had: a frozen one that is as it was is not written again
def Packed.puts(olds: List<&2, S.Shard>, news: List<&2, S.Shard>) -> List<&2, Put>:
  match olds news:
    case Con{old, rest} Con{+new, more}:
      Packed.put(Packed.same(old, new), new) <> Packed.puts(rest, more)
    case Nil{} Con{new, more}:
      Save{new} <> Packed.puts([], more)
    case _ Nil{}:
      []

# Packed.puts, both lists cut in two cuts times and the halves compared side
# by side, as Packed.fork reads
def Packed.puts.fork(cuts: Nat, +olds: List<&2, S.Shard>, +news: List<&2, S.Shard>) -> List<&2, Put>:
  match cuts:
    case 0n:
      Packed.puts(olds, news)
    case 1n++less:
      +half = Packed.half(List.length(&2, S.Shard, news))
      +ones = List.drop(&2, S.Shard, olds, half)
      +twos = List.drop(&2, S.Shard, news, half)
      +o = List.take(&2, S.Shard, olds, half)
      +n = List.take(&2, S.Shard, news, half)
      a b = Packed.puts.fork(less, o, n) Packed.puts.fork(less, ones, twos)
      List.append(&2, Put, a, b)

# the numbers of the shards that are linked
def Packed.links(ps: List<&2, Put>) -> List<&2, U32>:
  match ps:
    case Nil{}:
      []
    case Con{Link{num}, rest}:
      num <> Packed.links(rest)
    case Con{Save{_sh}, rest}:
      Packed.links(rest)

# the shards that are saved
def Packed.saves(ps: List<&2, Put>) -> List<&2, S.Shard>:
  match ps:
    case Nil{}:
      []
    case Con{Link{_num}, rest}:
      Packed.saves(rest)
    case Con{Save{sh}, rest}:
      sh <> Packed.saves(rest)

# --- shards of the source a question began with ---

# a shard that was read of a source whose swap was swap when the question
# began, None unless now, its set after the question's last shard was read,
# still names that (laws/QuestionsRunWhileIngestWrites.bend, kept_read)
def Packed.kept(got: Maybe<&2, S.Shard>, swap: U32, now: Maybe<&2, Held>) -> Maybe<&2, S.Shard>:
  Bool.pick(Maybe<&2, S.Shard>, Packed.still(now, swap), got, None{})

# --- the log's batches still to pack ---

# what a read of shards does when left batches of the log are above the
# mark, the last batch every source is caught up with: goes on over what is
# packed, knowing how many are left, or, when nothing is packed and
# something is logged, is refused with why
def Packed.ready(+chars: U32, mark: U32, +left: U32) -> Result<&2, &2, String, U32>:
  Bool.pick(Result<&2, &2, String, U32>, Bool.and(U32.is_eq(mark, 0), U32.is_ne(left, 0)),
    Fail{String.concat(["nothing is packed into ", U32.show(chars), "-character shards yet, and the log holds ",
      U32.show(left), Bool.pick(String, U32.is_eq(left, 1), " batch", " batches"), "; run episteme ingest"])},
    Done{left})

# the line a read ends with when left batches are not packed yet, "" when
# none is
def Packed.left(+left: U32) -> String:
  Bool.pick(String, U32.is_eq(left, 0), "",
    Bool.pick(String, U32.is_eq(left, 1),
      "1 log batch is not packed yet, and what it holds may be missing here: an ingest is packing it, or run episteme ingest",
      String.concat([U32.show(left),
        " log batches are not packed yet, and what they hold may be missing here: ",
        "an ingest is packing them, or run episteme ingest"])))
