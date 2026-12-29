# episteme/src/seen: which records a run that packs the log from its first
# batch has packed so far. A source's shards hold one record an id because a
# record that comes again comes after a removal of its id in the same batch,
# and its source is then packed again (src/live.bend). A log may hold one that
# came again without. A run that packs all of the log keeps two numbers made
# of each record's source and id, split by the low bits of one, and packs a
# source again too when those of a record of its batch were there
# (`Seen.redo`, laws/ReshardHoldsAnIdOnce.bend). Two ids that share both have
# the source packed again for nothing, to the same shards: with one number of
# 32 bits that is eight in 200,000 records, and a source may be large. Pure:
# no IO.
import Base
import ./record.bend as R
import ./shard.bend as S
import ./live.bend as L
import ./ids.bend as I

# what is kept of a record or a source: two numbers, made of its text in two
# ways
type Num is Data:
  Num{key: U32, more: U32}

# the numbers seen, split in two by a bit of the first, each part by the next
# bit, down to the few that end in the same bits
type Seen is Data:
  Few{nums: List<&2, Num>}
  Fork{even: Seen, odd: Seen}

# how many bits the numbers are split by
def Seen.deep() -> Nat:
  16n

# nothing seen yet
def Seen.none() -> Seen:
  Few{[]}

# the second number of a text, from acc on
def Seen.more(text: String, acc: U32) -> U32:
  match text:
    case SNil{}:
      acc
    case SCon{chr, rest}:
      Seen.more(rest, U32.add(Char.to_u32(chr), U32.mul(31, acc)))

# the numbers of a text that goes on from one whose numbers are from
def Seen.text(from: Num, +text: String) -> Num:
  match from:
    case Num{key, more}:
      Num{I.Ids.key.go(text, key), Seen.more(text, more)}

# the numbers of a source
def Seen.source(src: String) -> Num:
  Seen.text(Num{2166136261, 7}, src)

# the numbers of a source's record, from being the source's
def Seen.num(from: Num, rec: R.Record) -> Num:
  Seen.text(from, L.Live.id(rec))

# whether two are the same
def Seen.is(one: Num, num: Num) -> Bool:
  match one num:
    case Num{ka, ma} Num{kb, mb}:
      Bool.and(U32.is_eq(ka, kb), U32.is_eq(ma, mb))

# whether num is one of nums
def Seen.among(+num: Num, nums: List<&2, Num>) -> Bool:
  match nums:
    case Nil{}:
      False{}
    case Con{one, rest}:
      Bool.or(Seen.is(one, num), Seen.among(num, rest))

# the bits numbers are split by
def Seen.bits(num: Num) -> U32:
  match num:
    case Num{key, _more}:
      key

# the part for one value of a bit
def Seen.part(seen: Seen, odd: Bool) -> Seen:
  match seen odd:
    case Few{nums} _:
      Few{nums}
    case Fork{_even, part} True{}:
      part
    case Fork{part, _odd} False{}:
      part

# the numbers whose part for the bit's value is part, and the others
def Seen.join(odd: Bool, part: Seen, other: Seen) -> Seen:
  match odd:
    case True{}:
      Fork{other, part}
    case False{}:
      Fork{part, other}

# the numbers of a part that is split no further
def Seen.few(seen: Seen) -> List<&2, Num>:
  match seen:
    case Few{nums}:
      nums
    case Fork{_even, _odd}:
      []

# num put among the numbers that end in the same bits, bits being those of it
# not looked at yet
def Seen.put(deep: Nat, +bits: U32, num: Num, +seen: Seen) -> Seen:
  match deep:
    case 0n:
      Few{num <> Seen.few(seen)}
    case 1n+less:
      +odd = L.Live.odd(bits)
      Seen.join(odd, Seen.put(less, U32.shr(bits), num, Seen.part(seen, odd)), Seen.part(seen, Bool.not(odd)))

# the numbers among which one with these bits is
def Seen.near(deep: Nat, +bits: U32, seen: Seen) -> List<&2, Num>:
  match deep:
    case 0n:
      Seen.few(seen)
    case 1n+less:
      Seen.near(less, U32.shr(bits), Seen.part(seen, L.Live.odd(bits)))

# one more record's numbers seen
def Seen.add(+num: Num, seen: Seen) -> Seen:
  Seen.put(Seen.deep(), Seen.bits(num), num, seen)

# whether a record's numbers were seen
def Seen.has(+num: Num, seen: Seen) -> Bool:
  Seen.among(num, Seen.near(Seen.deep(), Seen.bits(num), seen))

# the records of a source seen
def Seen.recs(recs: List<&2, R.Record>, +from: Num, seen: Seen) -> Seen:
  match recs:
    case Nil{}:
      seen
    case Con{rec, rest}:
      Seen.recs(rest, from, Seen.add(Seen.num(from, rec), seen))

# the records of a batch seen, split by source
def Seen.parts(ps: List<&2, S.Part>, seen: Seen) -> Seen:
  match ps:
    case Nil{}:
      seen
    case Con{S.Part{src, recs}, rest}:
      Seen.parts(rest, Seen.recs(recs, Seen.source(src), seen))

# the records of a batch seen too, when it is known which were
def Seen.with(seen: Maybe<&2, Seen>, ps: List<&2, S.Part>) -> Maybe<&2, Seen>:
  match seen:
    case None{}:
      None{}
    case Some{all}:
      Some{Seen.parts(ps, all)}

# whether one of a source's records was seen, or comes twice
def Seen.again(recs: List<&2, R.Record>, +from: Num, +seen: Seen) -> Bool:
  match recs:
    case Nil{}:
      False{}
    case Con{rec, rest}:
      +num = Seen.num(from, rec)
      Bool.or(Seen.has(num, seen), Seen.again(rest, from, Seen.add(num, seen)))

# whether a source is packed again for its records of a batch: when they hold
# a removal, and, when it is known which were packed before, when one of them
# was or comes twice
def Seen.redo(seen: Maybe<&2, Seen>, src: String, +recs: List<&2, R.Record>) -> Bool:
  match seen:
    case None{}:
      L.Live.marked(recs)
    case Some{all}:
      Bool.or(L.Live.marked(recs), Seen.again(recs, Seen.source(src), all))
