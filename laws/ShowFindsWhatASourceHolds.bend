# `episteme show <id>` finds a record that a source holds, whichever that is:
# an id that was removed from one source and is still in another is shown, not
# said to be none.
#
# Records of two sources may have one id: what a source gives is compared with
# its own records alone, and changed or removed there alone
# (laws/RecordsInputChanges.bend). `ask` reads each source's shards, so it
# prints the id for as long as any source holds it. The log's last record with
# the id is then not the last word on it: a removal ends it in the source it
# is of, and in no other.
#
# `show` prints the last of the records with the id that are current in their
# sources (`Live.anywhere`). It is the current record of its source
# (`held_by_its_source`); only when no source holds the id is there none
# (`held_by_none`); and what was logged before it has no say, nor could any
# record after it have been taken (`later_wins`). The source is said in the
# line above the record (laws/ExcerptsRenderAsText.bend).
#
# An id `<source>@<key>` names a source (`Live.source`,
# laws/ShowReadsOneSource.bend) and means that one's record: when that source
# holds the id its current record is printed, whatever other sources wrote
# later (`named_wins`), and else the one any id gets (`else_anywhere`).
# `Live.meant` is the two together.
#
# How it is found: the last record with the id is, in all but a few cases,
# no removal and of the source the id names, if it names one, and is then the
# one (`Ids.sure`): its line alone is read (laws/ShowFindsAnyId.bend). Else
# each batch that was asked for it is read whole, one line in memory at a
# time, for all the records with the id (`Ids.more`), and the one is taken from
# those. An id no batch has is not looked for twice (`Ids.again`). That gives
# what a pass over the whole log would (`finds_what_is_held`), whatever an
# ingest that was cut off left of the notes; and without them (covered 0, no
# notes) as well.
#
# While the notes are behind the shards (`Ids.behind`), as when they are lost,
# an id that names a source is looked for in that one's shards first, and what
# is found there is the same (`shards_say_the_same`).
#
# Trusted, not proved: src/store.bend reads the batches in the order they are
# listed, and main.bend goes to the shards only when the notes are behind.
# `tests/smoke.sh` shows ids that were removed from one source of two.
# also rests on: laws/ShowFindsAnyId.bend, laws/ShowReadsOneSource.bend,
# laws/InputIsComparedByNotes.bend and laws/LiveKeepsLastVersion.bend
import Base
import ../src/para.bend as P
import ../src/record.bend as R
import ../src/shard.bend as S
import ../src/live.bend as L
import ../src/ids.bend as I
import ./ShowFindsAnyId.bend as F
import ./InputIsComparedByNotes.bend as D1
import ./defs/CurrentRecords.bend as D2

# the records of xs with the id, in order
def having(+id: String, xs: List<&2, R.Record>) -> List<&2, R.Record>:
  match xs:
    case Nil{}:
      []
    case Con{+x, rest}:
      I.Ids.more(id, Some{x}, having(id, rest))

# the records with the id among a batch's lines gone through one after the
# other, ahead of kept, the last first
def gone_through(+id: String, ls: List<&2, F.Line>, kept: List<&2, R.Record>) -> List<&2, R.Record>:
  match ls:
    case Nil{}:
      kept
    case Con{F.Line{_off, rec}, rest}:
      gone_through(id, rest, I.Ids.more(id, Some{rec}, kept))

# all the records with the id in the batches asked, in log order
def versions(asks: List<&2, I.Asked>, +id: String, +log: List<&2, F.Batch>) -> List<&2, R.Record>:
  match asks:
    case Nil{}:
      []
    case Con{I.Asked{num, _ask}, rest}:
      List.append(&2, R.Record, versions(rest, id, log),
        List.reverse(&2, R.Record, gone_through(id, F.lines(num, log), [])))

# what `show` prints when the batches asks are asked for the id: what the last
# record says is current, unless it is of another source than the id names,
# else what all its records say
def held(+asks: List<&2, I.Asked>, +id: String, +log: List<&2, F.Batch>) -> Maybe<&2, R.Record>:
  F.either(R.Record, I.Ids.sure(L.Live.source(id), D1.asked(asks, id, log)),
    L.Live.meant(L.Live.source(id), id, versions(I.Ids.again(D1.asked(asks, id, log), asks), id, log)))

# what `show` prints for an id by what is known of it, the log's last batch
# being top
def shown(+id: String, +top: Nat, known: I.Known, +log: List<&2, F.Batch>) -> Maybe<&2, R.Record>:
  match known:
    case I.Known{covered, notes}:
      held(I.Ids.asks(top, covered, I.Ids.places(I.Ids.key(id), notes)), id, log)

# --- the laws ---

# LAW: whichever batches were noted, as long as those up to covered were, the
# record found is the one meant by the id among all the log has with it
law finds_what_is_held:
  for +id: String
  for +top: Nat
  for +covered: U32
  for +news: List<&2, U32>
  for +olds: List<&2, U32>
  for +log: List<&2, F.Batch>
  for hn: F.numbered(log, log)
  for hb: F.begun_all(log)
  for ht: D1.counted(log, top)
  for hm: F.marked(log, covered, List.append(&2, U32, news, olds))
  {shown(id, top, I.Ids.with(covered, F.loose(news, log), Some{F.shelf(I.Ids.shelf(I.Ids.key(id)), olds, log)}), log)
    == L.Live.meant(L.Live.source(id), id, having(id, F.flat(log))) : Maybe<&2, R.Record>}

# LAW: which is the current record of the source the id names, when that has
# one, whatever other sources have
law named_wins:
  for +id: String
  for +src: String
  for +xs: List<&2, R.Record>
  for +rec: R.Record
  for e: {L.Live.find(id, S.Shard.only(src, xs)) == Some{rec} : Maybe<&2, R.Record>}
  {L.Live.meant(Some{src}, id, having(id, xs)) == Some{rec} : Maybe<&2, R.Record>}

# LAW: and else the last that any source holds
law else_anywhere:
  for +id: String
  for +src: String
  for +xs: List<&2, R.Record>
  for e: {L.Live.find(id, S.Shard.only(src, xs)) == None{} : Maybe<&2, R.Record>}
  {L.Live.meant(Some{src}, id, having(id, xs)) == L.Live.anywhere(having(id, xs)) : Maybe<&2, R.Record>}

# LAW: a record found in the shards of the source the id names, olds being the
# records packed, and among those with the id waiting of batches not packed yet,
# is that one
law shards_say_the_same:
  for +cap: U32
  for +id: String
  for +src: String
  for +bs: List<&2, List<&2, R.Record>>
  for +olds: List<&2, R.Record>
  for +waiting: List<&2, R.Record>
  for +rec: R.Record
  for hc: D2.counted_all(bs)
  for hf: D2.filled_all(bs)
  for hx: {S.Shard.only(src, olds) == D2.flat(bs) : List<&2, R.Record>}
  for e: {L.Live.latest(id, S.Shard.only(src, having(id, waiting)),
      L.Live.held(S.Shard.pack(cap, 1, D2.after(bs, [])))) == Some{rec} : Maybe<&2, R.Record>}
  {L.Live.meant(Some{src}, id, having(id, List.append(&2, R.Record, olds, waiting))) == Some{rec}
    : Maybe<&2, R.Record>}

# LAW: the record is the current one of its source
law held_by_its_source:
  for +id: String
  for +xs: List<&2, R.Record>
  for +rec: R.Record
  for e: {L.Live.anywhere(having(id, xs)) == Some{rec} : Maybe<&2, R.Record>}
  {L.Live.find(id, S.Shard.only(S.Shard.src(rec), xs)) == Some{rec} : Maybe<&2, R.Record>}

# LAW: when there is none, no source has a current record with the id
law held_by_none:
  for +id: String
  for +src: String
  for +xs: List<&2, R.Record>
  for e: {L.Live.anywhere(having(id, xs)) == None{} : Maybe<&2, R.Record>}
  {L.Live.find(id, S.Shard.only(src, xs)) == None{} : Maybe<&2, R.Record>}

# LAW: what the log's end gives is what the log gives, whatever comes before
law later_wins:
  for +id: String
  for +xs: List<&2, R.Record>
  for +ys: List<&2, R.Record>
  for +rec: R.Record
  for e: {L.Live.anywhere(having(id, ys)) == Some{rec} : Maybe<&2, R.Record>}
  {L.Live.anywhere(having(id, List.append(&2, R.Record, xs, ys))) == Some{rec} : Maybe<&2, R.Record>}

# a record with the id "m" of a source
def said(src: String, text: String, ptr: String) -> R.Record:
  R.Record{"m", "2026-10-30T12:00:00.000Z", src, "ann", "", "", [P.Para{1, 0, 5, text}], ptr}

# LAW: an example: removed from the source that had it last, from both, and
# back in one
law removed_example:
  for u: Unit
  {[L.Live.anywhere([said("a", "one", ""), said("b", "two", ""), said("b", "(removed)", "removed")]),
      L.Live.anywhere([said("a", "one", ""), said("b", "two", ""), said("b", "(removed)", "removed"),
        said("a", "(removed)", "removed")]),
      L.Live.anywhere([said("a", "one", ""), said("b", "two", ""), said("a", "(removed)", "removed"),
        said("a", "three", "")])]
    == [Some{said("a", "one", "")}, None{}, Some{said("a", "three", "")}] : List<&2, Maybe<&2, R.Record>>}
