# A source's shards give for an id what the source's records in the log give:
# the current one with the id, none when there is none or it was removed. While
# the notes of where ids are are lost, or behind the shards, `episteme show`
# finds the record of an id that names its source there, and reads neither the
# log nor another source.
#
# With notes of every batch the shards hold `show` reads one line of the log
# for any id (laws/ShowFindsAnyId.bend), and no shard (`noted_reads_no_shard`).
# Without them (`lost_notes_are_behind`) it would go through the log from its
# end, and it does so for an id that names no source. For one that names a
# source it need not: what the shards give is the same
# (`shards_say_the_same` in laws/ShowFindsWhatASourceHolds.bend). The next
# ingest writes lost notes again (laws/LostNotesAreWrittenAgain.bend).
#
# An id `<source>@<key>` whose key holds no "@" names its source
# (`Live.source`, `source_named`); the books, git and intent connectors
# make every id so, and the claude and Honcho connectors make ids with no
# "@", which name none. That an id `<source>@<key>` is a record of that
# source is trusted, on main.bend: every connector's is, and a caller of
# `episteme ingest records` names ids so. `show` then reads the directory of
# that source's shards of the configured size and takes the first record with
# the id among the records its shards hold (`Live.pick` over `Live.held`).
# Those shards are `Shard.pack(cap, 1, m)`, `m` the source's current records
# after the batches `bs` of its records the log holds, each batch applied to
# what the ones before it left (`after(bs, [])`,
# laws/SourceShardsHoldCurrentRecords.bend), and that pick is
# `Live.find(id, xs)`, `xs` the records of those batches in log order
# (`flat(bs)`): what a pass over the log gives (`show_shards`), for records
# with fewer than 2^32 paragraphs that each have one. So a changed record
# keeping its place in the shards changes nothing `show` prints. While the
# shards miss the log's last batches, as while an ingest runs, `show` reads
# those batches too, and what they say of the id is the last word on it
# (`Live.latest`, `show_waiting`). An id its source does not hold is looked
# for in the log all the same. An ingest that compares its input with the
# shards rests on this too (laws/InputIsComparedByNotes.bend).
# also rests on: laws/LiveKeepsLastVersion.bend,
# laws/ChangedRecordKeepsItsPlace.bend and laws/ShardsGiveBackRecords.bend
import Base
import ../src/record.bend as R
import ../src/shard.bend as S
import ../src/live.bend as L
import ../src/ids.bend as I
import ./defs/CurrentRecords.bend as D1
import ./defs/Specification.bend as D2

# True when no code point of str is "@"
def noat(str: String) -> Bool:
  match str:
    case SNil{}:
      True{}
    case SCon{chr, rest}:
      Bool.and(Bool.not(Char.is_eq(chr, '@')), noat(rest))

# the notes of each id cover the log up to mark
def noted(knowns: List<&2, I.Known>, +mark: U32) -> Type:
  match knowns:
    case Nil{}:
      Unit
    case Con{I.Known{covered, _notes}, rest}:
      Pair({U32.is_lt(covered, mark) == False{} : Bool}, noted(rest, mark))

# LAW: no shard is read when the notes cover the batches that are packed
law noted_reads_no_shard:
  for knowns: List<&2, I.Known>
  for +mark: U32
  for h: noted(knowns, mark)
  {I.Ids.behind(knowns, mark) == False{} : Bool}

# LAW: notes of which an id's shelf is lost are behind any shard, whatever
# else they say
law lost_notes_are_behind:
  for covered: U32
  for notes: List<&2, I.Note>
  for others: List<&2, I.Known>
  for +mark: U32
  for h: {U32.is_lt(0, mark) == True{} : Bool}
  {I.Ids.behind(I.Ids.with(covered, notes, None{}) <> others, mark) == True{} : Bool}

# LAW: an id <source>@<key> whose key holds no "@" names its source
law source_named:
  for +src: String
  for +key: String
  for h: {noat(key) == True{} : Bool}
  {L.Live.source(String.append(src, SCon{'@', key})) == Some{src} : Maybe<&2, String>}

# LAW: the record with the id among those the source's shards hold after
# the batches bs is the current record the batches' records give in log
# order, or none
law show_shards:
  for +cap: U32
  for +id: String
  for +bs: List<&2, List<&2, R.Record>>
  for hc: D1.counted_all(bs)
  for hf: D1.filled_all(bs)
  {L.Live.pick(id, L.Live.held(S.Shard.pack(cap, 1, D1.after(bs, []))))
    == L.Live.find(id, D1.flat(bs)) : Maybe<&2, R.Record>}

# LAW: with the records waiting of batches logged after bs and not packed
# yet, the record found is the current one the whole log gives, or none
law show_waiting:
  for +cap: U32
  for +id: String
  for +bs: List<&2, List<&2, R.Record>>
  for +waiting: List<&2, R.Record>
  for hc: D1.counted_all(bs)
  for hf: D1.filled_all(bs)
  {L.Live.latest(id, waiting, L.Live.held(S.Shard.pack(cap, 1, D1.after(bs, []))))
    == L.Live.find(id, List.append(&2, R.Record, D1.flat(bs), waiting)) : Maybe<&2, R.Record>}
