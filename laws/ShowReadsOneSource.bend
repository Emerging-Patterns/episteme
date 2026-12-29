# `episteme show` finds a record in its source's shards alone and gives what
# the source's records in the log give: the current one with the id, none when
# there is none or it was removed.
#
# An id `<source>@<key>` whose key holds no "@" names its source
# (`Live.source`, `source_named`); the books, git and intent connectors
# make every id so, and the claude and Honcho connectors make ids with no
# "@", which name none. That an id `<source>@<key>` is a record of that
# source is trusted, on main.bend: every connector's is, and a caller of
# `episteme ingest records` names ids so. For an id that names a source with a
# directory of shards of the configured size `show` reads that one directory
# and takes the first record with the id among the records its shards hold
# (`Live.pick` over `Live.held`).
# Those shards are `Shard.pack(cap, 1, m)`, `m` the source's current records
# after the batches `bs` of its records the log holds, each batch applied to
# what the ones before it left (`after(bs, [])`,
# laws/SourceShardsHoldCurrentRecords.bend), and that pick is
# `Live.find(id, xs)`, `xs` the records of those batches in log order
# (`flat(bs)`): what a pass over the log gives (`show_shards`), for records
# with fewer than 2^32 paragraphs that each have one. So a changed record
# keeping its place in the shards changes nothing `show` prints. While the
# shards miss the log's last batches, as while an ingest runs, `show` reads
# those batches too, one line in memory at a time for the source's records
# with the id, and what they say of it is the last word on it
# (`Live.latest`, `show_waiting`). Every other id, and one its source does not
# hold, is looked up where an ingest noted its lines
# (laws/ShowFindsAnyId.bend, laws/ShowFindsWhatASourceHolds.bend).
# also rests on: laws/LiveKeepsLastVersion.bend,
# laws/ChangedRecordKeepsItsPlace.bend and laws/ShardsGiveBackRecords.bend
import Base
import ../src/record.bend as R
import ../src/shard.bend as S
import ../src/live.bend as L
import ./defs/CurrentRecords.bend as D1
import ./defs/Specification.bend as D2

# True when no code point of str is "@"
def noat(str: String) -> Bool:
  match str:
    case SNil{}:
      True{}
    case SCon{chr, rest}:
      Bool.and(Bool.not(Char.is_eq(chr, '@')), noat(rest))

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
