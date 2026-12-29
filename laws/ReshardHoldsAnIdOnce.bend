# `episteme ingest --reshard` packs one record an id into a source's shards,
# its current one, whatever the log says.
#
# Between ingests that is so because of what they append: a record that
# changes comes after a removal of its id in the same batch, so its source is
# packed again, and any other record is new to its source
# (laws/SourceShardsHoldCurrentRecords.bend). A record that comes again
# without a removal, as when an ingest did not find it by the notes
# (laws/InputIsComparedByNotes.bend) or a log was written by hand, is put
# after the others by the ingest that appends it: the shards hold the id
# twice, and `ask` may print what it said before. A run that packs the log
# from its first batch does not go by that. It keeps two numbers of every
# record it packed, made of its source and its id (`Seen.parts`), and packs a
# source again also when those of one of a batch's records were there, or two
# of them have the same (`Seen.redo`). So after any batches the source's
# shards are those of its current records (`any_log_packs_right`), of which no
# two have one id (`an_id_once`), and the one with an id is the last the log
# has, none when that is a removal (laws/ShowReadsOneSource.bend).
#
# Two ids that share both numbers have a source packed again that need not
# be, to the same shards. The numbers stay in memory, not the records: the log
# is read one batch at a time as before.
#
# Trusted, not proved: src/ingest.bend begins with nothing seen when the
# shards are caught up with a log none of which is in them, and then goes
# through each batch as `packed` does here, extending a source's tail or
# packing it again (`Seen.redo`). A reshard that was cut short goes on, in the
# next ingest, without knowing what was packed before it: it is to be run
# again.
#
# Why it is trusted: `tests/smoke.sh` appends a record a second time without
# a removal, finds it in the shards twice, and once after a reshard.
# also rests on: laws/SourceShardsHoldCurrentRecords.bend
import Base
import ../src/record.bend as R
import ../src/shard.bend as S
import ../src/live.bend as L
import ../src/seen.bend as Sn
import ./defs/CurrentRecords.bend as D1
import ./defs/FrozenShards.bend as D3
import ./defs/Specification.bend as D2

# the records of a source in a log's batches, each split by source
def mine(+src: String, log: List<&2, List<&2, S.Part>>) -> List<&2, List<&2, R.Record>>:
  match log:
    case Nil{}:
      []
    case Con{ps, rest}:
      S.Shard.part(src, ps) <> mine(src, rest)

# the shards ss of a source after its records ys of a batch: packed again, or
# their tail extended
def put(again: Bool, +cap: U32, +ss: List<&2, S.Shard>, ys: List<&2, R.Record>) -> List<&2, S.Shard>:
  match again:
    case True{}:
      L.Live.repack(cap, ss, ys)
    case False{}:
      List.append(&2, S.Shard, D3.frozen(ss),
        S.Shard.extend(cap, D2.final(ss, S.Shard{1, [], [], 0, False{}}), ys))

# the shards ss of a source after a log's batches, seen being what was packed
# before them
def packed(
  log: List<&2, List<&2, S.Part>>,
  +cap: U32,
  +src: String,
  +seen: Sn.Seen,
  ss: List<&2, S.Shard>
) -> List<&2, S.Shard>:
  match log:
    case Nil{}:
      ss
    case Con{+ps, rest}:
      +ys = S.Shard.part(src, ps)
      packed(rest, cap, src, Sn.Seen.parts(ps, seen), put(Sn.Seen.redo(Some{seen}, src, ys), cap, ss, ys))

# LAW: whatever the log says, the shards of a source packed from its first
# batch on are those of the source's current records
law any_log_packs_right:
  for +cap: U32
  for +src: String
  for +log: List<&2, List<&2, S.Part>>
  for hc: D1.counted_all(mine(src, log))
  for hf: D1.filled_all(mine(src, log))
  {packed(log, cap, src, Sn.Seen.none(), S.Shard.pack(cap, 1, []))
    == S.Shard.pack(cap, 1, D1.after(mine(src, log), [])) : List<&2, S.Shard>}

# LAW: no two of which have one id
law an_id_once:
  for +src: String
  for +log: List<&2, List<&2, S.Part>>
  {D1.distinct(D1.after(mine(src, log), [])) == True{} : Bool}

# LAW: when it is not known what was packed before, a removal alone has a
# source packed again
law unknown_goes_by_removals:
  for src: String
  for +recs: List<&2, R.Record>
  {Sn.Seen.redo(None{}, src, recs) == L.Live.marked(recs) : Bool}
