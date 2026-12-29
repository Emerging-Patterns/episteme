# episteme/src/ingest: append a connector's records to the log and keep
# the shards of the configured size caught up with it, one source's shards
# apart from another's. IO: the trusted shell around Record.fitting,
# Shard.parts and Shard.extend.
#
# Trusted, not proved: Only `episteme ingest` writes the log or the shards.
# Every ingest (`records`, `--reshard` or none) first takes the
# lock `<home>/lock`, made with `mkdir` without `-p`, so it fails when the
# lock exists: then the run refuses with exit 75 (`Store.busy`, EX_TEMPFAIL,
# so a caller can tell it from a failure, which exits 1, and try again) and
# `<home>/lock exists: another ingest is running; if none is, remove it by
# hand` on stderr, and leaves the lock alone. A lock that is not there and
# can't be made, as on a full disk, stops the run with the reason and exit 1
# (laws/OnlyWhatIsThereIsTaken.bend). It holds the lock to its end and removes it then, and
# on a failure too: `Store.die` and `Store.exit`, which every failure of the
# IO shell exits through, remove it in an ingest run and in no other run; a
# process killed outright leaves it, to be removed by hand. Holding the lock,
# `episteme ingest --reshard` runs `Ingest.reshard`, and every other ingest
# runs `Ingest.sync(cap)` for the configured size, then its records input
# (none for a bare `episteme ingest`). `Ingest.sync(cap)` catches the shards of one
# size up with the log: when the highest batch `k` is above the mark, it takes
# the batches above the mark one at a time, in log order, so one batch is in
# memory and never the whole log: it reads the batch, splits it with
# `Shard.parts`, and, for each source of its parts, reads the source's tail
# and its `covered` batch (the empty shard 1 and 0 when there is none),
# writes its `sizes` when an ingest cut short left it behind the tail
# (`Store.mend`) and,
# when the batch is above `covered`, takes `ys = Shard.part(s, parts)`, which
# is `Shard.only(s, batch)` (laws/SourceSplitIsOnePass.bend): when no record
# of `ys` is a removal (`Live.marked`) it writes `Shard.extend(cap, tail, ys)`
# with `Store.put_shards`; when one is, it reads every shard of `s`
# (`Store.held`, or as the run has them: `Records.source` reads them to
# compare its input with, and holds the lock since) and puts
# `Live.repack(cap, shards, ys)` in their place with `Store.swap_shards`, which
# writes those that changed; either way with `covered` the batch. A sync from
# the first batch on knows what it has packed (`Seen.parts`) and packs `s` again
# too when a record of `ys` was there without being removed (`Seen.redo`,
# laws/ReshardHoldsAnIdOnce.bend). Then it writes
# the mark, the batch's number, last, before it reads the next, and after
# the last removes `repack/<chars>/`. Extending a
# tail batch by batch gives the shards one extension of all of them gives
# (laws/ExtendResumesPack.bend). A crash leaves each
# source's tail and `covered` written together and the mark at or below every
# source's progress, so the next sync packs what is missing and never a batch
# twice. It runs when an ingest starts and in `Ingest.run` and
# `Ingest.reshard`, so a crash between a batch and its shards, a crash between
# a source's shards and the mark, or a size last used before other batches
# were written is packed by the next ingest. Reads never sync, and go on
# while the log is ahead of the shards: `episteme sources`, `ask` and `eval`
# read what is packed and say how many batches are not
# (`Packed.left`), and stop with exit 1 only when nothing is packed at the
# shard size and the log has a batch (`Packed.ready`,
# laws/QuestionsRunWhileIngestWrites.bend). A lost tail is not
# repacked: packing on from an empty tail would drop the source's records and
# write over its frozen shard 1, so sync stops
# with `<dir> has no tail.json; run episteme ingest --reshard`.
# When its shards are caught up, and again when it is done with all its
# sources, an ingest notes where in the log the lines of the batches not noted
# yet are (`Ingest.caught`, `Store.ids.catch`, src/ids.bend), so that `show`
# finds an id that names no source: the first ingest of a store that has no
# notes goes through its whole log once, one line in memory at a time, and
# says so. An ingest cut short before that leaves them to the next. So the
# notes are written once however many sources a run has: each writing waits
# for the disk.
# `Ingest.run(conn, xs, c)` syncs (a no-op after the sync the ingest began
# with), reports on stderr each record of `xs` that `Record.fits` rejects, and
# when `Record.fitting(xs)` is not empty appends it as one batch with cursor
# `c`, packs that batch the same way and moves the mark to it; when it is
# empty it writes nothing. It leaves the batch for its caller to note. It
# answers how many records it appended. `Ingest.reshard` (`episteme ingest
# --reshard`) removes `shards/<chars>/covered.json`, then `shards/<chars>/`
# and `repack/<chars>/`, for the configured size, and `ids/noted`, and syncs
# from batch 0, so a reshard stopped half way leaves no mark and packs again
# from batch 1; other sizes are left alone. It mends shards that hold an id
# twice. It answers how many shards it wrote, counting the `.json` files of
# the source directories without reading them.
#
# A source's shards are then the pack of its current records, a changed
# record where its earlier version was
# (laws/SourceShardsHoldCurrentRecords.bend,
# laws/ChangedRecordKeepsItsPlace.bend), on one condition this shell
# trusts: when a batch holds no removal of a source, its records of that
# source are their own current records and have ids no earlier record of the
# source has. `episteme ingest records` puts a removal of an id ahead of
# every record that changes one (laws/RecordsInputChanges.bend); every other
# connector gives each record an id new to its source, which
# `tests/smoke.sh` checks as "no id twice in the log", and appends no
# removal, so for them `Live.of` is the identity.
#
# Why it is trusted: It is IO sequencing: no law can state what happens after
# an effect. Every decision it acts on is laws/IngestKeepsRecordsThatFit.bend,
# laws/ExtendResumesPack.bend, laws/SourceShardsHoldCurrentRecords.bend and
# `Shard.pack`
# (laws/ShardsCoverEveryParagraph.bend, laws/RecordsSplitOnlyWhenTooBig.bend,
# laws/FrozenShardsFitCap.bend, laws/ShardSourcesSorted.bend,
# laws/FreezingIsStable.bend and laws/OnlyTheLastShardIsOpen.bend). The lock
# is `mkdir`'s, which fails when the directory exists. `tests/smoke.sh` checks
# the source directories and the mark after a first ingest, a run with nothing
# new (no batch, no file written), a lost cursor cache, a crash between a
# batch and its shards (`ask` and `sources` refuse naming `episteme ingest`
# and write nothing, then a bare `episteme ingest` packs it), a source new in
# a batch, a crash between a source's shards and the mark, a lost tail
# (refused by a read and by an ingest's sync with frozen shard 1 untouched,
# then mended by a reshard), a size that missed two batches, a crash in the
# middle of a run followed by a run over another corpus, a second ingest
# refused with exit 75 while the lock exists (the lock left in place, nothing
# written), the lock removed after an ingest that failed, and records given
# as JSON lines changed and removed, their source packed again; each ends with no id twice in
# the log, shards byte for byte as a reshard writes them, and every shard
# holding the one source its directory names.
import Base
import ./record.bend as R
import ./shard.bend as S
import ./packed.bend as K
import ./store.bend as St
import ./live.bend as L
import ./seen.bend as Sn

# report one record when it does not fit
def Ingest.skip(fits: Bool, rec: R.Record) -> IO(Unit):
  match fits:
    case True{}:
      IO.pure(Unit, Unit{})
    case False{}:
      match rec:
        case R.Record{id, _ts, _source, _author, _thread, _parent, _paras, _ptr}:
          IO.print_err("episteme: skipped " ++ id
            ++ ": an empty id, ts or source, a header longer than PARA_MAX, or a source whose "
            ++ "directory name is over 255 bytes or holds a NUL")

# report, on stderr, each record ingest will not append or pack because it
# does not fit (R.Record.fits)
def Ingest.skipped(recs: List<&2, R.Record>) -> IO(Unit):
  match recs:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{+rec, rest}:
      do IO<Unit>:
        Ingest.skip(R.Record.fits(rec), rec)
        Ingest.skipped(rest)

# the tail on disk and the last batch packed into it, or the empty shard
# 1 and batch 0 when the source has no shards of this size
def Ingest.start(got: Maybe<&2, St.Tail>) -> St.Tail:
  match got:
    case Some{t}:
      t
    case None{}:
      St.Tail{S.Shard{1, [], [], 0, False{}}, 0}

# a log batch's number and its records split by source (Shard.parts)
type Split is Data:  # noqa: L001 IO shell type: no law can import this module (foreign effects)
  Split{num: U32, parts: List<&2, S.Part>}

# each batch's records split by source, in one pass a batch
def Ingest.splits(bs: List<&2, St.Numbered>) -> List<&2, Split>:
  match bs:
    case Nil{}:
      []
    case Con{b, rest}:
      match b:
        case St.Numbered{num, recs}:
          Split{num, S.Shard.parts(recs)} <> Ingest.splits(rest)

# the sources of parts put among the sorted distinct sources ys
def Ingest.keys.parts(ps: List<&2, S.Part>, ys: List<&2, String>) -> List<&2, String>:
  match ps:
    case Nil{}:
      ys
    case Con{p, rest}:
      match p:
        case S.Part{src, _recs}:
          Ingest.keys.parts(rest, S.Shard.insert(ys, src))

# the sorted distinct sources of the split batches ss
def Ingest.keys(ss: List<&2, Split>, ys: List<&2, String>) -> List<&2, String>:
  match ss:
    case Nil{}:
      ys
    case Con{sp, rest}:
      match sp:
        case Split{_num, parts}:
          Ingest.keys(rest, Ingest.keys.parts(parts, ys))

# src's records of the split batches ss numbered above covered, in log
# order: Shard.only(src, ...) of each, by laws/SourceSplitIsOnePass.bend
def Ingest.mine(ss: List<&2, Split>, +covered: U32, +src: String) -> List<&2, R.Record>:
  match ss:
    case Nil{}:
      []
    case Con{sp, rest}:
      match sp:
        case Split{num, parts}:
          List.append(&2, R.Record,
            Bool.pick(List<&2, R.Record>, U32.is_gt(num, covered), S.Shard.part(src, parts), []),
            Ingest.mine(rest, covered, src))

# the last of the split batches ss holding a record of src, or last
def Ingest.upto(ss: List<&2, Split>, +src: String, +last: U32) -> U32:
  match ss:
    case Nil{}:
      last
    case Con{sp, rest}:
      match sp:
        case Split{num, parts}:
          Ingest.upto(rest, src,
            Bool.pick(U32, Bool.not(List.is_empty(&2, R.Record, S.Shard.part(src, parts))), num, last))

# extend src's tail with its records recs and write the shards after the
# set set, covering batch last, the last batch holding one of them; none
# writes nothing
def Ingest.put(
  +recs: List<&2, R.Record>,
  tail: S.Shard,
  set: K.Held,
  +cap: U32,
  +src: String,
  last: U32
) -> IO(Unit):
  match recs:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{_rec, _rest}:
      do IO<Unit>:
        dir : String <- St.Store.src(cap, src)
        St.Store.put_shards(dir, set, S.Shard.extend(cap, tail, recs), last)

# the shards of a source as a run has read them
type Had is Data:  # noqa: L001 IO shell type: no law can import this module (foreign effects)
  Had{src: String, ss: List<&2, S.Shard>}

# the shards ss when hit, else those the source directory dir holds
def Ingest.had.if(hit: Bool, ss: List<&2, S.Shard>, dir: String) -> IO(List<&2, S.Shard>):
  match hit:
    case True{}:
      IO.pure(List<&2, S.Shard>, ss)
    case False{}:
      St.Store.held(dir)

# the shards of the source src, whose directory is dir: those the run has
# read when they are its, else read now
def Ingest.shards(had: Maybe<&2, Had>, src: String, dir: String) -> IO(List<&2, S.Shard>):
  match had:
    case None{}:
      St.Store.held(dir)
    case Some{Had{one, ss}}:
      Ingest.had.if(String.eq(one, src), ss, dir)

# src's shards packed again from shard 1 after records recs that hold a
# removal (Live.repack over the shards src's directory holds, none when
# it has none), covering batch last
def Ingest.repack(
  had: Maybe<&2, Had>,
  +cap: U32,
  +src: String,
  recs: List<&2, R.Record>,
  last: U32
) -> IO(Unit):
  do IO<Unit>:
    +dir : String <- St.Store.src(cap, src)
    +ss : List<&2, S.Shard> <- Ingest.shards(had, src, dir)
    St.Store.swap_shards(cap, src, ss, L.Live.repack(cap, ss, recs), last)

# src's shards after its records recs: packed again when one of them
# is a removal, else extended from the tail
def Ingest.put.if(
  marked: Bool,
  had: Maybe<&2, Had>,
  +recs: List<&2, R.Record>,
  tail: S.Shard,
  set: K.Held,
  +cap: U32,
  +src: String,
  last: U32
) -> IO(Unit):
  match marked:
    case True{}:
      Ingest.repack(had, cap, src, recs, last)
    case False{}:
      Ingest.put(recs, tail, set, cap, src, last)

# src's shards caught up from its tail: packing goes on with its records
# of the batches above the last its tail covers, or starts again from
# shard 1 when one of them is a removal, or was packed before (Seen.redo)
def Ingest.source.at(
  found: St.Tail,
  set: K.Held,
  had: Maybe<&2, Had>,
  seen: Maybe<&2, Sn.Seen>,
  +cap: U32,
  +src: String,
  +bs: List<&2, Split>
) -> IO(Unit):
  match found:
    case St.Tail{tail, +covered}:
      +recs = Ingest.mine(bs, covered, src)
      Ingest.put.if(Sn.Seen.redo(seen, src, recs), had, recs, tail, set, cap, src, Ingest.upto(bs, src, covered))

# the set of the shards a source has, its sizes file mended when an ingest
# was cut short before it wrote that; the empty one when it has no shards
def Ingest.set(got: Maybe<&2, St.Tail>, +cap: U32, +src: String) -> IO(K.Held):
  match got:
    case None{}:
      IO.pure(K.Held, K.Packed.none())
    case Some{t}:
      do IO<K.Held>:
        +dir : String <- St.Store.src(cap, src)
        St.Store.mend(dir, t)

# each source of srcs caught up with the split batches bs
def Ingest.sources(
  srcs: List<&2, String>,
  +had: Maybe<&2, Had>,
  +seen: Maybe<&2, Sn.Seen>,
  +cap: U32,
  +bs: List<&2, Split>
) -> IO(Unit):
  match srcs:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{+src, rest}:
      do IO<Unit>:
        +got : Maybe<&2, St.Tail> <- St.Store.tail(cap, src)
        set : K.Held <- Ingest.set(got, cap, src)
        Ingest.source.at(Ingest.start(got), set, had, seen, cap, src, bs)
        Ingest.sources(rest, had, seen, cap, bs)

# pack the batches bs, the log's batches above the mark, the last of them
# top: each batch is split by source in one pass, and every source with a
# record in them is caught up from its own tail,
# whose covered becomes the last batch holding one of its records, then
# the mark moves to top, written last
def Ingest.pack(
  had: Maybe<&2, Had>,
  seen: Maybe<&2, Sn.Seen>,
  +cap: U32,
  +ss: List<&2, Split>,
  +top: U32
) -> IO(Unit):
  do IO<Unit>:
    Ingest.sources(Ingest.keys(ss, []), had, seen, cap, ss)
    St.Store.mark.put(cap, top)

# the records of split batches seen too, when it is known which were
def Ingest.seen(ss: List<&2, Split>, seen: Maybe<&2, Sn.Seen>) -> Maybe<&2, Sn.Seen>:
  match ss:
    case Nil{}:
      seen
    case Con{Split{_num, parts}, rest}:
      Ingest.seen(rest, Sn.Seen.with(seen, parts))

# nothing seen yet when packing begins with the log's first batch, else not
# known
def Ingest.unseen(mark: U32) -> Maybe<&2, Sn.Seen>:
  Bool.pick(Maybe<&2, Sn.Seen>, U32.is_eq(mark, 0), Some{Sn.Seen.none()}, None{})

# pack left log batches from the one numbered num on, one at a time, in log
# order: each is read, packed and the mark moved to it before the next is
# read, so one batch at a time is in memory, never the log; a record an
# earlier version appended that Record.fits refuses now is reported and
# passed over
def Ingest.batches(left: Nat, +num: U32, +cap: U32, +seen: Maybe<&2, Sn.Seen>) -> IO(Unit):
  match left:
    case 0n:
      IO.pure(Unit, Unit{})
    case 1n+rest:
      do IO<Unit>:
        path : String <- St.Store.batch.path(num)
        b : St.Batch <- St.Store.batch.file(path)
        +recs : List<&2, R.Record> = St.Store.batch.recs(b)
        Ingest.skipped(recs)
        +ss : List<&2, Split> = Ingest.splits([St.Numbered{num, R.Record.fitting(recs)}])
        Ingest.pack(None{}, seen, cap, ss, num)
        Ingest.batches(rest, U32.inc(num), cap, Ingest.seen(ss, seen))

# the shards caught up with the left batches above the mark, when there are
# any; what an ingest cut short left of a swap is done with then, and goes
def Ingest.sync.if(behind: Bool, +cap: U32, +mark: U32, +left: U32) -> IO(Unit):
  match behind:
    case False{}:
      IO.pure(Unit, Unit{})
    case True{}:
      do IO<Unit>:
        Ingest.batches(U32.to_nat(left), U32.inc(mark), cap, Ingest.unseen(mark))
        swaps : String <- St.Store.path("repack/" ++ U32.show(cap))
        St.Store.remove(swaps)
        IO.print_err("episteme: packed log batches " ++ U32.show(U32.inc(mark))
          ++ " to " ++ U32.show(U32.add(mark, left)) ++ " into the " ++ U32.show(cap) ++ "-character shards")

# catch the shards of one size up with the log: each source's shards go on
# from its tail with its records of every log batch above the mark, one
# batch at a time; answers the number of the log's last batch
def Ingest.sync(+cap: U32) -> IO(U32):
  do IO<U32>:
    +mark : U32 <- St.Store.mark(cap)
    +left : U32 <- St.Store.left(mark)
    +top : U32 = U32.add(mark, left)
    Ingest.sync.if(U32.is_gt(left, 0), cap, mark, left)
    return top

# catch the shards of the configured size up with the log, and the notes of
# where the ids of its batches are; say: tell of the batches not noted yet
def Ingest.caught(say: Bool) -> IO(Unit):
  do IO<Unit>:
    cfg : St.Config <- St.Store.config()
    +cap : U32 <- St.Store.cap(cfg)
    top : U32 <- Ingest.sync(cap)
    St.Store.ids.catch(top, say)

# append the records as the batch numbered num with the connector's cursor,
# pack them after their sources' tails and write the shards; none appends
# and writes nothing
def Ingest.write(
  had: Maybe<&2, Had>,
  +fresh: List<&2, R.Record>,
  +num: U32,
  +cap: U32,
  +conn: String,
  cursor: String
) -> IO(U32):
  match fresh:
    case Nil{}:
      IO.pure(U32, 0)
    case Con{_rec, _rest}:
      do IO<U32>:
        St.Store.append(num, conn, cursor, fresh)
        Ingest.pack(had, None{}, cap, Ingest.splits([St.Numbered{num, fresh}]), num)
        return U32.from_nat(List.length(&2, R.Record, fresh))

# ingest a connector's records: the shards catch up with the log, then
# the records that fit are appended as one batch whose header holds the
# connector's cursor, and packed after their sources' tails; had are the
# shards of a source when the run has just read them, so that a source packed
# again is not read twice. Answers how many
def Ingest.run(had: Maybe<&2, Had>, +conn: String, +recs: List<&2, R.Record>, cursor: String) -> IO(U32):
  do IO<U32>:
    cfg : St.Config <- St.Store.config()
    +cap : U32 <- St.Store.cap(cfg)
    top : U32 <- Ingest.sync(cap)
    Ingest.skipped(recs)
    Ingest.write(had, R.Record.fitting(recs), U32.inc(top), cap, conn, cursor)

# pack the whole log again, from shard 1 of each source, into the shards
# of the configured size; other sizes are left alone. The mark goes first,
# so a reshard stopped half way packs again from batch 1. Answers how
# many shards
def Ingest.reshard() -> IO(U32):
  do IO<U32>:
    cfg : St.Config <- St.Store.config()
    +cap : U32 <- St.Store.cap(cfg)
    +dir : String <- St.Store.dir(cap)
    +swaps : String <- St.Store.path("repack/" ++ U32.show(cap))
    St.Store.remove(dir ++ "/covered.json")
    St.Store.remove(dir)
    St.Store.remove(swaps)
    St.Store.ids.remove()
    Ingest.caught(True{})
    St.Store.count(cap)
