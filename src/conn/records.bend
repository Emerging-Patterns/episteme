# episteme/src/conn/records: the records input. A caller gives records as
# JSON lines, each one record as the log stores it (src/intake.bend), and
# episteme stores them, keeping each id's last version. IO: the trusted
# shell around Intake.plan.
#
# Trusted, not proved: `episteme ingest records <file> [--complete]` reads
# the whole file (`-` is standard input, read as /dev/stdin; a file it cannot
# read stops the run with exit 1; the text is its bytes',
# laws/InputBytesDecodeAsOneText.bend) and reads each non-empty line with
# `Intake.lines`; when a line is no record it stops with exit 1 naming the
# line's number, before it appends anything. Without `--complete` it then
# reads what ingests noted of the input's ids, of all its sources at once
# (`Store.known`). For each source the records name, in the order they first
# come (`Intake.sources`), it takes that source's records, the last of each id
# (`Intake.last`), and what is current with their ids: the records the notes
# find in the log, one line read for an id that was noted and nothing for a
# new one (`Store.lasts`, `Intake.known`, laws/InputIsComparedByNotes.bend).
# When an id's last record is another source's, when the notes are lost or do
# not cover the whole log, when they name a thousand lines or more
# (`Ids.enough`), with `--complete`, and when none of the sources has shards
# (`Store.packed`), as in a first import, it reads every shard of the source of
# the configured size instead (none when it has none) and their records
# (`Live.held`, its current records:
# laws/SourceShardsHoldCurrentRecords.bend). It appends
# `Intake.plan(complete, held, records)` with one `Ingest.run` whose cursor is
# empty, so the next source is read after this one is packed. When the plan
# has no record it appends nothing. It prints `<source>: <n> records`. No
# cursor is needed: what is current is read from the store. `main.bend` has
# the shards and the notes caught up with the log before a run
# (`Ingest.caught`), and the store's lock is held until it ends. The batches a
# run writes itself are not looked at: each is of one source, and no source
# comes twice. Their notes are written once, after the last source
# (`Ingest.caught` again); the next run writes those of a run cut off before.
#
# Why it is trusted: It reads a file, the notes, the log and the shards, which
# no law reaches; what a run appends is laws/RecordsInputChanges.bend, by the
# notes as by the shards. `tests/smoke.sh`
# checks a first run, a run with nothing new appending nothing, a new, a
# changed and a removed record (`show` gives only the current version and
# exits 1 for the removed one), a refused line, two sources in one run, and
# that runs leave the same store by the notes as by the shards.
import Base
import ../record.bend as R
import ../shard.bend as S
import ../live.bend as L
import ../intake.bend as I
import ../ids.bend as Ids
import ../store.bend as St
import ../ingest.bend as In

# the path to read: standard input for "-"
def Records.path(+arg: String) -> String:
  Bool.pick(String, String.eq(arg, "-"), "/dev/stdin", arg)

# the records of the lines, or stop naming the first that is none
def Records.parsed(res: Result<&2, &2, U32, List<&2, R.Record>>, +path: String) -> IO(List<&2, R.Record>):
  match res:
    case Fail{num}:
      St.Store.die(List<&2, R.Record>, path ++ ": line " ++ U32.show(num)
        ++ " is no record: it needs the strings id, ts (YYYY-MM-DDTHH:MM:SS.mmmZ) and source "
        ++ "(at most 255 bytes, each of % / . counted as three, and no NUL), "
        ++ "paras or text with a paragraph, and no ptr removed")
    case Done{recs}:
      IO.pure(List<&2, R.Record>, recs)

# the ids of records, in order
def Records.ids(xs: List<&2, R.Record>) -> List<&2, String>:
  match xs:
    case Nil{}:
      []
    case Con{x, rest}:
      L.Live.id(x) <> Records.ids(rest)

# the current records a source's input is compared with, and the source's
# shards when they were read for them
type Against is Data:  # noqa: L001 IO shell type: no law can import this module (foreign effects)
  Against{held: List<&2, R.Record>, had: Maybe<&2, In.Had>}

# all the current records of a source, from its shards
def Records.whole(cap: U32, +src: String) -> IO(Against):
  do IO<Against>:
    dir : String <- St.Store.src(cap, src)
    +ss : List<&2, S.Shard> <- St.Store.held(dir)
    return Against{L.Live.held(ss), Some{In.Had{src, ss}}}

# the current records found, or else all of the source's
def Records.found(got: Maybe<&2, List<&2, R.Record>>, cap: U32, src: String) -> IO(Against):
  match got:
    case Some{recs}:
      IO.pure(Against, Against{recs, None{}})
    case None{}:
      Records.whole(cap, src)

# the current records a source's input xs is compared with: those of its ids,
# where the log's notes say, else all of the source's
def Records.against(known: Maybe<&2, Ids.Known>, cap: U32, +src: String, xs: List<&2, R.Record>) -> IO(Against):
  match known:
    case None{}:
      Records.whole(cap, src)
    case Some{Ids.Known{covered, notes}}:
      do IO<Against>:
        lasts : List<&2, Maybe<&2, R.Record>> <- St.Store.lasts(Records.ids(xs), covered, notes)
        Records.found(I.Intake.known(src, lasts), cap, src)

# append the plan of a source's records xs against its current ones
def Records.append(complete: Bool, src: String, xs: List<&2, R.Record>, against: Against) -> IO(Unit):
  match against:
    case Against{held, had}:
      do IO<Unit>:
        n : U32 <- In.Ingest.run(had, "records", I.Intake.plan(complete, held, xs), "")
        IO.print(src ++ ": " ++ U32.show(n) ++ " records")

# append one source's plan against its current records
def Records.source(
  known: Maybe<&2, Ids.Known>,
  cap: U32,
  complete: Bool,
  +src: String,
  recs: List<&2, R.Record>
) -> IO(Unit):
  do IO<Unit>:
    +xs : List<&2, R.Record> = I.Intake.last(I.Intake.of_source(src, recs))
    against : Against <- Records.against(known, cap, src, xs)
    Records.append(complete, src, xs, against)

# append each source's plan, in order
def Records.sources(
  srcs: List<&2, String>,
  +known: Maybe<&2, Ids.Known>,
  +cap: U32,
  +complete: Bool,
  +recs: List<&2, R.Record>
) -> IO(Unit):
  match srcs:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{+src, rest}:
      do IO<Unit>:
        Records.source(known, cap, complete, src, recs)
        Records.sources(rest, known, cap, complete, recs)

# whether one of the sources has shards, or found is already True
def Records.any(srcs: List<&2, String>, +cap: U32, found: Bool) -> IO(Bool):
  match srcs found:
    case _ True{}:
      IO.pure(Bool, True{})
    case Nil{} False{}:
      IO.pure(Bool, False{})
    case Con{src, rest} False{}:
      do IO<Bool>:
        packed : Bool <- St.Store.packed(cap, src)
        Records.any(rest, cap, packed)

# what the log's notes tell of the ids of the input, or None when they will
# not do or are not asked: whole, the shards are read whatever they tell
def Records.known(whole: Bool, recs: List<&2, R.Record>) -> IO(Maybe<&2, Ids.Known>):
  match whole:
    case True{}:
      IO.pure(Maybe<&2, Ids.Known>, None{})
    case False{}:
      do IO<Maybe<&2, Ids.Known>>:
        +known : Ids.Known <- St.Store.known(Ids.Ids.keys(recs))
        left : U32 <- St.Store.left(Ids.Ids.covered(known))
        return Ids.Ids.enough(known, left)

# store the records of the input at arg; with complete, each source they
# name is exactly what they hold
def Records.run(+arg: String, +complete: Bool) -> IO(Unit):
  do IO<Unit>:
    +path : String = Records.path(arg)
    text : String <- St.Store.input(path)
    +recs : List<&2, R.Record> <- Records.parsed(I.Intake.lines(String.lines(text), 1), path)
    cfg : St.Config <- St.Store.config()
    +cap : U32 <- St.Store.cap(cfg)
    +srcs : List<&2, String> = I.Intake.sources(recs, [])
    any : Bool <- Records.any(srcs, cap, False{})
    known : Maybe<&2, Ids.Known> <- Records.known(Bool.or(complete, Bool.not(any)), recs)
    Records.sources(srcs, known, cap, complete, recs)
    In.Ingest.caught(False{})
