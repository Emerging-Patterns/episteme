# `episteme ingest records` without `--complete` reads none of a source's
# shards to learn what its input changes: it looks the input's ids up where
# ingests noted them, and appends just what it would append against all of the
# source's current records.
#
# What a run appends for a source depends on the current record of each id the
# input has (laws/RecordsInputChanges.bend), which the source's shards hold
# (laws/ShowReadsOneSource.bend), and so does the log: it is the last record
# with the id there, unless that is a removal. An ingest noted where that is
# (laws/ShowFindsAnyId.bend). A run takes the numbers of its ids (`Ids.keys`)
# and goes through the shelves they are on, each once (`Ids.homes`), one in
# memory at a time, and keeps of each the notes with one of those numbers
# (`Ids.sift`): the same as reading all its notes and leaving out the others
# (`sift_reads`), and a shelf without its last line tells nothing
# (`sift_needs_the_end`), so that the run reads the source's shards
# (`lost_shelf_tells_nothing`). Then it reads, for each id, the one line of a
# batch that is asked of it, the last batch first, until one has the id;
# `show` goes through the same list (`asks_reach_the_log`). An id without a
# note is new, and nothing is read for it.
#
# Of the records found so, those that are the source's and no removals are
# its current records with the input's ids (`Intake.known`). When one is of
# another source, as when a record moved, this source may hold an earlier one
# still: then nothing is known, and the run reads its shards. Whenever
# something is known, the run appends what it would against the shards
# (`same_as_the_shards`), whatever an ingest that was cut off left of the
# notes, and whichever other ids share a number with the input's.
#
# Trusted, not proved: src/conn/records.bend and src/store.bend go through the
# shelves and the batches in the order the lists here give, and read the
# source's shards when notes are lost, do not cover the whole log or name
# more than a thousand lines (`Ids.enough`), and with `--complete`. Notes of
# batches the log does not have are of another log: they are given up and
# written again (`within_example`).
#
# Notes that are wrong all the same, as in files changed by hand: a record is
# left out only when a line of the log with its id was read and says the same,
# word for word, so the log lacks none (`left_out_is_logged`). A place that is
# wrong costs time. A note that is missing does harm: the record is taken as
# new and appended without a removal, and the shards hold it twice, or beside
# what it was before, until it is removed: a change replaces both, and
# `--reshard` packs its last version alone
# (laws/ReshardHoldsAnIdOnce.bend). When it is the note of a change, the
# record may be taken as it was before, and one that says that again is left
# out. Notes changed by hand, or of another log, are to be removed (`ids/`)
# before the next ingest.
#
# Why it is trusted: it reads files, which no law reaches. `tests/smoke.sh`
# feeds a source the same records, changed ones, a removed one, one of another
# source and new ones, with its notes and with a shelf lost, and compares the
# stores, which are the same. What is assumed here: that the
# log's batches are numbered from 1 and each noted once at least, that a
# batch's lines begin each at a byte of its own, and that the source's shards
# are those of its records in log order.
# also rests on: laws/ShowFindsAnyId.bend, laws/ShowReadsOneSource.bend and
# laws/RecordsInputChanges.bend
import Base
import ../src/record.bend as R
import ../src/shard.bend as S
import ../src/live.bend as L
import ../src/ids.bend as I
import ../src/intake.bend as N
import ./defs/CurrentRecords.bend as D1
import ./ShowFindsAnyId.bend as F

# --- the notes of an input's ids ---

# True when one of the lines is "end", the last of a file of notes
def ended(lines: List<&2, String>) -> Bool:
  match lines:
    case Nil{}:
      False{}
    case Con{line, rest}:
      Bool.or(String.eq(line, "end"), ended(rest))

# what a run keeps of some shelves, after the batches numbered olds were put
# on them
def sifted(
  shelves: List<&2, U32>,
  +keys: List<&2, U32>,
  +olds: List<&2, U32>,
  +log: List<&2, F.Batch>
) -> Maybe<&2, List<&2, I.Note>>:
  match shelves:
    case Nil{}:
      Some{[]}
    case Con{+at, rest}:
      I.Ids.join(Some{I.Ids.sift.notes(F.shelf(at, olds, log), I.Ids.shelved(at, keys))},
        sifted(rest, keys, olds, log))

# what a run knows of the numbers keys: the notes on no shelf, of the batches
# news, and those on the shelves
def known(
  +keys: List<&2, U32>,
  covered: U32,
  news: List<&2, U32>,
  +olds: List<&2, U32>,
  +log: List<&2, F.Batch>
) -> I.Known:
  I.Ids.with(covered, I.Ids.sift.notes(F.loose(news, log), keys), sifted(I.Ids.homes(keys), keys, olds, log))

# --- the log ---

# the batches are those numbered from top down to 1
def counted(bs: List<&2, F.Batch>, top: Nat) -> Type:
  match bs top:
    case Nil{} 0n:
      Unit
    case Con{F.Batch{num, _ls}, rest} 1n+less:
      +low = less
      Pair({num == U32.from_nat(1n+low) : U32}, counted(rest, low))
    case _ _:
      Empty

# every batch is one of those noted, none after the last
def noted(bs: List<&2, F.Batch>, +covered: U32, +nums: List<&2, U32>) -> Type:
  match bs:
    case Nil{}:
      Unit
    case Con{F.Batch{+num, _ls}, rest}:
      Pair({U32.is_gt(num, covered) == False{} : Bool},
        Pair({F.among(num, nums) == True{} : Bool}, noted(rest, covered, nums)))

# --- what is read of it ---

# the last record with the id in the batches asked, or none
def asked(asks: List<&2, I.Asked>, +id: String, +log: List<&2, F.Batch>) -> Maybe<&2, R.Record>:
  match asks:
    case Nil{}:
      None{}
    case Con{I.Asked{+num, ask}, rest}:
      F.either(R.Record, F.found(ask, id, F.lines(num, log)), asked(rest, id, log))

# the last record the log has of the id of each record of xs, if any
def lasts(
  xs: List<&2, R.Record>,
  +top: Nat,
  +covered: U32,
  +notes: List<&2, I.Note>,
  +log: List<&2, F.Batch>
) -> List<&2, Maybe<&2, R.Record>>:
  match xs:
    case Nil{}:
      []
    case Con{x, rest}:
      +id = L.Live.id(x)
      asked(I.Ids.lines(top, covered, I.Ids.places(I.Ids.key(id), notes)), id, log)
        <> lasts(rest, top, covered, notes, log)

# the source's current records with the ids of xs, or none when that is not
# known
def current(
  src: String,
  xs: List<&2, R.Record>,
  top: Nat,
  got: I.Known,
  log: List<&2, F.Batch>
) -> Maybe<&2, List<&2, R.Record>>:
  match got:
    case I.Known{covered, notes}:
      N.Intake.known(src, lasts(xs, top, covered, notes, log))

# what a source is given of an input: the last of each id
def given(src: String, input: List<&2, R.Record>) -> List<&2, R.Record>:
  N.Intake.last(N.Intake.of_source(src, input))

# True when one of the records xs is rec word for word
def logged(+rec: R.Record, xs: List<&2, R.Record>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{x, rest}:
      Bool.or(N.Intake.same(x, rec), logged(rec, rest))

# --- the laws ---

# LAW: of a file of notes those with the numbers are kept, and none lost
law sift_reads:
  for +text: String
  for +keys: List<&2, U32>
  for +ns: List<&2, I.Note>
  for e: {I.Ids.read(text) == Some{ns} : Maybe<&2, List<&2, I.Note>>}
  {I.Ids.sift(text, keys) == Some{I.Ids.sift.notes(ns, keys)} : Maybe<&2, List<&2, I.Note>>}

# LAW: a file without its last line tells nothing, whatever the numbers
law sift_needs_the_end:
  for +text: String
  for +keys: List<&2, U32>
  for e: {ended(String.lines(text)) == False{} : Bool}
  {I.Ids.sift(text, keys) == None{} : Maybe<&2, List<&2, I.Note>>}

# LAW: when a shelf is lost, before others or after them, no batch is taken as
# noted, and nothing is known while the log has any, left of them
law lost_shelf_tells_nothing:
  for +covered: U32
  for +notes: List<&2, I.Note>
  for +shelf: Maybe<&2, List<&2, I.Note>>
  for +left: U32
  for e: {U32.is_eq(left, 0) == False{} : Bool}
  {[I.Ids.enough(I.Ids.with(covered, notes, I.Ids.join(None{}, shelf)), left),
      I.Ids.enough(I.Ids.with(covered, notes, I.Ids.join(shelf, None{})), left)]
    == [None{}, None{}] : List<&2, Maybe<&2, I.Known>>}

# LAW: the batches listed as asked give what going through every batch gives,
# whatever the notes say
law asks_reach_the_log:
  for +id: String
  for +top: Nat
  for +covered: U32
  for +ps: List<&2, I.Place>
  for +log: List<&2, F.Batch>
  for hn: F.numbered(log, log)
  for ht: counted(log, top)
  {I.Ids.now(asked(I.Ids.asks(top, covered, ps), id, log)) == F.find(id, covered, ps, log) : Maybe<&2, R.Record>}

# LAW: a run appends for a source, against the current records its notes
# find, what it would against all that the source's shards hold
law same_as_the_shards:
  for +cap: U32
  for +src: String
  for +input: List<&2, R.Record>
  for +top: Nat
  for +covered: U32
  for +news: List<&2, U32>
  for +olds: List<&2, U32>
  for +log: List<&2, F.Batch>
  for +bs: List<&2, List<&2, R.Record>>
  for +recs: List<&2, R.Record>
  for hn: F.numbered(log, log)
  for hb: F.begun_all(log)
  for ht: counted(log, top)
  for hm: noted(log, covered, List.append(&2, U32, news, olds))
  for hc: D1.counted_all(bs)
  for hf: D1.filled_all(bs)
  for hs: {D1.flat(bs) == N.Intake.of_source(src, F.flat(log)) : List<&2, R.Record>}
  for e: {current(src, given(src, input), top, known(I.Ids.keys(input), covered, news, olds, log), log)
    == Some{recs} : Maybe<&2, List<&2, R.Record>>}
  {N.Intake.plan(False{}, recs, given(src, input))
    == N.Intake.plan(False{}, L.Live.held(S.Shard.pack(cap, 1, D1.after(bs, []))), given(src, input))
    : List<&2, R.Record>}

# LAW: whatever the notes say, right or wrong, a record the run leaves out
# is in the log, word for word
law left_out_is_logged:
  for +src: String
  for +xs: List<&2, R.Record>
  for +top: Nat
  for +got: I.Known
  for +log: List<&2, F.Batch>
  for +recs: List<&2, R.Record>
  for +x: R.Record
  for e: {current(src, xs, top, got, log) == Some{recs} : Maybe<&2, List<&2, R.Record>>}
  for o: {N.Intake.one(recs, x, []) == [] : List<&2, R.Record>}
  {logged(x, F.flat(log)) == True{} : Bool}

# LAW: an example: notes of batches the log does not have are given up
law within_example:
  for u: Unit
  {[I.Ids.within(7, I.Index{7, True{}, [I.Note{42, 7, 310}]}),
      I.Ids.within(6, I.Index{7, True{}, [I.Note{42, 7, 310}]})]
    == [I.Index{7, True{}, [I.Note{42, 7, 310}]}, I.Ids.empty()] : List<&2, I.Index>}
