# Records given as input change the store only where they differ from it:
# an identical record appends nothing, a changed or new one becomes its id's
# current version, and with `--complete` a source keeps no record the input
# lacks. A line whose time is not of the form YYYY-MM-DDTHH:MM:SS.mmmZ is no
# record, so the order of times as texts is their order.
#
# `episteme ingest records` reads JSON lines, each one record as the log
# stores it (`Record.to_json`, with `text` allowed in place of `paras`), and
# plans each source on its own against its current records `held`, read
# from its shards (laws/SourceShardsHoldCurrentRecords.bend), taking the
# last input record of each id. `Intake.one(held, x, rest)` gives, ahead of
# `rest`: nothing when the current record with x's id is the same as x in
# every field (`input_same`); x when no current record has its id
# (`input_new`); and when it differs, the removal of its id and then x
# (`input_changed`), so x is the current record with its id whatever came
# before (`input_current`) and its source is packed again, x where the
# version it changes was (laws/ChangedRecordKeepsItsPlace.bend). A removal makes
# its id current in no record (`removal_clears`). A run touches no id the
# input lacks (`input_frame`), except that with `--complete` it then
# removes each current record whose id the input lacks, in order
# (`complete_lacking`). So a run over the same input again appends nothing.
# No cursor is kept: what is current is read from the store.
#
# A record is not compared with every current one, nor with every other of
# the input: they are kept by a number made of their ids (`Live.tree`), and a
# record is compared with the few its own number leads to. What a run gives is
# what each record on its own gives against all of `held` (`input_each`), and
# the last records of the input are those whose id no later one has
# (`input_last`).
import Base
import ../src/record.bend as R
import ../src/live.bend as L
import ../src/intake.bend as I
import ./defs/InputRecords.bend as D1
import ./defs/ListMembership.bend as D2
import ./defs/Specification.bend as D3

# LAW: every record read from the input's lines fits the log and has a time
# of four digits, two and two between -, a T, two, two and two between :, a
# dot, three and a Z
law input_timed:
  for ls: List<&2, String>
  for num: U32
  for recs: List<&2, R.Record>
  for +r: R.Record
  for e: {I.Intake.lines(ls, num) == Done{recs} : Result<&2, &2, U32, List<&2, R.Record>>}
  for h: D2.Elem(R.Record, r, recs)
  Pair({R.Record.fits(r) == True{} : Bool},
    {D1.digits_as_0(D3.rec.ts(r)) == "0000-00-00T00:00:00.000Z" : String})

# LAW: the last records of the input are those whose id no later one has
law input_last:
  for xs: List<&2, R.Record>
  {I.Intake.last(xs) == D1.lasts(xs) : List<&2, R.Record>}

# LAW: a run gives what each record gives against all the current ones
law input_each:
  for +held: List<&2, R.Record>
  for xs: List<&2, R.Record>
  {I.Intake.ones(held, xs) == D1.each(held, xs) : List<&2, R.Record>}

# LAW: a record the same as the current one with its id gives nothing
law input_same:
  for +held: List<&2, R.Record>
  for +x: R.Record
  for +h: R.Record
  for e: {L.Live.pick(L.Live.id(x), held) == Some{h} : Maybe<&2, R.Record>}
  for s: {I.Intake.same(h, x) == True{} : Bool}
  {I.Intake.one(held, x, []) == [] : List<&2, R.Record>}

# LAW: a record whose id no current record has gives itself
law input_new:
  for +held: List<&2, R.Record>
  for +x: R.Record
  for e: {L.Live.pick(L.Live.id(x), held) == None{} : Maybe<&2, R.Record>}
  {I.Intake.one(held, x, []) == [x] : List<&2, R.Record>}

# LAW: a record that differs from the current one with its id gives the
# removal of its id, then itself
law input_changed:
  for +held: List<&2, R.Record>
  for +x: R.Record
  for +h: R.Record
  for e: {L.Live.pick(L.Live.id(x), held) == Some{h} : Maybe<&2, R.Record>}
  for s: {I.Intake.same(h, x) == False{} : Bool}
  {I.Intake.one(held, x, []) == [I.Intake.removal(x), x] : List<&2, R.Record>}

# LAW: after the removal of its id, a record that is no removal is the
# current record with its id, whatever came before
law input_current:
  for +ys: List<&2, R.Record>
  for +x: R.Record
  for g: {L.Live.gone(x) == False{} : Bool}
  {L.Live.find(L.Live.id(x), List.append(&2, R.Record, ys, [I.Intake.removal(x), x]))
    == Some{x} : Maybe<&2, R.Record>}

# LAW: after a removal, no record is current with its id
law removal_clears:
  for +ys: List<&2, R.Record>
  for +x: R.Record
  {L.Live.find(L.Live.id(x), List.append(&2, R.Record, ys, [I.Intake.removal(x)]))
    == None{} : Maybe<&2, R.Record>}

# LAW: a run's records for the input have only ids the input has
law input_frame:
  for +i: String
  for +held: List<&2, R.Record>
  for +xs: List<&2, R.Record>
  for +h: {L.Live.has(i, xs) == False{} : Bool}
  {L.Live.has(i, I.Intake.ones(held, xs)) == False{} : Bool}

# LAW: with --complete, a run removes, after the input's records, each
# current record whose id the input lacks, in order; without it, nothing
law complete_lacking:
  for +held: List<&2, R.Record>
  for +xs: List<&2, R.Record>
  {I.Intake.plan(True{}, held, xs)
    == List.append(&2, R.Record, I.Intake.plan(False{}, held, xs), D1.removals(D1.lacking(held, xs)))
    : List<&2, R.Record>}
