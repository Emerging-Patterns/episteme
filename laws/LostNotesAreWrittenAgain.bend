# When a shelf of the notes is lost or cut short, the next ingest notices and
# writes all the notes again; until they are written none of them counts.
#
# Notes that are on a shelf are not in `ids/noted`, which says only up to
# which batch there are any. Without the shelf an id on it is looked for in
# the log, and an ingest of records reads the shards of its sources
# (laws/ShowFindsAnyId.bend, laws/InputIsComparedByNotes.bend): right, and
# slow. Notes of new batches go on being put ahead of what such a shelf
# holds, which does not bring the others back. So an ingest looks at the end
# of every shelf before it notes anything. What an ingest wrote ends with a
# line "end", whatever notes it holds (`written_is_whole`); a file that is not
# there or lost its end does not (`cut_example`), and one such shelf among
# the 64 is enough (`one_lost_is_lost`, `none_lost`).
#
# A lost shelf's notes are of every batch there was, and to find them again
# each line of the log is read once, as for the notes of all shelves. So all
# are given up: `ids/noted` is removed, before a shelf is written, and the
# log is noted from batch 1 as for a store that never had notes. With no
# `ids/noted` nothing counts as noted, whatever is on the shelves by then
# (`given_up_counts_for_nothing`), so an ingest cut short on the way leaves
# no batch that counts as noted and is not: `show` finds the current record
# still (`given_up_shows_the_same`), and the next ingest goes on after the
# last batch that `ids/noted` names, or from the first.
#
# Trusted, not proved: src/store.bend reads the last bytes of each shelf
# there is to be, removes `ids/noted` when one is lost, and notes the log
# after that, and what is on a shelf from before is not kept (`Store.shelf`).
# Only the end is looked at: a shelf changed in its middle is not noticed so,
# and reads as lost when a line that is wanted cannot be read. The next
# `ingest --reshard` writes it again.
#
# Why it is trusted: `tests/smoke.sh` removes, empties and cuts short one
# shelf and all of them, and finds the notes of an ingest after that to be
# those of a store that lost none.
# also rests on: laws/ShowFindsAnyId.bend
import Base
import ../src/record.bend as R
import ../src/live.bend as L
import ../src/ids.bend as I
import ./ShowFindsAnyId.bend as F

# the last four characters of text, those before it being a, b, c and d
def last(text: String, a: Char, b: Char, c: Char, d: Char) -> String:
  match text:
    case SNil{}:
      SCon{a, SCon{b, SCon{c, SCon{d, SNil{}}}}}
    case SCon{chr, rest}:
      last(rest, b, c, d, chr)

# what the shelves of these notes end with
def ends(shelves: List<&2, List<&2, I.Note>>) -> List<&2, String>:
  match shelves:
    case Nil{}:
      []
    case Con{notes, rest}:
      last(I.Ids.text(notes, I.Ids.end()), ' ', ' ', ' ', ' ') <> ends(rest)

# LAW: a shelf that was written ends as a whole one, whatever its notes
law written_is_whole:
  for notes: List<&2, I.Note>
  for a: Char
  for b: Char
  for c: Char
  for d: Char
  {I.Ids.whole(last(I.Ids.text(notes, I.Ids.end()), a, b, c, d)) == True{} : Bool}

# LAW: shelves that were all written are not taken for lost
law none_lost:
  for shelves: List<&2, List<&2, I.Note>>
  {I.Ids.lost(ends(shelves)) == False{} : Bool}

# LAW: one that does not end so is, whatever those before and after it are
law one_lost_is_lost:
  for before: List<&2, String>
  for end: String
  for after: List<&2, String>
  for e: {I.Ids.whole(end) == False{} : Bool}
  {I.Ids.lost(List.append(&2, String, before, end <> after)) == True{} : Bool}

# LAW: without `ids/noted` nothing is noted, whatever the shelves hold
law given_up_counts_for_nothing:
  for shelf: String
  {I.Ids.told(I.Ids.index(""), shelf) == I.Known{0, []} : I.Known}

# LAW: and the record `show` finds is the current one still
law given_up_shows_the_same:
  for +id: String
  for shelf: String
  for +log: List<&2, F.Batch>
  for hn: F.numbered(log, log)
  for hb: F.begun_all(log)
  for hm: F.marked(log, 0, [])
  {F.shown(id, I.Ids.told(I.Ids.index(""), shelf), log) == L.Live.find(id, F.flat(log)) : Maybe<&2, R.Record>}

# LAW: an example: a shelf that is not there, is empty, lost its end or a
# part of it, or has zeros for it
law cut_example:
  for u: Unit
  {[I.Ids.whole(""), I.Ids.whole("7 31"), I.Ids.whole("\nend"), I.Ids.whole("310\n"), I.Ids.whole("\0\0\0\0"),
      I.Ids.whole("end\n")]
    == [False{}, False{}, False{}, False{}, False{}, True{}] : List<&2, Bool>}
