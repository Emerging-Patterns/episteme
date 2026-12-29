# `episteme show <id>` prints the record of the log's last batch that has the
# id, whether it names a source or not, and reads one line of the log for it,
# not the log, nor any shard. When that one is a removal, or of another source
# than the id names, another source may hold the id still
# (laws/ShowFindsWhatASourceHolds.bend).
#
# An id says nothing of where in the log its records are. An ingest notes it:
# for every line of a batch the id's number (`Ids.key`), the batch and the
# byte the line begins at, ahead of the notes there are, with the last batch
# noted. When the notes
# are many they go on shelves by number (`Ids.mine`). `show` takes the notes
# that are on no shelf and those of the one shelf the id can be on
# (`Ids.with`), and goes through the log's batches, the last first
# (`Ids.ask`): a batch after the last noted is read whole, one line in memory
# at a time; of a noted one at most one line is read, the last whose id has
# the number (`asks_one_line`), and none when no line's has, so a batch
# without the id costs nothing. The record on that line is taken when it is
# one with the id; when it is one of another id with the same number, the
# batch is read whole. The batches something is asked of are listed first
# (`Ids.asks`), which gives the same record (`asks_reach_the_log` in
# laws/InputIsComparedByNotes.bend). The first record found so is the last
# the log holds with the id, and what it says is current (`Ids.current`) is
# what a pass over the whole log gives (`finds_the_last`,
# laws/LiveKeepsLastVersion.bend), and none when no batch has the id.
#
# That holds whatever an ingest that was cut off left: for batches noted in
# any order, once or again, some of them on the shelves already, for a shelf
# that holds notes of batches after the last noted, and for a last noted that
# is behind. Without notes, or without the id's shelf when there are notes on
# the shelves, no batch is taken as noted and the log is read
# (`lost_notes_read_the_log`): a file of notes cut short is none
# (`cut_example`). The next ingest writes such notes again
# (laws/LostNotesAreWrittenAgain.bend). The notes hold nothing that is not in the log, whose
# batches are never changed, and `ingest --reshard` writes them all again.
#
# Trusted, not proved: src/store.bend reads and writes a batch's lines as
# they are here, each with the byte it begins at (`size_example`), a file's
# text gives back its notes (`text_example`: a number reads back from its
# digits), and a line of the log reads back as its record
# (laws/RecordLineRoundTrips.bend) and opens with its id (`of_line_example`).
#
# Why it is trusted: a note that names a wrong byte is found out, for what
# is read there is not a record of the id. `tests/smoke.sh` shows ids that
# name no source from noted batches, a batch after the last noted, a lost
# shelf and lost notes, and `tests/beside.py` while an ingest writes. What is
# assumed here: that the log's batches have each a number of their own, from
# 1, and a batch's lines each a first byte of its own.
# also rests on: laws/LiveKeepsLastVersion.bend
import Base
import ../src/para.bend as P
import ../src/record.bend as R
import ../src/live.bend as L
import ../src/ids.bend as I

# --- the log ---

# a line of a batch: the byte it begins at and its record
type Line is Data:
  Line{off: U32, rec: R.Record}

# a batch: its number and its lines, in order
type Batch is Data:
  Batch{num: U32, lines: List<&2, Line>}

# the records of a batch's lines, in order
def recs(ls: List<&2, Line>) -> List<&2, R.Record>:
  match ls:
    case Nil{}:
      []
    case Con{Line{_off, rec}, rest}:
      rec <> recs(rest)

# the log's records in log order, its batches given the last first
def flat(bs: List<&2, Batch>) -> List<&2, R.Record>:
  match bs:
    case Nil{}:
      []
    case Con{Batch{_num, ls}, rest}:
      List.append(&2, R.Record, flat(rest), recs(ls))

# the lines of the batch numbered num, none when there is no such batch
def lines(+num: U32, bs: List<&2, Batch>) -> List<&2, Line>:
  match bs:
    case Nil{}:
      []
    case Con{Batch{at, ls}, rest}:
      Bool.pick(List<&2, Line>, U32.is_eq(at, num), ls, lines(num, rest))

# the record of the line that begins at byte off, or none
def line_at(+off: U32, ls: List<&2, Line>) -> Maybe<&2, R.Record>:
  match ls:
    case Nil{}:
      None{}
    case Con{Line{at, rec}, rest}:
      Bool.pick(Maybe<&2, R.Record>, U32.is_eq(at, off), Some{rec}, line_at(off, rest))

# each batch of bs is the one of its number in the log
def numbered(bs: List<&2, Batch>, +log: List<&2, Batch>) -> Type:
  match bs:
    case Nil{}:
      Unit
    case Con{Batch{num, ls}, rest}:
      Pair({lines(num, log) == ls : List<&2, Line>}, numbered(rest, log))

# each line of ls is the one that begins at its byte in the batch
def begun(ls: List<&2, Line>, +batch: List<&2, Line>) -> Type:
  match ls:
    case Nil{}:
      Unit
    case Con{Line{off, rec}, rest}:
      Pair({line_at(off, batch) == Some{rec} : Maybe<&2, R.Record>}, begun(rest, batch))

# the lines of every batch are
def begun_all(bs: List<&2, Batch>) -> Type:
  match bs:
    case Nil{}:
      Unit
    case Con{Batch{_num, +ls}, rest}:
      Pair(begun(ls, ls), begun_all(rest))

# --- what ingests write ---

# the lines ls of batch num noted one after the other ahead of notes
def noted(ls: List<&2, Line>, +num: U32, notes: List<&2, I.Note>) -> List<&2, I.Note>:
  match ls:
    case Nil{}:
      notes
    case Con{Line{off, rec}, rest}:
      noted(rest, num, I.Ids.note(rec, num, off, notes))

# a shelf after the batches numbered nums were noted, the last first
def shelf(+at: U32, nums: List<&2, U32>, +log: List<&2, Batch>) -> List<&2, I.Note>:
  match nums:
    case Nil{}:
      []
    case Con{+num, rest}:
      List.append(&2, I.Note, I.Ids.mine(at, noted(lines(num, log), num, [])), shelf(at, rest, log))

# the notes on no shelf after the batches numbered nums were noted, the last
# first
def loose(nums: List<&2, U32>, +log: List<&2, Batch>) -> List<&2, I.Note>:
  match nums:
    case Nil{}:
      []
    case Con{+num, rest}:
      List.append(&2, I.Note, noted(lines(num, log), num, []), loose(rest, log))

# True when num is one of nums
def among(+num: U32, nums: List<&2, U32>) -> Bool:
  match nums:
    case Nil{}:
      False{}
    case Con{one, rest}:
      Bool.or(U32.is_eq(one, num), among(num, rest))

# every batch up to the mark is one of those noted
def marked(bs: List<&2, Batch>, +covered: U32, +nums: List<&2, U32>) -> Type:
  match bs:
    case Nil{}:
      Unit
    case Con{Batch{+num, _ls}, rest}:
      Pair({Bool.or(U32.is_gt(num, covered), among(num, nums)) == True{} : Bool}, marked(rest, covered, nums))

# --- what show reads ---

# got, or when it is none, else
def either(-A: Data, got: Maybe<&2, A>, else: Maybe<&2, A>) -> Maybe<&2, A>:
  match got:
    case Some{val}:
      Some{val}
    case None{}:
      else

# the byte the last line with the number begins at, or none
def last_with(+key: U32, ls: List<&2, Line>) -> Maybe<&2, U32>:
  match ls:
    case Nil{}:
      None{}
    case Con{Line{off, rec}, rest}:
      either(U32, last_with(key, rest),
        Bool.pick(Maybe<&2, U32>, U32.is_eq(I.Ids.key(L.Live.id(rec)), key), Some{off}, None{}))

# one line asked, or nothing
def one(off: Maybe<&2, U32>) -> I.Ask:
  match off:
    case None{}:
      I.Skip{}
    case Some{at}:
      I.At{at}

# a batch read whole: its lines one after the other, kept what those before
# gave
def whole(+id: String, ls: List<&2, Line>, kept: Maybe<&2, R.Record>) -> Maybe<&2, R.Record>:
  match ls:
    case Nil{}:
      kept
    case Con{Line{_off, rec}, rest}:
      whole(id, rest, I.Ids.kept(id, Some{rec}, kept))

# what a batch gives by what is asked of it
def found(ask: I.Ask, +id: String, +ls: List<&2, Line>) -> Maybe<&2, R.Record>:
  match ask:
    case I.Skip{}:
      None{}
    case I.At{off}:
      either(R.Record, I.Ids.kept(id, line_at(off, ls), None{}), whole(id, ls, None{}))
    case I.Whole{}:
      whole(id, ls, None{})

# what the record found says is current, else what follows
def then(got: Maybe<&2, R.Record>, next: Maybe<&2, R.Record>) -> Maybe<&2, R.Record>:
  match got:
    case Some{+rec}:
      I.Ids.current(rec)
    case None{}:
      next

# what `show` finds with the places noted for the id's number: the batches
# asked, the last first, until one has the id
def find(+id: String, +covered: U32, +ps: List<&2, I.Place>, bs: List<&2, Batch>) -> Maybe<&2, R.Record>:
  match bs:
    case Nil{}:
      None{}
    case Con{Batch{+num, ls}, rest}:
      then(found(I.Ids.ask(num, covered, ps), id, ls), find(id, covered, ps, rest))

# what `show` finds by what is known of the id
def shown(+id: String, known: I.Known, +log: List<&2, Batch>) -> Maybe<&2, R.Record>:
  match known:
    case I.Known{covered, notes}:
      find(id, covered, I.Ids.places(I.Ids.key(id), notes), log)

# --- the laws ---

# LAW: whichever batches were noted, news on no shelf and olds on the
# shelves, in whatever order and however often, as long as those up to
# covered were, the record found is the current one the whole log gives, or
# none
law finds_the_last:
  for +id: String
  for +covered: U32
  for +news: List<&2, U32>
  for +olds: List<&2, U32>
  for +log: List<&2, Batch>
  for hn: numbered(log, log)
  for hb: begun_all(log)
  for hm: marked(log, covered, List.append(&2, U32, news, olds))
  {shown(id, I.Ids.with(covered, loose(news, log), Some{shelf(I.Ids.shelf(I.Ids.key(id)), olds, log)}), log)
    == L.Live.find(id, flat(log)) : Maybe<&2, R.Record>}

# LAW: when the id's shelf is lost the record found is the current one still,
# whatever the notes say
law lost_notes_read_the_log:
  for +id: String
  for covered: U32
  for notes: List<&2, I.Note>
  for +log: List<&2, Batch>
  for hn: numbered(log, log)
  for hb: begun_all(log)
  for hm: marked(log, 0, [])
  {shown(id, I.Ids.with(covered, notes, None{}), log) == L.Live.find(id, flat(log)) : Maybe<&2, R.Record>}

# LAW: of a noted batch one line is read, the last whose id has the number,
# and nothing when none has
law asks_one_line:
  for +key: U32
  for +covered: U32
  for +num: U32
  for +news: List<&2, U32>
  for +olds: List<&2, U32>
  for +log: List<&2, Batch>
  for hc: {U32.is_gt(num, covered) == False{} : Bool}
  for hn: {among(num, List.append(&2, U32, news, olds)) == True{} : Bool}
  {I.Ids.ask(num, covered, I.Ids.places(key, List.append(&2, I.Note, loose(news, log),
      shelf(I.Ids.shelf(key), olds, log))))
    == one(last_with(key, lines(num, log))) : I.Ask}

# a record with an id of one paragraph
def said(id: String, text: String) -> R.Record:
  R.Record{id, "2026-10-30T12:00:00.000Z", "chat:a", "noah", "", "", [P.Para{1, 0, 5, text}], ""}

# LAW: an example: the numbers of ids, which notes on disk were made with
law key_example:
  for u: Unit
  {[I.Ids.key(""), I.Ids.key("m:1"), I.Ids.key("é")] == [2166136261, 386449013, 1812687940] : List<&2, U32>}

# LAW: an example: notes put ahead of what a shelf holds read back, and what
# `ids/noted` holds does
law text_example:
  for u: Unit
  {(I.Ids.read(I.Ids.text([I.Note{42, 7, 310}], I.Ids.text([I.Note{4294967295, 6, 29}], I.Ids.end()))),
      I.Ids.index(I.Ids.index.text(I.Index{7, True{}, [I.Note{42, 7, 310}, I.Note{42, 6, 0}]})))
    == (Some{[I.Note{42, 7, 310}, I.Note{4294967295, 6, 29}]},
      I.Index{7, True{}, [I.Note{42, 7, 310}, I.Note{42, 6, 0}]}) : Maybe<&2, List<&2, I.Note>> & I.Index}

# LAW: an example: a file that is not there, that lost its end, or that has a
# line cut short is no file of notes
law cut_example:
  for u: Unit
  {([I.Ids.read(""), I.Ids.read("42 7 310\n"), I.Ids.read("42 7 31"), I.Ids.read("42 7\nend\n")],
      [I.Ids.index(""), I.Ids.index("7 1\n42 7 31"), I.Ids.index("7 1"), I.Ids.index("7\nend\n")])
    == ([None{}, None{}, None{}, None{}], [I.Ids.empty(), I.Ids.empty(), I.Ids.empty(), I.Ids.empty()])
    : List<&2, Maybe<&2, List<&2, I.Note>>> & List<&2, I.Index>}

# LAW: an example: a shelf is not looked at before there are notes on the
# shelves, and one that is lost then leaves nothing noted
law told_example:
  for u: Unit
  {[I.Ids.told(I.Index{7, False{}, [I.Note{42, 7, 310}]}, "42 9 1\nend\n"),
      I.Ids.told(I.Index{7, True{}, [I.Note{42, 7, 310}]}, "42 6 1\nend\n"),
      I.Ids.told(I.Index{7, True{}, [I.Note{42, 7, 310}]}, "42 6 1\n")]
    == [I.Known{7, [I.Note{42, 7, 310}]}, I.Known{7, [I.Note{42, 7, 310}, I.Note{42, 6, 1}]}, I.Known{0, []}]
    : List<&2, I.Known>}

# LAW: an example: a line's bytes, of characters of one to four bytes
law size_example:
  for u: Unit
  {I.Ids.size("dào ♦ 𝄞\n", 100) == 114 : U32}

# LAW: an example: the line of a record opens with its id, up to a character
# JSON could write in two ways, and not with another
law lead_example:
  for u: Unit
  {[I.Ids.lead("m:1"), I.Ids.lead("m\"1"), I.Ids.lead("mé1"), I.Ids.lead("m\\1")]
    == ["{\"id\":\"m:1", "{\"id\":\"m", "{\"id\":\"m", "{\"id\":\"m"] : List<&2, String>}

# LAW: an example: a line that opens so is read, and no other
law of_line_example:
  for u: Unit
  {[I.Ids.of_line(R.Record.to_line(said("m\"1", "hello")), I.Ids.lead("m\"1")),
      I.Ids.of_line(R.Record.to_line(said("m:1", "hello")), I.Ids.lead("m:2"))]
    == [Some{said("m\"1", "hello")}, None{}] : List<&2, Maybe<&2, R.Record>>}

# LAW: an example: a batch's first line is no record and is not noted, and
# each line is noted at its first byte, the last ahead
law noted_example:
  for u: Unit
  {I.Ids.noted(R.Record.to_line(said("b", "hello")) ++ "\n", 7,
      I.Ids.noted(R.Record.to_line(said("a", "hello")) ++ "\n", 7,
        I.Ids.noted("{\"conn\":\"records\",\"cursor\":\"\"}\n", 7, I.Ids.none())))
    == I.Noted{303, 3, [I.Note{I.Ids.key("b"), 7, 167}, I.Note{I.Ids.key("a"), 7, 31}]} : I.Noted}
