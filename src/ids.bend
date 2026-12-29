# episteme/src/ids: where in the log the records of an id are. A batch holds
# whatever was new when it was written, and an id does not say in which of
# them its records lie. So an ingest notes of every line of the log a number
# made of its record's id (`Ids.key`), its batch and the byte it begins at.
# The latest notes are in one file, `ids/noted`, with the last batch noted,
# so a batch costs an ingest one file however many ids it has; when they are
# many they go on 64 shelves by number, `ids/<shelf>`, each the last line
# noted first, and `show` opens that file and the one shelf an id can be on.
# An ingest of records looks up all its ids in one pass over the shelves they
# are on, and reads a line of the log for those that have one, not the shards
# of their sources (laws/InputIsComparedByNotes.bend). An ingest that finds a
# shelf lost writes all the notes again (laws/LostNotesAreWrittenAgain.bend).
# A note says where to look and never what is there: what is read at its
# place is taken only when it is a record of the id, and ids that share a
# number cost a look more. Pure: no IO; src/store.bend reads and writes the
# files and the log (laws/ShowFindsAnyId.bend).
import Base
import ./record.bend as R
import ./shard.bend as S
import ./live.bend as L

# --- the number of an id ---

# FNV-1a over the code points of text, from acc on
def Ids.key.go(text: String, acc: U32) -> U32:
  match text:
    case SNil{}:
      acc
    case SCon{chr, rest}:
      Ids.key.go(rest, U32.mul(U32.xor(acc, Char.to_u32(chr)), 16777619))

# the number an id is noted under. Two ids may share one. The numbers are on
# disk: made in another way they are not found, and nothing says so
def Ids.key(id: String) -> U32:
  Ids.key.go(id, 2166136261)

# how many shelves there are
def Ids.shelves() -> Nat:
  64n

# the shelf a number's notes are on, from 0
def Ids.shelf(key: U32) -> U32:
  U32.mod(key, 64)

# --- the notes ---

# where a line of the log is: the number of its record's id, its batch and
# the byte it begins at in the batch's file
type Note is Data:
  Note{key: U32, num: U32, off: U32}

# a batch and a byte in its file
type Place is Data:
  Place{num: U32, off: U32}

# what a batch's lines so far come to: the byte the next one begins at, and
# the notes, the last first, ahead of those there were, with their count
type Noted is Data:
  Noted{off: U32, count: U32, notes: List<&2, Note>}

# the bytes of a character in UTF-8
def Ids.width(+code: U32) -> U32:
  Bool.pick(U32, U32.is_lt(code, 128), 1,
    Bool.pick(U32, U32.is_lt(code, 2048), 2, Bool.pick(U32, U32.is_lt(code, 65536), 3, 4)))

# the bytes of text in UTF-8, and acc
def Ids.size(text: String, acc: U32) -> U32:
  match text:
    case SNil{}:
      acc
    case SCon{chr, rest}:
      Ids.size(rest, U32.add(acc, Ids.width(Char.to_u32(chr))))

# the note of the record at a place ahead of the others
def Ids.note(rec: R.Record, num: U32, off: U32, notes: List<&2, Note>) -> List<&2, Note>:
  Note{Ids.key(L.Live.id(rec)), num, off} <> notes

# the note of what a line gave ahead of the others, none when it is no
# record, as a batch's first line is not
def Ids.line(got: Maybe<&2, R.Record>, num: U32, off: U32, notes: List<&2, Note>) -> List<&2, Note>:
  match got:
    case None{}:
      notes
    case Some{rec}:
      Ids.note(rec, num, off, notes)

# the next line of batch num, its line feed with it, noted
def Ids.noted(+line: String, num: U32, st: Noted) -> Noted:
  match st:
    case Noted{+off, count, notes}:
      Noted{Ids.size(line, off), U32.inc(count), Ids.line(R.Record.of_line(line), num, off, notes)}

# the notes so far, to go on with the next batch
def Ids.on(st: Noted) -> Noted:
  match st:
    case Noted{_off, count, notes}:
      Noted{0, count, notes}

# whether there are most notes or more
def Ids.full(st: Noted, most: U32) -> Bool:
  match st:
    case Noted{_off, count, _notes}:
      U32.is_ge(count, most)

# notes kept, to go on noting ahead of them
def Ids.kept_on(+notes: List<&2, Note>) -> Noted:
  Noted{0, U32.from_nat(List.length(&2, Note, notes)), notes}

# no notes yet
def Ids.none() -> Noted:
  Noted{0, 0, []}

# note ahead of rest when it is on the shelf
def Ids.mine.put(on: Bool, note: Note, rest: List<&2, Note>) -> List<&2, Note>:
  match on:
    case True{}:
      note <> rest
    case False{}:
      rest

# the notes that go on one shelf, in order
def Ids.mine(+shelf: U32, notes: List<&2, Note>) -> List<&2, Note>:
  match notes:
    case Nil{}:
      []
    case Con{Note{+key, num, off}, rest}:
      Ids.mine.put(U32.is_eq(Ids.shelf(key), shelf), Note{key, num, off}, Ids.mine(shelf, rest))

# --- the files ---

# notes as lines "<key> <batch> <byte>" ahead of what a shelf holds
def Ids.text(notes: List<&2, Note>, old: String) -> String:
  match notes:
    case Nil{}:
      old
    case Con{Note{key, num, off}, rest}:
      U32.show(key) ++ " " ++ U32.show(num) ++ " " ++ U32.show(off) ++ "\n" ++ Ids.text(rest, old)

# what a file of notes ends with: one cut short does not
def Ids.end() -> String:
  "end\n"

# whether what a file of notes ends with, its last four characters, is that
def Ids.whole(end: String) -> Bool:
  String.eq(end, Ids.end())

# whether one of the shelves is not whole, by what each ends with
def Ids.lost(ends: List<&2, String>) -> Bool:
  match ends:
    case Nil{}:
      False{}
    case Con{end, rest}:
      Bool.or(Bool.not(Ids.whole(end)), Ids.lost(rest))

# the characters that bytes are one by one: a file of notes has no others
def Ids.chars(bytes: List<&2, U32>) -> String:
  match bytes:
    case Nil{}:
      ""
    case Con{byte, rest}:
      SCon{Chr{byte}, Ids.chars(rest)}

# the note three numbers are ahead of rest, or none
def Ids.read.note(
  key: Maybe<&2, U32>,
  num: Maybe<&2, U32>,
  off: Maybe<&2, U32>,
  rest: Maybe<&2, List<&2, Note>>
) -> Maybe<&2, List<&2, Note>>:
  match key num off rest:
    case Some{k} Some{n} Some{o} Some{notes}:
      Some{Note{k, n, o} <> notes}
    case _ _ _ _:
      None{}

# the note a line's words are ahead of rest, or none
def Ids.read.of(words: List<&2, String>, rest: Maybe<&2, List<&2, Note>>) -> Maybe<&2, List<&2, Note>>:
  match words:
    case Con{key, Con{num, Con{off, Nil{}}}}:
      Ids.read.note(U32.read(key), U32.read(num), U32.read(off), rest)
    case _:
      None{}

# the notes end here, or go on with what a line says and those after it
def Ids.read.at(
  end: Bool,
  line: String,
  next: Unit -> Maybe<&2, List<&2, Note>>
) -> Maybe<&2, List<&2, Note>>:
  match end:
    case True{}:
      Some{[]}
    case False{}:
      Ids.read.of(String.split(line, ' '), next(Unit{}))

# the notes of lines up to the last, "end", or none
def Ids.read.go(lines: List<&2, String>) -> Maybe<&2, List<&2, Note>>:
  match lines:
    case Nil{}:
      None{}
    case Con{+line, +rest}:
      Ids.read.at(String.eq(line, "end"), line, _u => Ids.read.go(rest))

# the notes of a file, or none when it is not there or is not what an ingest
# wrote
def Ids.read(text: String) -> Maybe<&2, List<&2, Note>>:
  Ids.read.go(String.lines(text))

# what `ids/noted` holds: the last batch noted, whether there are notes on
# the shelves, and the notes that are on none
type Index is Data:
  Index{covered: U32, shelved: Bool, notes: List<&2, Note>}

# nothing noted
def Ids.empty() -> Index:
  Index{0, False{}, []}

# an index as text: a line "<covered> <1 with shelves, else 0>", its notes
def Ids.index.text(ix: Index) -> String:
  match ix:
    case Index{covered, shelved, notes}:
      U32.show(covered) ++ " " ++ Bool.pick(String, shelved, "1", "0") ++ "\n" ++ Ids.text(notes, Ids.end())

# the index two numbers and notes are, or an empty one
def Ids.index.put(covered: Maybe<&2, U32>, shelved: Maybe<&2, U32>, notes: Maybe<&2, List<&2, Note>>) -> Index:
  match covered shelved notes:
    case Some{num} Some{one} Some{ns}:
      Index{num, U32.is_eq(one, 1), ns}
    case _ _ _:
      Ids.empty()

# the index a first line's words and the lines after it are, or an empty one
def Ids.index.of(words: List<&2, String>, rest: List<&2, String>) -> Index:
  match words:
    case Con{covered, Con{shelved, Nil{}}}:
      Ids.index.put(U32.read(covered), U32.read(shelved), Ids.read.go(rest))
    case _:
      Ids.empty()

# the index of lines, or an empty one
def Ids.index.lines(lines: List<&2, String>) -> Index:
  match lines:
    case Nil{}:
      Ids.empty()
    case Con{line, rest}:
      Ids.index.of(String.split(line, ' '), rest)

# the index of the file's text, an empty one when it is not there or is not
# what an ingest wrote
def Ids.index(text: String) -> Index:
  Ids.index.lines(String.lines(text))

# an index given up or kept
def Ids.within.if(past: Bool, ix: Index) -> Index:
  match past:
    case True{}:
      Ids.empty()
    case False{}:
      ix

# the index of a log whose last batch is top: one that noted later ones is of
# another log, as when batches were taken off its end, and tells nothing
def Ids.within(top: U32, ix: Index) -> Index:
  match ix:
    case Index{+covered, shelved, notes}:
      Ids.within.if(U32.is_gt(covered, top), Index{covered, shelved, notes})

# --- what is known of an id ---

# the last batch noted, and the notes known
type Known is Data:
  Known{covered: U32, notes: List<&2, Note>}

# the notes on no shelf with those of a shelf; without the shelf no batch is
# taken as noted
def Ids.with(covered: U32, notes: List<&2, Note>, shelf: Maybe<&2, List<&2, Note>>) -> Known:
  match shelf:
    case None{}:
      Known{0, []}
    case Some{old}:
      Known{covered, List.append(&2, Note, notes, old)}

# the notes of a shelf's text, or none; no shelf holds any before there are
# notes on them
def Ids.shelf_notes(shelved: Bool, text: String) -> Maybe<&2, List<&2, Note>>:
  match shelved:
    case True{}:
      Ids.read(text)
    case False{}:
      Some{[]}

# what an index and the text of an id's shelf tell
def Ids.told(ix: Index, shelf: String) -> Known:
  match ix:
    case Index{covered, shelved, notes}:
      Ids.with(covered, notes, Ids.shelf_notes(shelved, shelf))

# True when the notes of some id cover fewer of the log's batches than up to
# mark, the last that is packed into shards: notes were lost, or an ingest is
# on its way and has not noted its batches yet
def Ids.behind(knowns: List<&2, Known>, +mark: U32) -> Bool:
  match knowns:
    case Nil{}:
      False{}
    case Con{Known{covered, _notes}, rest}:
      Bool.or(U32.is_lt(covered, mark), Ids.behind(rest, mark))

# a place ahead of rest when its note has the number
def Ids.places.put(hit: Bool, pl: Place, rest: List<&2, Place>) -> List<&2, Place>:
  match hit:
    case True{}:
      pl <> rest
    case False{}:
      rest

# the places of the notes with the number, in order
def Ids.places(+key: U32, notes: List<&2, Note>) -> List<&2, Place>:
  match notes:
    case Nil{}:
      []
    case Con{Note{at, num, off}, rest}:
      Ids.places.put(U32.is_eq(at, key), Place{num, off}, Ids.places(key, rest))

# --- a line read at its place ---

# byte ahead of the rest of its line
def Ids.cut.cons(byte: U32, rest: Maybe<&2, List<&2, U32>>) -> Maybe<&2, List<&2, U32>>:
  match rest:
    case None{}:
      None{}
    case Some{line}:
      Some{byte <> line}

# the line ends here, or goes on
def Ids.cut.at(
  end: Bool,
  byte: U32,
  next: Unit -> Maybe<&2, List<&2, U32>>
) -> Maybe<&2, List<&2, U32>>:
  match end:
    case True{}:
      Some{[]}
    case False{}:
      Ids.cut.cons(byte, next(Unit{}))

# the bytes up to the first line feed, or none when there is no line feed
def Ids.cut(bytes: List<&2, U32>) -> Maybe<&2, List<&2, U32>>:
  match bytes:
    case Nil{}:
      None{}
    case Con{+byte, rest}:
      Ids.cut.at(U32.is_eq(byte, 10), byte, _u => Ids.cut(rest))

# --- looking an id up ---

# what is to be done with a batch: nothing, for no record of it has the
# id's number; or its line at a byte is read; or all of it
type Ask is Data:
  Skip{}
  At{off: U32}
  Whole{}

# a place's byte when it is the batch's, else what follows
def Ids.place.or(hit: Bool, off: U32, next: Unit -> Maybe<&2, U32>) -> Maybe<&2, U32>:
  match hit:
    case True{}:
      Some{off}
    case False{}:
      next(Unit{})

# the first place of a batch, or none
def Ids.place(+num: U32, ps: List<&2, Place>) -> Maybe<&2, U32>:
  match ps:
    case Nil{}:
      None{}
    case Con{Place{at, off}, rest}:
      Ids.place.or(U32.is_eq(at, num), off, _u => Ids.place(num, rest))

# what the first place of a noted batch asks
def Ids.at(off: Maybe<&2, U32>) -> Ask:
  match off:
    case None{}:
      Skip{}
    case Some{at}:
      At{at}

# what to do with batch num, not noted yet or among the places ps
def Ids.ask.if(after: Bool, num: U32, ps: List<&2, Place>) -> Ask:
  match after:
    case True{}:
      Whole{}
    case False{}:
      Ids.at(Ids.place(num, ps))

# what to do with batch num, ps the places noted for the id's number and
# covered the last batch noted: a batch after it is read whole
def Ids.ask(+num: U32, covered: U32, ps: List<&2, Place>) -> Ask:
  Ids.ask.if(U32.is_gt(num, covered), num, ps)

# a batch and what is asked of it
type Asked is Data:
  Asked{num: U32, ask: Ask}

# a batch ahead of rest when something is asked of it
def Ids.asks.put(ask: Ask, num: U32, rest: List<&2, Asked>) -> List<&2, Asked>:
  match ask:
    case Skip{}:
      rest
    case At{off}:
      Asked{num, At{off}} <> rest
    case Whole{}:
      Asked{num, Whole{}} <> rest

# the batches up to top that something is asked of, the last first
def Ids.asks(top: Nat, +covered: U32, +ps: List<&2, Place>) -> List<&2, Asked>:
  match top:
    case 0n:
      []
    case 1n+rest:
      +less = rest
      +num = U32.from_nat(1n+less)
      Ids.asks.put(Ids.ask(num, covered, ps), num, Ids.asks(less, covered, ps))

# the same of batches that are all noted: none without a place
def Ids.lines(top: Nat, +covered: U32, ps: List<&2, Place>) -> List<&2, Asked>:
  match ps:
    case Nil{}:
      []
    case Con{pl, rest}:
      Ids.asks(top, covered, pl <> rest)

# whether JSON has one way only to write the character in a text, as itself
def Ids.plain(+code: U32) -> Bool:
  Bool.and(Bool.and(U32.is_gt(code, 31), U32.is_lt(code, 127)),
    Bool.not(Bool.or(U32.is_eq(code, 34), U32.is_eq(code, 92))))

# a character ahead of the rest when it is plain, else the end
def Ids.lead.put(+code: U32, rest: String) -> String:
  Bool.pick(String, Ids.plain(code), SCon{Chr{code}, rest}, "")

# the characters of the id up to the first that is not plain
def Ids.lead.go(id: String) -> String:
  match id:
    case SNil{}:
      ""
    case SCon{chr, rest}:
      Ids.lead.put(Char.to_u32(chr), Ids.lead.go(rest))

# what the line of a record with the id opens with, as `Record.to_line`
# prints the id first: up to a character that could be written in two ways
def Ids.lead(id: String) -> String:
  "{\"id\":\"" ++ Ids.lead.go(id)

# the record of a line that opens so, or none: no other line is parsed
def Ids.opened(opens: Bool, line: String) -> Maybe<&2, R.Record>:
  match opens:
    case True{}:
      R.Record.of_line(line)
    case False{}:
      None{}

# the record of a line of the log when the line opens as one with the id
# does, else none
def Ids.of_line(+line: String, lead: String) -> Maybe<&2, R.Record>:
  Ids.opened(String.starts_with(line, lead), line)

# rec when it has the id, else what was kept
def Ids.kept.if(hit: Bool, rec: R.Record, kept: Maybe<&2, R.Record>) -> Maybe<&2, R.Record>:
  match hit:
    case True{}:
      Some{rec}
    case False{}:
      kept

# what a line gave when it is a record with the id, else what was kept: over
# a batch's lines, the last record with the id, a removal too
def Ids.kept(id: String, got: Maybe<&2, R.Record>, kept: Maybe<&2, R.Record>) -> Maybe<&2, R.Record>:
  match got:
    case None{}:
      kept
    case Some{+rec}:
      Ids.kept.if(String.eq(L.Live.id(rec), id), rec, kept)

# what an id's last record says is current: it, or none when it is a removal
def Ids.current(+rec: R.Record) -> Maybe<&2, R.Record>:
  Bool.pick(Maybe<&2, R.Record>, L.Live.gone(rec), None{}, Some{rec})

# what the last record found with an id says is current, if one was
def Ids.now(got: Maybe<&2, R.Record>) -> Maybe<&2, R.Record>:
  match got:
    case None{}:
      None{}
    case Some{rec}:
      Ids.current(rec)

# rec when it is the source's
def Ids.own.if(mine: Bool, rec: R.Record) -> Maybe<&2, R.Record>:
  match mine:
    case True{}:
      Some{rec}
    case False{}:
      None{}

# the record got when there is one and it is of the source named
def Ids.own(named: String, got: Maybe<&2, R.Record>) -> Maybe<&2, R.Record>:
  match got:
    case None{}:
      None{}
    case Some{+rec}:
      Ids.own.if(String.eq(S.Shard.src(rec), named), rec)

# what the last record found with an id that names the source src, or none,
# says is the one to show: none when it is of another source, for the one
# named may hold the id still
def Ids.sure(src: Maybe<&2, String>, got: Maybe<&2, R.Record>) -> Maybe<&2, R.Record>:
  match src:
    case None{}:
      Ids.now(got)
    case Some{named}:
      Ids.now(Ids.own(named, got))

# rec ahead of the others when it has the id
def Ids.more.if(hit: Bool, rec: R.Record, kept: List<&2, R.Record>) -> List<&2, R.Record>:
  match hit:
    case True{}:
      rec <> kept
    case False{}:
      kept

# what a line gave ahead of the others when it is a record with the id: over
# a batch's lines, all its records with the id, removals too, the last first
def Ids.more(id: String, got: Maybe<&2, R.Record>, kept: List<&2, R.Record>) -> List<&2, R.Record>:
  match got:
    case None{}:
      kept
    case Some{+rec}:
      Ids.more.if(String.eq(L.Live.id(rec), id), rec, kept)

# the batches to go through once more, all those asked, when a last record was
# found and is not to be shown: none when the log has no record with the id
def Ids.again(got: Maybe<&2, R.Record>, asks: List<&2, Asked>) -> List<&2, Asked>:
  match got:
    case None{}:
      []
    case Some{_rec}:
      asks

# --- many ids at once ---

# the numbers of records' ids, in order
def Ids.keys(xs: List<&2, R.Record>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      []
    case Con{x, rest}:
      Ids.key(L.Live.id(x)) <> Ids.keys(rest)

# whether a number is one of keys
def Ids.wanted(+key: U32, keys: List<&2, U32>) -> Bool:
  match keys:
    case Nil{}:
      False{}
    case Con{one, rest}:
      Bool.or(U32.is_eq(one, key), Ids.wanted(key, rest))

# key ahead of rest when it is on the shelf
def Ids.shelved.put(on: Bool, key: U32, rest: List<&2, U32>) -> List<&2, U32>:
  match on:
    case True{}:
      key <> rest
    case False{}:
      rest

# those of keys whose notes are on the shelf, in order
def Ids.shelved(+shelf: U32, keys: List<&2, U32>) -> List<&2, U32>:
  match keys:
    case Nil{}:
      []
    case Con{+key, rest}:
      Ids.shelved.put(U32.is_eq(Ids.shelf(key), shelf), key, Ids.shelved(shelf, rest))

# shelf ahead of the others unless it is one of them
def Ids.homes.put(there: Bool, shelf: U32, rest: List<&2, U32>) -> List<&2, U32>:
  match there:
    case True{}:
      rest
    case False{}:
      shelf <> rest

# one more shelf
def Ids.homes.add(+shelf: U32, +rest: List<&2, U32>) -> List<&2, U32>:
  Ids.homes.put(Ids.wanted(shelf, rest), shelf, rest)

# the shelves the notes of keys are on, each once
def Ids.homes(keys: List<&2, U32>) -> List<&2, U32>:
  match keys:
    case Nil{}:
      []
    case Con{key, rest}:
      Ids.homes.add(Ids.shelf(key), Ids.homes(rest))

# the notes whose number is one of keys, in order
def Ids.sift.notes(notes: List<&2, Note>, +keys: List<&2, U32>) -> List<&2, Note>:
  match notes:
    case Nil{}:
      []
    case Con{Note{+key, num, off}, rest}:
      Ids.mine.put(Ids.wanted(key, keys), Note{key, num, off}, Ids.sift.notes(rest, keys))

# a line's first word read as a number, and what comes after its first space,
# none when it has no space
type Opened is Data:
  Opened{key: U32, rest: Maybe<&2, String>}

# a line from line on opened, acc being the number of the digits before it, and
# end whether the character before it was the first space
def Ids.open(line: String, end: Bool, +acc: U32) -> Opened:
  match line end:
    case rest True{}:
      Opened{acc, Some{rest}}
    case SNil{} False{}:
      Opened{acc, None{}}
    case SCon{+chr, rest} False{}:
      +space = Char.is_eq(chr, ' ')
      Ids.open(rest, space,
        Bool.pick(U32, space, acc, U32.add(U32.mul(acc, 10), U32.sub(Char.to_u32(chr), 48))))

# the lines of a file gone through so far: the notes kept, the last first,
# and whether the last line, "end", has come; or a line that is no note
type Sifted is Data:
  Sifting{kept: List<&2, Note>}
  Ended{kept: List<&2, Note>}
  Broken{}

# a note kept ahead of the others, or broken when a number is none
def Ids.sift.note(key: U32, num: Maybe<&2, U32>, off: Maybe<&2, U32>, kept: List<&2, Note>) -> Sifted:
  match num off:
    case Some{n} Some{o}:
      Sifting{Note{key, n, o} <> kept}
    case _ _:
      Broken{}

# the note of a number and the two words after it kept
def Ids.sift.of(key: U32, words: List<&2, String>, kept: List<&2, Note>) -> Sifted:
  match words:
    case Con{num, Con{off, Nil{}}}:
      Ids.sift.note(key, U32.read(num), U32.read(off), kept)
    case _:
      Broken{}

# the note of a line kept when it is wanted
def Ids.sift.put(want: Bool, key: U32, words: String, kept: List<&2, Note>) -> Sifted:
  match want:
    case True{}:
      Ids.sift.of(key, String.split(words, ' '), kept)
    case False{}:
      Sifting{kept}

# the note an opened line says kept when its number is wanted: the line is
# read further only then
def Ids.sift.line(line: Opened, keys: List<&2, U32>, kept: List<&2, Note>) -> Sifted:
  match line:
    case Opened{_key, None{}}:
      Broken{}
    case Opened{+key, Some{words}}:
      Ids.sift.put(Ids.wanted(key, keys), key, words, kept)

# the last line, or one of a note
def Ids.sift.at(end: Bool, line: String, keys: List<&2, U32>, kept: List<&2, Note>) -> Sifted:
  match end:
    case True{}:
      Ended{kept}
    case False{}:
      Ids.sift.line(Ids.open(line, False{}, 0), keys, kept)

# the same of a line's first character and the others: only a line that
# begins as "end" does is looked at twice
def Ids.sift.from(end: Bool, chr: Char, others: String, keys: List<&2, U32>, kept: List<&2, Note>) -> Sifted:
  match end others:
    case True{} +more:
      Ids.sift.at(String.eq(more, "nd"), SCon{chr, more}, keys, kept)
    case False{} more:
      Ids.sift.at(False{}, SCon{chr, more}, keys, kept)

# one more line; nothing after the last line counts
def Ids.sift.step(st: Sifted, line: String, keys: List<&2, U32>) -> Sifted:
  match st line:
    case Sifting{_kept} SNil{}:
      Broken{}
    case Sifting{kept} SCon{+chr, others}:
      Ids.sift.from(Char.is_eq(chr, 'e'), chr, others, keys, kept)
    case Ended{kept} _:
      Ended{kept}
    case Broken{} _:
      Broken{}

# the lines gone through one after the other
def Ids.sift.go(lines: List<&2, String>, +keys: List<&2, U32>, st: Sifted) -> Sifted:
  match lines:
    case Nil{}:
      st
    case Con{line, rest}:
      Ids.sift.go(rest, keys, Ids.sift.step(st, line, keys))

# the notes kept, in order, or none when the last line did not come
def Ids.sift.done(st: Sifted) -> Maybe<&2, List<&2, Note>>:
  match st:
    case Sifting{_kept}:
      None{}
    case Ended{kept}:
      Some{List.reverse(&2, Note, kept)}
    case Broken{}:
      None{}

# of the notes of a file, those whose number is one of keys: what
# Ids.sift.notes leaves of Ids.read, without reading the others' lines
# further than their number; or none when it is not there or is cut short
def Ids.sift(text: String, keys: List<&2, U32>) -> Maybe<&2, List<&2, Note>>:
  Ids.sift.done(Ids.sift.go(String.lines(text), keys, Sifting{[]}))

# notes ahead of more, or none when either is lost
def Ids.join(notes: Maybe<&2, List<&2, Note>>, more: Maybe<&2, List<&2, Note>>) -> Maybe<&2, List<&2, Note>>:
  match notes more:
    case Some{ns} Some{ms}:
      Some{List.append(&2, Note, ns, ms)}
    case _ _:
      None{}

# --- whether the notes will do ---

# the last batch noted
def Ids.covered(known: Known) -> U32:
  match known:
    case Known{covered, _notes}:
      covered

# how many lines are read one by one rather than a source's shards
def Ids.few() -> Nat:
  1000n

# known when it will do
def Ids.enough.if(enough: Bool, known: Known) -> Maybe<&2, Known>:
  match enough:
    case True{}:
      Some{known}
    case False{}:
      None{}

# what the notes tell when they are of the whole log, left batches being
# after the last noted, and few enough to read the lines they name
def Ids.enough(known: Known, left: U32) -> Maybe<&2, Known>:
  match known:
    case Known{covered, +notes}:
      Ids.enough.if(Bool.and(U32.is_eq(left, 0), Nat.is_lt(List.length(&2, Note, notes), Ids.few())),
        Known{covered, notes})
