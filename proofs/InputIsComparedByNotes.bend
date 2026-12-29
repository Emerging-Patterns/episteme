# proofs of laws/InputIsComparedByNotes.bend
import Base
import ../src/record.bend as R
import ../src/shard.bend as S
import ../src/live.bend as L
import ../src/ids.bend as I
import ../src/intake.bend as N
import ../laws/InputIsComparedByNotes.bend as Laws
import ../laws/ShowFindsAnyId.bend as F
import ../laws/ShowReadsOneSource.bend as SR
import ../laws/RecordsInputChanges.bend as RC
import ../laws/defs/CurrentRecords.bend as D1
import ../laws/defs/InputRecords.bend as D2
import ./ShardsCoverEveryParagraph.bend as P5
import ./ShardsGiveBackRecords.bend as P6
import ./QuestionsRunWhileIngestWrites.bend as P1
import ./ShowFindsAnyId.bend as P2
import ./ShowReadsOneSource.bend as P3
import ./RecordsInputChanges.bend as P4
import ./lemmas/BoolFacts.bend as M1
import ./lemmas/PackingSteps.bend as P7
import ./lemmas/CurrentFacts.bend as M2
import ./lemmas/TextOrder.bend as M3

# --- a line opened ---

# what a maybe holds, or else
def held(-A: Data, m: Maybe<&2, A>, else: A) -> A:
  match m:
    case None{}:
      else
    case Some{val}:
      val

# whether a maybe holds something
def told(-A: Data, m: Maybe<&2, A>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{_val}:
      True{}

# nothing is not something
def none_some(-A: Data, -val: A, e: {None{} == Some{val} : Maybe<&2, A>}) -> Empty:
  M1.clash(%e : {False{} == told(A, _) : Bool}
    {==})

# the same held
def some_eq(-A: Data, -a: A, -b: A, e: {Some{a} == Some{b} : Maybe<&2, A>}) -> {a == b : A}:
  %e : {a == held(A, _, a) : A}
  {==}

# a line opened gives the number of its first word and the words after it
def opens(got: I.Opened, +num: U32, ws: List<&2, String>) -> Type:
  match got:
    case I.Opened{key, None{}}:
      Pair({key == num : U32}, {ws == [] : List<&2, String>})
    case I.Opened{key, Some{rest}}:
      Pair({key == num : U32}, {String.split(rest, ' ') == ws : List<&2, String>})

# the first word of words read on from acc is the number num, ws after it
def reads(words: List<&2, String>, acc: U32, +num: U32, +ws: List<&2, String>) -> Type:
  match words:
    case Nil{}:
      Empty
    case Con{word, rest}:
      Pair({U32.read.go(word, acc) == Some{num} : Maybe<&2, U32>}, {rest == ws : List<&2, String>})

# a digit that was read left the number as it is made
def read_on(
  ok: Bool,
  word: String,
  -next: U32,
  -num: U32,
  e: {U32.read.if(word, next, ok) == Some{num} : Maybe<&2, U32>}
) -> {U32.read.go(word, next) == Some{num} : Maybe<&2, U32>}:
  match ok:
    case True{}:
      e
    case False{}:
      Empty.absurd({U32.read.go(word, next) == Some{num} : Maybe<&2, U32>}, none_some(U32, num, e))

# a character ahead of words read as one more digit leaves the rest to read
def reads_push(
  words: List<&2, String>,
  +code: U32,
  +acc: U32,
  +num: U32,
  +ws: List<&2, String>,
  h: reads(String.split.push(Chr{code}, words), acc, num, ws),
  some: {List.is_empty(&2, String, words) == False{} : Bool}
) -> reads(words, U32.add(U32.mul(acc, 10), U32.sub(code, 48)), num, ws):
  match words:
    case Nil{}:
      Empty.absurd(reads([], U32.add(U32.mul(acc, 10), U32.sub(code, 48)), num, ws),
        M1.clash(Equal.sym(Bool, True{}, False{}, some)))
    case Con{word, rest}:
      match h:
        case (r, w):
          (read_on(U32.is_eq(U32.div(U32.add(U32.mul(acc, 10), U32.sub(code, 48)), 10), acc), word,
            U32.add(U32.mul(acc, 10), U32.sub(code, 48)), num, r), w)

# a word pushed on is there
def push_some(
  chr: Char,
  words: List<&2, String>
) ->{List.is_empty(&2, String, String.split.push(chr, words)) == False{} : Bool}:
  match words:
    case Nil{}:
      {==}
    case Con{word, rest}:
      {==}

# a text has a word at least
def fin_some(
  cut: Bool,
  chr: Char,
  words: List<&2, String>
) -> {List.is_empty(&2, String, String.split.fin(chr, words, cut)) == False{} : Bool}:
  match cut:
    case True{}:
      {==}
    case False{}:
      push_some(chr, words)

def split_some(text: String, +sep: Char) -> {List.is_empty(&2, String, String.split(text, sep)) == False{} : Bool}:
  match text:
    case SNil{}:
      {==}
    case SCon{+chr, rest}:
      fin_some(Char.is_eq(chr, sep), chr, String.split(rest, sep))

# what opens as a number and words opens as the number told the same
def opens_as(
  got: I.Opened,
  -a: U32,
  +b: U32,
  +ws: List<&2, String>,
  e: {a == b : U32},
  h: opens(got, a, ws)
) -> opens(got, b, ws):
  %e : opens(got, _, ws)
  h

# a line opened from line on, acc the number so far, when its first word reads
# on from acc as num, gives num and the words after it
law open_split:
  for line: String
  for +acc: U32
  for +num: U32
  for +ws: List<&2, String>
  for h: reads(String.split(line, ' '), acc, num, ws)
  opens(I.Ids.open(line, False{}, acc), num, ws)

# after the space nothing is read on
def open_rest(line: String, -acc: U32) -> {I.Ids.open(line, True{}, acc) == I.Opened{acc, Some{line}} : I.Opened}:
  match line:
    case SNil{}:
      {==}
    case SCon{chr, rest}:
      {==}

# what the characters after a digit open as
def Opens(+code: U32, +rest: String, +acc: U32, +num: U32, +ws: List<&2, String>) -> Type:
  reads(String.split(rest, ' '), U32.add(U32.mul(acc, 10), U32.sub(code, 48)), num, ws)
    -> opens(I.Ids.open(rest, False{}, U32.add(U32.mul(acc, 10), U32.sub(code, 48))), num, ws)

# the step of open_split, space whether the character is one
def open_step(
  space: Bool,
  +code: U32,
  +rest: String,
  +acc: U32,
  +num: U32,
  +ws: List<&2, String>,
  h: reads(String.split.fin(Chr{code}, String.split(rest, ' '), space), acc, num, ws),
  next: Opens(code, rest, acc, num, ws)
) -> opens(I.Ids.open(rest, space, Bool.pick(U32, space, acc, U32.add(U32.mul(acc, 10), U32.sub(code, 48)))), num, ws):
  match space:
    case True{}:
      match h:
        case (r, w):
          %Equal.sym(I.Opened, I.Ids.open(rest, True{}, acc), I.Opened{acc, Some{rest}}, open_rest(rest, acc))
            : opens(_, num, ws)
          (some_eq(U32, acc, num, r), w)
    case False{}:
      next(reads_push(String.split(rest, ' '), code, acc, num, ws, h, split_some(rest, ' ')))

def open_split(line, acc, num, ws, h):
  match line:
    case SNil{}:
      match h:
        case (r, w):
          (some_eq(U32, acc, num, r), Equal.sym(List<&2, String>, [], ws, w))
    case SCon{Chr{+code}, +rest}:
      open_step(Char.is_eq(Chr{code}, ' '), code, rest, acc, num, ws, h,
        r => open_split(rest, U32.add(U32.mul(acc, 10), U32.sub(code, 48)), num, ws, r))

# --- the notes of a line ---

# the number a line's words begin with, 0 when it is none
def first(words: List<&2, String>) -> U32:
  match words:
    case Nil{}:
      0
    case Con{word, _rest}:
      held(U32, U32.read(word), 0)

# the words after the first
def after(words: List<&2, String>) -> List<&2, String>:
  match words:
    case Nil{}:
      []
    case Con{_word, rest}:
      rest

# a word read as a number is read on from 0
def read_go(
  word: String,
  -num: U32,
  e: {U32.read(word) == Some{num} : Maybe<&2, U32>}
) -> {U32.read.go(word, 0) == Some{num} : Maybe<&2, U32>}:
  match word:
    case SNil{}:
      Empty.absurd({U32.read.go("", 0) == Some{num} : Maybe<&2, U32>}, none_some(U32, num, e))
    case SCon{chr, rest}:
      e

# a first word that is a number is the one the words begin with
def read_first(
  got: Maybe<&2, U32>,
  +word: String,
  +num: Maybe<&2, U32>,
  +off: Maybe<&2, U32>,
  +rest: Maybe<&2, List<&2, I.Note>>,
  -ns: List<&2, I.Note>,
  eg: {U32.read(word) == got : Maybe<&2, U32>},
  e: {I.Ids.read.note(got, num, off, rest) == Some{ns} : Maybe<&2, List<&2, I.Note>>}
) -> {U32.read.go(word, 0) == Some{held(U32, got, 0)} : Maybe<&2, U32>}:
  match got:
    case None{}:
      Empty.absurd({U32.read.go(word, 0) == Some{0} : Maybe<&2, U32>}, none_some(List<&2, I.Note>, ns, e))
    case Some{+key}:
      read_go(word, key, eg)

# the words of a line that is a note read from its first
def reads_first(
  words: List<&2, String>,
  +rest: Maybe<&2, List<&2, I.Note>>,
  -ns: List<&2, I.Note>,
  e: {I.Ids.read.of(words, rest) == Some{ns} : Maybe<&2, List<&2, I.Note>>}
) -> reads(words, 0, first(words), after(words)):
  match words:
    case Con{+word, Con{+num, Con{+off, Nil{}}}}:
      (read_first(U32.read(word), word, U32.read(num), U32.read(off), rest, ns, {==}, e), {==})
    case Nil{}:
      Empty.absurd(Empty, none_some(List<&2, I.Note>, ns, e))
    case Con{+word, Nil{}}:
      Empty.absurd(reads([word], 0, first([word]), []), none_some(List<&2, I.Note>, ns, e))
    case Con{+word, Con{+num, Nil{}}}:
      Empty.absurd(reads([word, num], 0, first([word, num]), [num]), none_some(List<&2, I.Note>, ns, e))
    case Con{+word, Con{+num, Con{+off, Con{+more, +others}}}}:
      Empty.absurd(reads(word <> num <> off <> more <> others, 0, first([word]), num <> off <> more <> others),
        none_some(List<&2, I.Note>, ns, e))

# what the lines after a line give, whatever was kept before them
def Goes(+rest: List<&2, String>, +keys: List<&2, U32>) -> Type:
  @+kept: List<&2, I.Note> -> @+ms: List<&2, I.Note>
    -> {I.Ids.read.go(rest) == Some{ms} : Maybe<&2, List<&2, I.Note>>}
    -> {I.Ids.sift.done(I.Ids.sift.go(rest, keys, I.Sifting{kept}))
      == Some{List.reverse.go(&2, I.Note, kept, I.Ids.sift.notes(ms, keys))} : Maybe<&2, List<&2, I.Note>>}

# a note is kept when it is wanted, and what follows goes on
def wanted_step(
  want: Bool,
  +key: U32,
  +num: U32,
  +off: U32,
  +text: String,
  +wn: String,
  +wo: String,
  +ms: List<&2, I.Note>,
  +rest: List<&2, String>,
  +keys: List<&2, U32>,
  +kept: List<&2, I.Note>,
  w: {String.split(text, ' ') == [wn, wo] : List<&2, String>},
  en: {U32.read(wn) == Some{num} : Maybe<&2, U32>},
  eo: {U32.read(wo) == Some{off} : Maybe<&2, U32>},
  er: {I.Ids.read.go(rest) == Some{ms} : Maybe<&2, List<&2, I.Note>>},
  ih: Goes(rest, keys)
) -> {I.Ids.sift.done(I.Ids.sift.go(rest, keys, I.Ids.sift.put(want, key, text, kept)))
    == Some{List.reverse.go(&2, I.Note, kept, I.Ids.mine.put(want, I.Note{key, num, off},
      I.Ids.sift.notes(ms, keys)))} : Maybe<&2, List<&2, I.Note>>}:
  match want:
    case False{}:
      ih(kept)(ms)(er)
    case True{}:
      %Equal.sym(List<&2, String>, String.split(text, ' '), [wn, wo], w)
        : {I.Ids.sift.done(I.Ids.sift.go(rest, keys, I.Ids.sift.of(key, _, kept)))
          == Some{List.reverse.go(&2, I.Note, kept, I.Note{key, num, off} <> I.Ids.sift.notes(ms, keys))}
          : Maybe<&2, List<&2, I.Note>>}
      %Equal.sym(Maybe<&2, U32>, U32.read(wn), Some{num}, en)
        : {I.Ids.sift.done(I.Ids.sift.go(rest, keys, I.Ids.sift.note(key, _, U32.read(wo), kept)))
          == Some{List.reverse.go(&2, I.Note, kept, I.Note{key, num, off} <> I.Ids.sift.notes(ms, keys))}
          : Maybe<&2, List<&2, I.Note>>}
      %Equal.sym(Maybe<&2, U32>, U32.read(wo), Some{off}, eo)
        : {I.Ids.sift.done(I.Ids.sift.go(rest, keys, I.Ids.sift.note(key, Some{num}, _, kept)))
          == Some{List.reverse.go(&2, I.Note, kept, I.Note{key, num, off} <> I.Ids.sift.notes(ms, keys))}
          : Maybe<&2, List<&2, I.Note>>}
      ih(I.Note{key, num, off} <> kept)(ms)(er)

# what is claimed of the lines from one on: that line opened as got, and rest
# after it
def Lined(
  got: I.Opened,
  rest: List<&2, String>,
  keys: List<&2, U32>,
  +kept: List<&2, I.Note>,
  ns: List<&2, I.Note>
) -> Type:
  +ks = keys
  {I.Ids.sift.done(I.Ids.sift.go(rest, ks, I.Ids.sift.line(got, ks, kept)))
    == Some{List.reverse.go(&2, I.Note, kept, I.Ids.sift.notes(ns, ks))} : Maybe<&2, List<&2, I.Note>>}

# a line that opens as the note does
def open_note(
  got: I.Opened,
  +key: U32,
  +num: U32,
  +off: U32,
  +wn: String,
  +wo: String,
  +ms: List<&2, I.Note>,
  +rest: List<&2, String>,
  +keys: List<&2, U32>,
  +kept: List<&2, I.Note>,
  o: opens(got, key, [wn, wo]),
  en: {U32.read(wn) == Some{num} : Maybe<&2, U32>},
  eo: {U32.read(wo) == Some{off} : Maybe<&2, U32>},
  er: {I.Ids.read.go(rest) == Some{ms} : Maybe<&2, List<&2, I.Note>>},
  ih: Goes(rest, keys)
) -> Lined(got, rest, keys, kept, I.Note{key, num, off} <> ms):
  match got:
    case I.Opened{+at, None{}}:
      match o:
        case (_k, w):
          Empty.absurd(Lined(I.Opened{at, None{}}, rest, keys, kept, I.Note{key, num, off} <> ms),
            M1.clash(%w : {False{} == List.is_empty(&2, String, _) : Bool}
              {==}))
    case I.Opened{+at, Some{+text}}:
      match o:
        case (k, w):
          %Equal.sym(U32, at, key, k)
            : Lined(I.Opened{_, Some{text}}, rest, keys, kept, I.Note{key, num, off} <> ms)
          wanted_step(I.Ids.wanted(key, keys), key, num, off, text, wn, wo, ms, rest, keys, kept, w, en, eo, er, ih)

# the numbers of a line that is a note, read
def nums_note(
  k: Maybe<&2, U32>,
  n: Maybe<&2, U32>,
  o: Maybe<&2, U32>,
  r: Maybe<&2, List<&2, I.Note>>,
  +got: I.Opened,
  +wn: String,
  +wo: String,
  +rest: List<&2, String>,
  +keys: List<&2, U32>,
  +kept: List<&2, I.Note>,
  +ns: List<&2, I.Note>,
  e: {I.Ids.read.note(k, n, o, r) == Some{ns} : Maybe<&2, List<&2, I.Note>>},
  p: opens(got, held(U32, k, 0), [wn, wo]),
  en: {U32.read(wn) == n : Maybe<&2, U32>},
  eo: {U32.read(wo) == o : Maybe<&2, U32>},
  er: {I.Ids.read.go(rest) == r : Maybe<&2, List<&2, I.Note>>},
  ih: Goes(rest, keys)
) -> Lined(got, rest, keys, kept, ns):
  match k n o r:
    case Some{+key} Some{+num} Some{+off} Some{+ms}:
      %some_eq(List<&2, I.Note>, I.Note{key, num, off} <> ms, ns, e) : Lined(got, rest, keys, kept, _)
      open_note(got, key, num, off, wn, wo, ms, rest, keys, kept, p, en, eo, er, ih)
    case None{} _ _ _:
      Empty.absurd(Lined(got, rest, keys, kept, ns), none_some(List<&2, I.Note>, ns, e))
    case Some{_k} None{} _ _:
      Empty.absurd(Lined(got, rest, keys, kept, ns), none_some(List<&2, I.Note>, ns, e))
    case Some{_k} Some{_n} None{} _:
      Empty.absurd(Lined(got, rest, keys, kept, ns), none_some(List<&2, I.Note>, ns, e))
    case Some{_k} Some{_n} Some{_o} None{}:
      Empty.absurd(Lined(got, rest, keys, kept, ns), none_some(List<&2, I.Note>, ns, e))

# a line's words, read as a note
def words_note(
  words: List<&2, String>,
  +got: I.Opened,
  +rest: List<&2, String>,
  +keys: List<&2, U32>,
  +kept: List<&2, I.Note>,
  +ns: List<&2, I.Note>,
  e: {I.Ids.read.of(words, I.Ids.read.go(rest)) == Some{ns} : Maybe<&2, List<&2, I.Note>>},
  p: opens(got, first(words), after(words)),
  ih: Goes(rest, keys)
) -> Lined(got, rest, keys, kept, ns):
  match words:
    case Con{+word, Con{+num, Con{+off, Nil{}}}}:
      nums_note(U32.read(word), U32.read(num), U32.read(off), I.Ids.read.go(rest), got, num, off, rest, keys, kept,
        ns, e, p, {==}, {==}, {==}, ih)
    case Nil{}:
      Empty.absurd(Lined(got, rest, keys, kept, ns), none_some(List<&2, I.Note>, ns, e))
    case Con{_word, Nil{}}:
      Empty.absurd(Lined(got, rest, keys, kept, ns), none_some(List<&2, I.Note>, ns, e))
    case Con{_word, Con{_num, Nil{}}}:
      Empty.absurd(Lined(got, rest, keys, kept, ns), none_some(List<&2, I.Note>, ns, e))
    case Con{_word, Con{_num, Con{_off, Con{_more, _others}}}}:
      Empty.absurd(Lined(got, rest, keys, kept, ns), none_some(List<&2, I.Note>, ns, e))

# --- the lines of a file ---

# the first character tells apart only what the whole line does
def from_eq(
  c: Bool,
  +chr: Char,
  +others: String,
  +keys: List<&2, U32>,
  +kept: List<&2, I.Note>,
  e: {Char.is_eq(chr, 'e') == c : Bool}
) -> {I.Ids.sift.from(c, chr, others, keys, kept)
    == I.Ids.sift.at(String.eq(SCon{chr, others}, "end"), SCon{chr, others}, keys, kept) : I.Sifted}:
  match c:
    case True{}:
      %Equal.sym(Bool, Char.is_eq(chr, 'e'), True{}, e)
        : {I.Ids.sift.at(String.eq(others, "nd"), SCon{chr, others}, keys, kept)
          == I.Ids.sift.at(String.eq.go(others, "nd", _), SCon{chr, others}, keys, kept) : I.Sifted}
      {==}
    case False{}:
      %Equal.sym(Bool, Char.is_eq(chr, 'e'), False{}, e)
        : {I.Ids.sift.at(False{}, SCon{chr, others}, keys, kept)
          == I.Ids.sift.at(String.eq.go(others, "nd", _), SCon{chr, others}, keys, kept) : I.Sifted}
      {==}

# nothing after the last line counts
law after_end:
  for lines: List<&2, String>
  for +keys: List<&2, U32>
  for +kept: List<&2, I.Note>
  {I.Ids.sift.go(lines, keys, I.Ended{kept}) == I.Ended{kept} : I.Sifted}

def after_end(lines, keys, kept):
  match lines:
    case Nil{}:
      {==}
    case Con{line, rest}:
      after_end(rest, keys, kept)

# a line is the last, or a note's
def end_step(
  end: Bool,
  +line: String,
  +rest: List<&2, String>,
  +keys: List<&2, U32>,
  +kept: List<&2, I.Note>,
  +ns: List<&2, I.Note>,
  +e: {I.Ids.read.at(end, line, _u => I.Ids.read.go(rest)) == Some{ns} : Maybe<&2, List<&2, I.Note>>},
  ih: Goes(rest, keys)
) -> {I.Ids.sift.done(I.Ids.sift.go(rest, keys, I.Ids.sift.at(end, line, keys, kept)))
    == Some{List.reverse.go(&2, I.Note, kept, I.Ids.sift.notes(ns, keys))} : Maybe<&2, List<&2, I.Note>>}:
  match end:
    case True{}:
      %Equal.sym(I.Sifted, I.Ids.sift.go(rest, keys, I.Ended{kept}), I.Ended{kept}, after_end(rest, keys, kept))
        : {I.Ids.sift.done(_) == Some{List.reverse.go(&2, I.Note, kept, I.Ids.sift.notes(ns, keys))}
          : Maybe<&2, List<&2, I.Note>>}
      %some_eq(List<&2, I.Note>, [], ns, e)
        : {Some{List.reverse(&2, I.Note, kept)} == Some{List.reverse.go(&2, I.Note, kept, I.Ids.sift.notes(_, keys))}
          : Maybe<&2, List<&2, I.Note>>}
      {==}
    case False{}:
      words_note(String.split(line, ' '), I.Ids.open(line, False{}, 0), rest, keys, kept, ns, e,
        open_split(line, 0, first(String.split(line, ' ')), after(String.split(line, ' ')),
          reads_first(String.split(line, ' '), I.Ids.read.go(rest), ns, e)), ih)

# the lines gone through give the notes that are wanted, after those kept
law go_reads:
  for lines: List<&2, String>
  for +keys: List<&2, U32>
  for +kept: List<&2, I.Note>
  for +ns: List<&2, I.Note>
  for e: {I.Ids.read.go(lines) == Some{ns} : Maybe<&2, List<&2, I.Note>>}
  {I.Ids.sift.done(I.Ids.sift.go(lines, keys, I.Sifting{kept}))
    == Some{List.reverse.go(&2, I.Note, kept, I.Ids.sift.notes(ns, keys))} : Maybe<&2, List<&2, I.Note>>}

def go_reads(lines, keys, kept, ns, e):
  match lines:
    case Nil{}:
      Empty.absurd({None{} == Some{List.reverse.go(&2, I.Note, kept, I.Ids.sift.notes(ns, keys))}
        : Maybe<&2, List<&2, I.Note>>}, none_some(List<&2, I.Note>, ns, e))
    case Con{SNil{}, +rest}:
      Empty.absurd({I.Ids.sift.done(I.Ids.sift.go(rest, keys, I.Broken{}))
        == Some{List.reverse.go(&2, I.Note, kept, I.Ids.sift.notes(ns, keys))} : Maybe<&2, List<&2, I.Note>>},
        none_some(List<&2, I.Note>, ns, e))
    case Con{SCon{+chr, +others}, +rest}:
      %Equal.sym(I.Sifted, I.Ids.sift.from(Char.is_eq(chr, 'e'), chr, others, keys, kept),
        I.Ids.sift.at(String.eq(SCon{chr, others}, "end"), SCon{chr, others}, keys, kept),
        from_eq(Char.is_eq(chr, 'e'), chr, others, keys, kept, {==}))
        : {I.Ids.sift.done(I.Ids.sift.go(rest, keys, _))
          == Some{List.reverse.go(&2, I.Note, kept, I.Ids.sift.notes(ns, keys))} : Maybe<&2, List<&2, I.Note>>}
      end_step(String.eq(SCon{chr, others}, "end"), SCon{chr, others}, rest, keys, kept, ns, e,
        ks => ms => er => go_reads(rest, keys, ks, ms, er))

def Laws.sift_reads(text, keys, ns, e):
  go_reads(String.lines(text), keys, [], ns, e)

# --- a file cut short ---

# the last line has not come
def going(st: I.Sifted) -> Type:
  match st:
    case I.Sifting{_kept}:
      Unit
    case I.Ended{_kept}:
      Empty
    case I.Broken{}:
      Unit

# nor does it with two numbers
def note_going(
  +key: U32,
  num: Maybe<&2, U32>,
  off: Maybe<&2, U32>,
  kept: List<&2, I.Note>
) -> going(I.Ids.sift.note(key, num, off, kept)):
  match num off:
    case Some{n} Some{o}:
      Unit{}
    case None{} _:
      Unit{}
    case Some{n} None{}:
      Unit{}

# nor with words
def of_going(+key: U32, words: List<&2, String>, kept: List<&2, I.Note>) -> going(I.Ids.sift.of(key, words, kept)):
  match words:
    case Con{num, Con{off, Nil{}}}:
      note_going(key, U32.read(num), U32.read(off), kept)
    case Nil{}:
      Unit{}
    case Con{_num, Nil{}}:
      Unit{}
    case Con{_num, Con{_off, Con{_more, _others}}}:
      Unit{}

# nor with a line, wanted or not
def put_going(
  want: Bool,
  +key: U32,
  text: String,
  kept: List<&2, I.Note>
) -> going(I.Ids.sift.put(want, key, text, kept)):
  match want:
    case True{}:
      of_going(key, String.split(text, ' '), kept)
    case False{}:
      Unit{}

# nor with a line opened
def line_going(
  got: I.Opened,
  +keys: List<&2, U32>,
  kept: List<&2, I.Note>
) -> going(I.Ids.sift.line(got, keys, kept)):
  match got:
    case I.Opened{_key, None{}}:
      Unit{}
    case I.Opened{+key, Some{text}}:
      put_going(I.Ids.wanted(key, keys), key, text, kept)

# nor with one that is not "end"
def at_going(
  end: Bool,
  +line: String,
  +keys: List<&2, U32>,
  kept: List<&2, I.Note>,
  e: {end == False{} : Bool}
) -> going(I.Ids.sift.at(end, line, keys, kept)):
  match end:
    case True{}:
      Empty.absurd(Empty, M1.clash(Equal.sym(Bool, True{}, False{}, e)))
    case False{}:
      line_going(I.Ids.open(line, False{}, 0), keys, kept)

# nor whatever came before
def step_going(
  st: I.Sifted,
  line: String,
  +keys: List<&2, U32>,
  h: going(st),
  e: {String.eq(line, "end") == False{} : Bool}
) -> going(I.Ids.sift.step(st, line, keys)):
  match st line:
    case I.Sifting{_kept} SNil{}:
      Unit{}
    case I.Sifting{+kept} SCon{+chr, +others}:
      %Equal.sym(I.Sifted, I.Ids.sift.from(Char.is_eq(chr, 'e'), chr, others, keys, kept),
        I.Ids.sift.at(String.eq(SCon{chr, others}, "end"), SCon{chr, others}, keys, kept),
        from_eq(Char.is_eq(chr, 'e'), chr, others, keys, kept, {==})) : going(_)
      at_going(String.eq(SCon{chr, others}, "end"), SCon{chr, others}, keys, kept, e)
    case I.Ended{kept} line2:
      Empty.absurd(going(I.Ids.sift.step(I.Ended{kept}, line2, keys)), h)
    case I.Broken{} SNil{}:
      Unit{}
    case I.Broken{} SCon{_chr, _others}:
      Unit{}

# nothing is told when the last line did not come
def going_none(st: I.Sifted, h: going(st)) -> {I.Ids.sift.done(st) == None{} : Maybe<&2, List<&2, I.Note>>}:
  match st:
    case I.Sifting{_kept}:
      {==}
    case I.Ended{kept}:
      Empty.absurd({Some{List.reverse(&2, I.Note, kept)} == None{} : Maybe<&2, List<&2, I.Note>>}, h)
    case I.Broken{}:
      {==}

# lines without "end" never end
law go_going:
  for lines: List<&2, String>
  for +keys: List<&2, U32>
  for +st: I.Sifted
  for h: going(st)
  for +e: {Laws.ended(lines) == False{} : Bool}
  going(I.Ids.sift.go(lines, keys, st))

def go_going(lines, keys, st, h, e):
  match lines:
    case Nil{}:
      h
    case Con{+line, +rest}:
      go_going(rest, keys, I.Ids.sift.step(st, line, keys),
        step_going(st, line, keys, h, M2.or_fl(String.eq(line, "end"), Laws.ended(rest), e)),
        M2.or_fr(String.eq(line, "end"), Laws.ended(rest), e))

def Laws.sift_needs_the_end(text, keys, e):
  going_none(I.Ids.sift.go(String.lines(text), keys, I.Sifting{[]}),
    go_going(String.lines(text), keys, I.Sifting{[]}, Unit{}, e))

# a lost shelf ahead of others or after them
def lost_join(
  shelf: Maybe<&2, List<&2, I.Note>>
) -> {I.Ids.join(shelf, None{}) == None{} : Maybe<&2, List<&2, I.Note>>}:
  match shelf:
    case None{}:
      {==}
    case Some{notes}:
      {==}

def Laws.lost_shelf_tells_nothing(covered, notes, shelf, left, e):
  %Equal.sym(Maybe<&2, List<&2, I.Note>>, I.Ids.join(shelf, None{}), None{}, lost_join(shelf))
    : {[I.Ids.enough(I.Ids.with(covered, notes, I.Ids.join(None{}, shelf)), left),
        I.Ids.enough(I.Ids.with(covered, notes, _), left)] == [None{}, None{}] : List<&2, Maybe<&2, I.Known>>}
  %Equal.sym(Bool, U32.is_eq(left, 0), False{}, e)
    : {[I.Ids.enough.if(Bool.and(_, True{}), I.Known{0, []}), I.Ids.enough.if(Bool.and(_, True{}), I.Known{0, []})]
      == [None{}, None{}] : List<&2, Maybe<&2, I.Known>>}
  {==}

def Laws.within_example(_u):
  {==}

# --- the places of an id ---

# whether two Bools are one
def alike(a: Bool, b: Bool) -> Bool:
  match a:
    case True{}:
      b
    case False{}:
      Bool.not(b)

# the places when the number is wanted, else none
def places_if(want: Bool, ps: List<&2, I.Place>) -> List<&2, I.Place>:
  match want:
    case True{}:
      ps
    case False{}:
      []

# a note kept or not gives its place when its number is the one, wanted or not
def kept_place(
  hit: Bool,
  want: Bool,
  other: Bool,
  -key: U32,
  -nt: I.Note,
  -pl: I.Place,
  -xs: List<&2, I.Note>,
  -ps: List<&2, I.Place>,
  e: {I.Ids.places(key, nt <> xs) == I.Ids.places.put(hit, pl, I.Ids.places(key, xs)) : List<&2, I.Place>},
  h: {I.Ids.places(key, xs) == places_if(want, ps) : List<&2, I.Place>},
  o: {Bool.or(Bool.not(hit), alike(want, other)) == True{} : Bool}
) -> {I.Ids.places(key, I.Ids.mine.put(other, nt, xs)) == places_if(want, I.Ids.places.put(hit, pl, ps))
    : List<&2, I.Place>}:
  match hit want other:
    case True{} True{} True{}:
      %h : {I.Ids.places(key, nt <> xs) == pl <> _ : List<&2, I.Place>}
      e
    case True{} False{} False{}:
      h
    case True{} True{} False{}:
      Empty.absurd({I.Ids.places(key, xs) == pl <> ps : List<&2, I.Place>}, M1.clash(o))
    case True{} False{} True{}:
      Empty.absurd({I.Ids.places(key, nt <> xs) == [] : List<&2, I.Place>}, M1.clash(o))
    case False{} True{} True{}:
      %h : {I.Ids.places(key, nt <> xs) == _ : List<&2, I.Place>}
      e
    case False{} False{} True{}:
      %h : {I.Ids.places(key, nt <> xs) == _ : List<&2, I.Place>}
      e
    case False{} True{} False{}:
      h
    case False{} False{} False{}:
      h

# a Bool is itself
def alike_self(b: Bool) -> {alike(b, b) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# the same number is wanted the same
def same_want(
  hit: Bool,
  +at: U32,
  +key: U32,
  +keys: List<&2, U32>,
  e: {U32.is_eq(at, key) == hit : Bool}
) -> {Bool.or(Bool.not(hit), alike(I.Ids.wanted(key, keys), I.Ids.wanted(at, keys))) == True{} : Bool}:
  match hit:
    case False{}:
      {==}
    case True{}:
      %Equal.sym(U32, at, key, P1.u32_same(at, key, e))
        : {alike(I.Ids.wanted(key, keys), I.Ids.wanted(_, keys)) == True{} : Bool}
      alike_self(I.Ids.wanted(key, keys))

# the notes kept have every place of a number that is wanted, and none of
# another
law places_sift:
  for +key: U32
  for notes: List<&2, I.Note>
  for +keys: List<&2, U32>
  {I.Ids.places(key, I.Ids.sift.notes(notes, keys)) == places_if(I.Ids.wanted(key, keys), I.Ids.places(key, notes))
    : List<&2, I.Place>}

# no places are none, wanted or not
def places_none(want: Bool) -> {[] == places_if(want, []) : List<&2, I.Place>}:
  match want:
    case True{}:
      {==}
    case False{}:
      {==}

def places_sift(key, notes, keys):
  match notes:
    case Nil{}:
      places_none(I.Ids.wanted(key, keys))
    case Con{I.Note{+at, +num, +off}, +rest}:
      kept_place(U32.is_eq(at, key), I.Ids.wanted(key, keys), I.Ids.wanted(at, keys), key, I.Note{at, num, off},
        I.Place{num, off}, I.Ids.sift.notes(rest, keys), I.Ids.places(key, rest), {==},
        places_sift(key, rest, keys), same_want(U32.is_eq(at, key), at, key, keys, {==}))

# --- the shelves of an input's ids ---

# a number is wanted on a shelf when it is there and wanted
law wanted_shelved:
  for +key: U32
  for +shelf: U32
  for keys: List<&2, U32>
  {I.Ids.wanted(key, I.Ids.shelved(shelf, keys))
    == Bool.and(U32.is_eq(I.Ids.shelf(key), shelf), I.Ids.wanted(key, keys)) : Bool}

# one more number, on the shelf or not
def shelved_step(
  hit: Bool,
  on: Bool,
  mine: Bool,
  +one: U32,
  +key: U32,
  -ks: List<&2, U32>,
  -w: Bool,
  eh: {U32.is_eq(one, key) == hit : Bool},
  h: {I.Ids.wanted(key, ks) == Bool.and(mine, w) : Bool},
  o: {Bool.or(Bool.not(hit), alike(on, mine)) == True{} : Bool}
) -> {I.Ids.wanted(key, I.Ids.shelved.put(on, one, ks)) == Bool.and(mine, Bool.or(hit, w)) : Bool}:
  match hit on mine:
    case True{} True{} True{}:
      %Equal.sym(Bool, U32.is_eq(one, key), True{}, eh) : {Bool.or(_, I.Ids.wanted(key, ks)) == True{} : Bool}
      {==}
    case True{} False{} False{}:
      h
    case True{} True{} False{}:
      Empty.absurd({I.Ids.wanted(key, one <> ks) == False{} : Bool}, M1.clash(o))
    case True{} False{} True{}:
      Empty.absurd({I.Ids.wanted(key, ks) == True{} : Bool}, M1.clash(o))
    case False{} True{} True{}:
      %Equal.sym(Bool, U32.is_eq(one, key), False{}, eh) : {Bool.or(_, I.Ids.wanted(key, ks)) == w : Bool}
      h
    case False{} True{} False{}:
      %Equal.sym(Bool, U32.is_eq(one, key), False{}, eh) : {Bool.or(_, I.Ids.wanted(key, ks)) == False{} : Bool}
      h
    case False{} False{} True{}:
      h
    case False{} False{} False{}:
      h

# nothing is wanted of nothing
def and_none(a: Bool) -> {False{} == Bool.and(a, False{}) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# the same number is on the same shelf
def same_on(
  hit: Bool,
  +at: U32,
  +key: U32,
  +shelf: U32,
  e: {U32.is_eq(at, key) == hit : Bool}
) -> {Bool.or(Bool.not(hit), alike(U32.is_eq(I.Ids.shelf(at), shelf), U32.is_eq(I.Ids.shelf(key), shelf)))
    == True{} : Bool}:
  match hit:
    case False{}:
      {==}
    case True{}:
      %Equal.sym(U32, at, key, P1.u32_same(at, key, e))
        : {alike(U32.is_eq(I.Ids.shelf(_), shelf), U32.is_eq(I.Ids.shelf(key), shelf)) == True{} : Bool}
      alike_self(U32.is_eq(I.Ids.shelf(key), shelf))

def wanted_shelved(key, shelf, keys):
  match keys:
    case Nil{}:
      and_none(U32.is_eq(I.Ids.shelf(key), shelf))
    case Con{+one, +rest}:
      shelved_step(U32.is_eq(one, key), U32.is_eq(I.Ids.shelf(one), shelf), U32.is_eq(I.Ids.shelf(key), shelf), one,
        key, I.Ids.shelved(shelf, rest), I.Ids.wanted(key, rest), {==}, wanted_shelved(key, shelf, rest),
        same_on(U32.is_eq(one, key), one, key, shelf, {==}))

# no number is there twice
def once(ns: List<&2, U32>) -> Bool:
  match ns:
    case Nil{}:
      True{}
    case Con{+one, +rest}:
      Bool.and(Bool.not(I.Ids.wanted(one, rest)), once(rest))

# a shelf more leaves each there once
def once_add(
  there: Bool,
  +shelf: U32,
  +rest: List<&2, U32>,
  e: {I.Ids.wanted(shelf, rest) == there : Bool},
  h: {once(rest) == True{} : Bool}
) -> {once(I.Ids.homes.put(there, shelf, rest)) == True{} : Bool}:
  match there:
    case True{}:
      h
    case False{}:
      %Equal.sym(Bool, I.Ids.wanted(shelf, rest), False{}, e) : {Bool.and(Bool.not(_), once(rest)) == True{} : Bool}
      h

# the shelves of an input's numbers are each there once
law once_homes:
  for keys: List<&2, U32>
  {once(I.Ids.homes(keys)) == True{} : Bool}

def once_homes(keys):
  match keys:
    case Nil{}:
      {==}
    case Con{+key, +rest}:
      once_add(I.Ids.wanted(I.Ids.shelf(key), I.Ids.homes(rest)), I.Ids.shelf(key), I.Ids.homes(rest), {==},
        once_homes(rest))

# a number that is there is there whether it is the first or not
def or_there(
  hit: Bool,
  +shelf: U32,
  +one: U32,
  +rest: List<&2, U32>,
  eh: {U32.is_eq(shelf, one) == hit : Bool},
  e: {I.Ids.wanted(shelf, rest) == True{} : Bool}
) -> {I.Ids.wanted(one, rest) == Bool.or(hit, I.Ids.wanted(one, rest)) : Bool}:
  match hit:
    case False{}:
      {==}
    case True{}:
      %P1.u32_same(shelf, one, eh) : {I.Ids.wanted(_, rest) == True{} : Bool}
      e

# a shelf more is there, and those that were
def there_add(
  there: Bool,
  +shelf: U32,
  +one: U32,
  +rest: List<&2, U32>,
  e: {I.Ids.wanted(shelf, rest) == there : Bool}
) -> {I.Ids.wanted(one, I.Ids.homes.put(there, shelf, rest)) == Bool.or(U32.is_eq(shelf, one), I.Ids.wanted(one, rest))
    : Bool}:
  match there:
    case True{}:
      or_there(U32.is_eq(shelf, one), shelf, one, rest, {==}, e)
    case False{}:
      {==}

# a number's shelf is there when the number or the rest's is
def there_step(
  hit: Bool,
  +one: U32,
  +key: U32,
  -w: Bool,
  -there: Bool,
  eh: {U32.is_eq(one, key) == hit : Bool},
  e: {Bool.or(hit, w) == True{} : Bool},
  h: {w == True{} : Bool} -> {there == True{} : Bool}
) -> {Bool.or(U32.is_eq(I.Ids.shelf(one), I.Ids.shelf(key)), there) == True{} : Bool}:
  match hit:
    case True{}:
      %P1.u32_same(one, key, eh) : {Bool.or(U32.is_eq(I.Ids.shelf(one), I.Ids.shelf(_)), there) == True{} : Bool}
      %Equal.sym(Bool, U32.is_eq(I.Ids.shelf(one), I.Ids.shelf(one)), True{}, P1.u32_refl(I.Ids.shelf(one)))
        : {Bool.or(_, there) == True{} : Bool}
      {==}
    case False{}:
      M2.or_t(U32.is_eq(I.Ids.shelf(one), I.Ids.shelf(key)), there, h(e))

# the shelf of a number that is wanted is there
law there_homes:
  for +key: U32
  for keys: List<&2, U32>
  for e: {I.Ids.wanted(key, keys) == True{} : Bool}
  {I.Ids.wanted(I.Ids.shelf(key), I.Ids.homes(keys)) == True{} : Bool}

def there_homes(key, keys, e):
  match keys:
    case Nil{}:
      e
    case Con{+one, +rest}:
      %Equal.sym(Bool, I.Ids.wanted(I.Ids.shelf(key), I.Ids.homes(one <> rest)),
        Bool.or(U32.is_eq(I.Ids.shelf(one), I.Ids.shelf(key)), I.Ids.wanted(I.Ids.shelf(key), I.Ids.homes(rest))),
        there_add(I.Ids.wanted(I.Ids.shelf(one), I.Ids.homes(rest)), I.Ids.shelf(one), I.Ids.shelf(key),
          I.Ids.homes(rest), {==})) : {_ == True{} : Bool}
      there_step(U32.is_eq(one, key), one, key, I.Ids.wanted(key, rest),
        I.Ids.wanted(I.Ids.shelf(key), I.Ids.homes(rest)), {==}, e, w => there_homes(key, rest, w))

# what a run keeps of some shelves, none of them lost
def gathered(
  shelves: List<&2, U32>,
  +keys: List<&2, U32>,
  +olds: List<&2, U32>,
  +log: List<&2, F.Batch>
) -> List<&2, I.Note>:
  match shelves:
    case Nil{}:
      []
    case Con{+at, rest}:
      List.append(&2, I.Note, I.Ids.sift.notes(F.shelf(at, olds, log), I.Ids.shelved(at, keys)),
        gathered(rest, keys, olds, log))

# none is lost
law sifted_some:
  for shelves: List<&2, U32>
  for +keys: List<&2, U32>
  for +olds: List<&2, U32>
  for +log: List<&2, F.Batch>
  {Laws.sifted(shelves, keys, olds, log) == Some{gathered(shelves, keys, olds, log)} : Maybe<&2, List<&2, I.Note>>}

def sifted_some(shelves, keys, olds, log):
  match shelves:
    case Nil{}:
      {==}
    case Con{+at, +rest}:
      %Equal.sym(Maybe<&2, List<&2, I.Note>>, Laws.sifted(rest, keys, olds, log), Some{gathered(rest, keys, olds, log)},
        sifted_some(rest, keys, olds, log))
        : {I.Ids.join(Some{I.Ids.sift.notes(F.shelf(at, olds, log), I.Ids.shelved(at, keys))}, _)
          == Some{gathered(at <> rest, keys, olds, log)} : Maybe<&2, List<&2, I.Note>>}
      {==}

# places with none after them
def places_end(ps: List<&2, I.Place>) -> {List.append(&2, I.Place, ps, []) == ps : List<&2, I.Place>}:
  match ps:
    case Nil{}:
      {==}
    case Con{+pl, +rest}:
      %Equal.sym(List<&2, I.Place>, List.append(&2, I.Place, rest, []), rest, places_end(rest))
        : {pl <> _ == pl <> rest : List<&2, I.Place>}
      {==}

# one more shelf: the number's, which no other is, or another
def gather_step(
  c: Bool,
  +key: U32,
  +at: U32,
  +rest: List<&2, U32>,
  +olds: List<&2, U32>,
  +log: List<&2, F.Batch>,
  +ec: {U32.is_eq(I.Ids.shelf(key), at) == c : Bool},
  o: {I.Ids.wanted(at, rest) == False{} : Bool}
) -> {List.append(&2, I.Place, places_if(c, I.Ids.places(key, F.shelf(at, olds, log))),
      places_if(I.Ids.wanted(I.Ids.shelf(key), rest), I.Ids.places(key, F.shelf(I.Ids.shelf(key), olds, log))))
    == places_if(Bool.or(U32.is_eq(at, I.Ids.shelf(key)), I.Ids.wanted(I.Ids.shelf(key), rest)),
      I.Ids.places(key, F.shelf(I.Ids.shelf(key), olds, log))) : List<&2, I.Place>}:
  match c:
    case True{}:
      %P1.u32_same(I.Ids.shelf(key), at, ec)
        : {List.append(&2, I.Place, I.Ids.places(key, F.shelf(_, olds, log)),
            places_if(I.Ids.wanted(I.Ids.shelf(key), rest), I.Ids.places(key, F.shelf(I.Ids.shelf(key), olds, log))))
          == places_if(Bool.or(U32.is_eq(_, I.Ids.shelf(key)), I.Ids.wanted(I.Ids.shelf(key), rest)),
            I.Ids.places(key, F.shelf(I.Ids.shelf(key), olds, log))) : List<&2, I.Place>}
      %Equal.sym(Bool, U32.is_eq(I.Ids.shelf(key), I.Ids.shelf(key)), True{}, P1.u32_refl(I.Ids.shelf(key)))
        : {List.append(&2, I.Place, I.Ids.places(key, F.shelf(I.Ids.shelf(key), olds, log)),
            places_if(I.Ids.wanted(I.Ids.shelf(key), rest), I.Ids.places(key, F.shelf(I.Ids.shelf(key), olds, log))))
          == places_if(Bool.or(_, I.Ids.wanted(I.Ids.shelf(key), rest)),
            I.Ids.places(key, F.shelf(I.Ids.shelf(key), olds, log))) : List<&2, I.Place>}
      %Equal.sym(Bool, I.Ids.wanted(I.Ids.shelf(key), rest), False{},
        (%Equal.sym(U32, I.Ids.shelf(key), at, P1.u32_same(I.Ids.shelf(key), at, ec))
          : {I.Ids.wanted(_, rest) == False{} : Bool}
          o))
        : {List.append(&2, I.Place, I.Ids.places(key, F.shelf(I.Ids.shelf(key), olds, log)),
            places_if(_, I.Ids.places(key, F.shelf(I.Ids.shelf(key), olds, log))))
          == I.Ids.places(key, F.shelf(I.Ids.shelf(key), olds, log)) : List<&2, I.Place>}
      places_end(I.Ids.places(key, F.shelf(I.Ids.shelf(key), olds, log)))
    case False{}:
      %Equal.sym(Bool, U32.is_eq(at, I.Ids.shelf(key)), False{}, P1.u32_apart(I.Ids.shelf(key), at, ec))
        : {places_if(I.Ids.wanted(I.Ids.shelf(key), rest), I.Ids.places(key, F.shelf(I.Ids.shelf(key), olds, log)))
          == places_if(Bool.or(_, I.Ids.wanted(I.Ids.shelf(key), rest)),
            I.Ids.places(key, F.shelf(I.Ids.shelf(key), olds, log))) : List<&2, I.Place>}
      {==}

# what is and so is what is
def if_and(
  c: Bool,
  -ps: List<&2, I.Place>
) -> {places_if(Bool.and(c, True{}), ps) == places_if(c, ps) : List<&2, I.Place>}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

# a shelf kept has the places of a wanted number when it is the number's
def on_shelf(
  +key: U32,
  +at: U32,
  +notes: List<&2, I.Note>,
  +keys: List<&2, U32>,
  w: {I.Ids.wanted(key, keys) == True{} : Bool}
) -> {I.Ids.places(key, I.Ids.sift.notes(notes, I.Ids.shelved(at, keys)))
    == places_if(U32.is_eq(I.Ids.shelf(key), at), I.Ids.places(key, notes)) : List<&2, I.Place>}:
  %Equal.sym(List<&2, I.Place>, I.Ids.places(key, I.Ids.sift.notes(notes, I.Ids.shelved(at, keys))),
    places_if(I.Ids.wanted(key, I.Ids.shelved(at, keys)), I.Ids.places(key, notes)),
    places_sift(key, notes, I.Ids.shelved(at, keys)))
    : {_ == places_if(U32.is_eq(I.Ids.shelf(key), at), I.Ids.places(key, notes)) : List<&2, I.Place>}
  %Equal.sym(Bool, I.Ids.wanted(key, I.Ids.shelved(at, keys)),
    Bool.and(U32.is_eq(I.Ids.shelf(key), at), I.Ids.wanted(key, keys)), wanted_shelved(key, at, keys))
    : {places_if(_, I.Ids.places(key, notes)) == places_if(U32.is_eq(I.Ids.shelf(key), at), I.Ids.places(key, notes))
      : List<&2, I.Place>}
  %Equal.sym(Bool, I.Ids.wanted(key, keys), True{}, w)
    : {places_if(Bool.and(U32.is_eq(I.Ids.shelf(key), at), _), I.Ids.places(key, notes))
      == places_if(U32.is_eq(I.Ids.shelf(key), at), I.Ids.places(key, notes)) : List<&2, I.Place>}
  if_and(U32.is_eq(I.Ids.shelf(key), at), I.Ids.places(key, notes))

# the shelves kept have the places of a wanted number that its own has, when
# that is one of them
law places_gathered:
  for +key: U32
  for shelves: List<&2, U32>
  for +keys: List<&2, U32>
  for +olds: List<&2, U32>
  for +log: List<&2, F.Batch>
  for +w: {I.Ids.wanted(key, keys) == True{} : Bool}
  for +o: {once(shelves) == True{} : Bool}
  {I.Ids.places(key, gathered(shelves, keys, olds, log))
    == places_if(I.Ids.wanted(I.Ids.shelf(key), shelves), I.Ids.places(key, F.shelf(I.Ids.shelf(key), olds, log)))
    : List<&2, I.Place>}

def places_gathered(key, shelves, keys, olds, log, w, o):
  match shelves:
    case Nil{}:
      {==}
    case Con{+at, +rest}:
      %Equal.sym(List<&2, I.Place>,
        I.Ids.places(key, List.append(&2, I.Note, I.Ids.sift.notes(F.shelf(at, olds, log), I.Ids.shelved(at, keys)),
          gathered(rest, keys, olds, log))),
        List.append(&2, I.Place, I.Ids.places(key, I.Ids.sift.notes(F.shelf(at, olds, log), I.Ids.shelved(at, keys))),
          I.Ids.places(key, gathered(rest, keys, olds, log))),
        P2.places_app(key, I.Ids.sift.notes(F.shelf(at, olds, log), I.Ids.shelved(at, keys)),
          gathered(rest, keys, olds, log)))
        : {_ == places_if(Bool.or(U32.is_eq(at, I.Ids.shelf(key)), I.Ids.wanted(I.Ids.shelf(key), rest)),
          I.Ids.places(key, F.shelf(I.Ids.shelf(key), olds, log))) : List<&2, I.Place>}
      %Equal.sym(List<&2, I.Place>, I.Ids.places(key, gathered(rest, keys, olds, log)),
        places_if(I.Ids.wanted(I.Ids.shelf(key), rest), I.Ids.places(key, F.shelf(I.Ids.shelf(key), olds, log))),
        places_gathered(key, rest, keys, olds, log, w,
          M1.and_r(Bool.not(I.Ids.wanted(at, rest)), once(rest), o)))
        : {List.append(&2, I.Place,
            I.Ids.places(key, I.Ids.sift.notes(F.shelf(at, olds, log), I.Ids.shelved(at, keys))), _)
          == places_if(Bool.or(U32.is_eq(at, I.Ids.shelf(key)), I.Ids.wanted(I.Ids.shelf(key), rest)),
            I.Ids.places(key, F.shelf(I.Ids.shelf(key), olds, log))) : List<&2, I.Place>}
      %Equal.sym(List<&2, I.Place>,
        I.Ids.places(key, I.Ids.sift.notes(F.shelf(at, olds, log), I.Ids.shelved(at, keys))),
        places_if(U32.is_eq(I.Ids.shelf(key), at), I.Ids.places(key, F.shelf(at, olds, log))),
        on_shelf(key, at, F.shelf(at, olds, log), keys, w))
        : {List.append(&2, I.Place, _,
            places_if(I.Ids.wanted(I.Ids.shelf(key), rest), I.Ids.places(key, F.shelf(I.Ids.shelf(key), olds, log))))
          == places_if(Bool.or(U32.is_eq(at, I.Ids.shelf(key)), I.Ids.wanted(I.Ids.shelf(key), rest)),
            I.Ids.places(key, F.shelf(I.Ids.shelf(key), olds, log))) : List<&2, I.Place>}
      gather_step(U32.is_eq(I.Ids.shelf(key), at), key, at, rest, olds, log, {==},
        M2.not_t(I.Ids.wanted(at, rest), M1.and_l(Bool.not(I.Ids.wanted(at, rest)), once(rest), o)))

# --- what a run knows ---

# the notes a run has of its input's numbers
def noted_of(
  +keys: List<&2, U32>,
  news: List<&2, U32>,
  +olds: List<&2, U32>,
  +log: List<&2, F.Batch>
) -> List<&2, I.Note>:
  List.append(&2, I.Note, I.Ids.sift.notes(F.loose(news, log), keys), gathered(I.Ids.homes(keys), keys, olds, log))

# no shelf is lost
def known_notes(
  +keys: List<&2, U32>,
  +covered: U32,
  +news: List<&2, U32>,
  +olds: List<&2, U32>,
  +log: List<&2, F.Batch>
) -> {Laws.known(keys, covered, news, olds, log) == I.Known{covered, noted_of(keys, news, olds, log)} : I.Known}:
  %Equal.sym(Maybe<&2, List<&2, I.Note>>, Laws.sifted(I.Ids.homes(keys), keys, olds, log),
    Some{gathered(I.Ids.homes(keys), keys, olds, log)}, sifted_some(I.Ids.homes(keys), keys, olds, log))
    : {I.Ids.with(covered, I.Ids.sift.notes(F.loose(news, log), keys), _)
      == I.Known{covered, noted_of(keys, news, olds, log)} : I.Known}
  {==}

# they have the places of a number of the input that `show` has of it
def known_places(
  +key: U32,
  +keys: List<&2, U32>,
  +news: List<&2, U32>,
  +olds: List<&2, U32>,
  +log: List<&2, F.Batch>,
  +w: {I.Ids.wanted(key, keys) == True{} : Bool}
) -> {I.Ids.places(key, noted_of(keys, news, olds, log)) == P2.known(key, news, olds, log) : List<&2, I.Place>}:
  %Equal.sym(List<&2, I.Place>, I.Ids.places(key, noted_of(keys, news, olds, log)),
    List.append(&2, I.Place, I.Ids.places(key, I.Ids.sift.notes(F.loose(news, log), keys)),
      I.Ids.places(key, gathered(I.Ids.homes(keys), keys, olds, log))),
    P2.places_app(key, I.Ids.sift.notes(F.loose(news, log), keys), gathered(I.Ids.homes(keys), keys, olds, log)))
    : {_ == P2.known(key, news, olds, log) : List<&2, I.Place>}
  %Equal.sym(List<&2, I.Place>, P2.known(key, news, olds, log),
    List.append(&2, I.Place, I.Ids.places(key, F.loose(news, log)),
      I.Ids.places(key, F.shelf(I.Ids.shelf(key), olds, log))),
    P2.places_app(key, F.loose(news, log), F.shelf(I.Ids.shelf(key), olds, log)))
    : {List.append(&2, I.Place, I.Ids.places(key, I.Ids.sift.notes(F.loose(news, log), keys)),
        I.Ids.places(key, gathered(I.Ids.homes(keys), keys, olds, log))) == _ : List<&2, I.Place>}
  %Equal.sym(List<&2, I.Place>, I.Ids.places(key, I.Ids.sift.notes(F.loose(news, log), keys)),
    places_if(I.Ids.wanted(key, keys), I.Ids.places(key, F.loose(news, log))),
    places_sift(key, F.loose(news, log), keys))
    : {List.append(&2, I.Place, _, I.Ids.places(key, gathered(I.Ids.homes(keys), keys, olds, log)))
      == List.append(&2, I.Place, I.Ids.places(key, F.loose(news, log)),
        I.Ids.places(key, F.shelf(I.Ids.shelf(key), olds, log))) : List<&2, I.Place>}
  %Equal.sym(Bool, I.Ids.wanted(key, keys), True{}, w)
    : {List.append(&2, I.Place, places_if(_, I.Ids.places(key, F.loose(news, log))),
        I.Ids.places(key, gathered(I.Ids.homes(keys), keys, olds, log)))
      == List.append(&2, I.Place, I.Ids.places(key, F.loose(news, log)),
        I.Ids.places(key, F.shelf(I.Ids.shelf(key), olds, log))) : List<&2, I.Place>}
  %Equal.sym(List<&2, I.Place>, I.Ids.places(key, gathered(I.Ids.homes(keys), keys, olds, log)),
    places_if(I.Ids.wanted(I.Ids.shelf(key), I.Ids.homes(keys)),
      I.Ids.places(key, F.shelf(I.Ids.shelf(key), olds, log))),
    places_gathered(key, I.Ids.homes(keys), keys, olds, log, w, once_homes(keys)))
    : {List.append(&2, I.Place, I.Ids.places(key, F.loose(news, log)), _)
      == List.append(&2, I.Place, I.Ids.places(key, F.loose(news, log)),
        I.Ids.places(key, F.shelf(I.Ids.shelf(key), olds, log))) : List<&2, I.Place>}
  %Equal.sym(Bool, I.Ids.wanted(I.Ids.shelf(key), I.Ids.homes(keys)), True{}, there_homes(key, keys, w))
    : {List.append(&2, I.Place, I.Ids.places(key, F.loose(news, log)),
        places_if(_, I.Ids.places(key, F.shelf(I.Ids.shelf(key), olds, log))))
      == List.append(&2, I.Place, I.Ids.places(key, F.loose(news, log)),
        I.Ids.places(key, F.shelf(I.Ids.shelf(key), olds, log))) : List<&2, I.Place>}
  {==}

# --- the last record with an id ---

# the last record with the id in the batches bs, by what is asked of each
def last(+id: String, +covered: U32, +ps: List<&2, I.Place>, bs: List<&2, F.Batch>) -> Maybe<&2, R.Record>:
  match bs:
    case Nil{}:
      None{}
    case Con{F.Batch{+num, ls}, rest}:
      F.either(R.Record, F.found(I.Ids.ask(num, covered, ps), id, ls), last(id, covered, ps, rest))

# a batch that nothing is asked of gives nothing
def skip_step(
  ask: I.Ask,
  +id: String,
  +num: U32,
  +log: List<&2, F.Batch>,
  -asks: List<&2, I.Asked>
) -> {Laws.asked(I.Ids.asks.put(ask, num, asks), id, log)
    == F.either(R.Record, F.found(ask, id, F.lines(num, log)), Laws.asked(asks, id, log)) : Maybe<&2, R.Record>}:
  match ask:
    case I.Skip{}:
      {==}
    case I.At{off}:
      {==}
    case I.Whole{}:
      {==}

# the batch asked first, and those after it
def asked_step(
  +id: String,
  +low: Nat,
  +covered: U32,
  +ps: List<&2, I.Place>,
  +num: U32,
  +ls: List<&2, F.Line>,
  +rest: List<&2, F.Batch>,
  +log: List<&2, F.Batch>,
  n: {F.lines(num, log) == ls : List<&2, F.Line>},
  +t: {num == U32.from_nat(1n+low) : U32},
  h: {Laws.asked(I.Ids.asks(low, covered, ps), id, log) == last(id, covered, ps, rest) : Maybe<&2, R.Record>}
) -> {Laws.asked(I.Ids.asks(1n+low, covered, ps), id, log) == last(id, covered, ps, F.Batch{num, ls} <> rest)
    : Maybe<&2, R.Record>}:
  %Equal.sym(U32, num, U32.from_nat(1n+low), t)
    : {Laws.asked(I.Ids.asks(1n+low, covered, ps), id, log)
      == F.either(R.Record, F.found(I.Ids.ask(_, covered, ps), id, ls), last(id, covered, ps, rest))
      : Maybe<&2, R.Record>}
  %Equal.sym(Maybe<&2, R.Record>, Laws.asked(I.Ids.asks(1n+low, covered, ps), id, log),
    F.either(R.Record, F.found(I.Ids.ask(U32.from_nat(1n+low), covered, ps), id,
      F.lines(U32.from_nat(1n+low), log)), Laws.asked(I.Ids.asks(low, covered, ps), id, log)),
    skip_step(I.Ids.ask(U32.from_nat(1n+low), covered, ps), id, U32.from_nat(1n+low), log,
      I.Ids.asks(low, covered, ps)))
    : {_ == F.either(R.Record, F.found(I.Ids.ask(U32.from_nat(1n+low), covered, ps), id, ls),
      last(id, covered, ps, rest)) : Maybe<&2, R.Record>}
  %Equal.sym(List<&2, F.Line>, F.lines(U32.from_nat(1n+low), log), ls,
    (%t : {F.lines(_, log) == ls : List<&2, F.Line>}
      n))
    : {F.either(R.Record, F.found(I.Ids.ask(U32.from_nat(1n+low), covered, ps), id, _),
        Laws.asked(I.Ids.asks(low, covered, ps), id, log))
      == F.either(R.Record, F.found(I.Ids.ask(U32.from_nat(1n+low), covered, ps), id, ls),
        last(id, covered, ps, rest)) : Maybe<&2, R.Record>}
  %h
    : {F.either(R.Record, F.found(I.Ids.ask(U32.from_nat(1n+low), covered, ps), id, ls),
        Laws.asked(I.Ids.asks(low, covered, ps), id, log))
      == F.either(R.Record, F.found(I.Ids.ask(U32.from_nat(1n+low), covered, ps), id, ls), _)
      : Maybe<&2, R.Record>}
  {==}

# the batches listed as asked give the last record of all
law asked_last:
  for +id: String
  for top: Nat
  for +covered: U32
  for +ps: List<&2, I.Place>
  for bs: List<&2, F.Batch>
  for +log: List<&2, F.Batch>
  for hn: F.numbered(bs, log)
  for ht: Laws.counted(bs, top)
  {Laws.asked(I.Ids.asks(top, covered, ps), id, log) == last(id, covered, ps, bs) : Maybe<&2, R.Record>}

def asked_last(id, top, covered, ps, bs, log, hn, ht):
  match top bs:
    case 0n Nil{}:
      {==}
    case 0n Con{F.Batch{+num, +ls}, +rest}:
      Empty.absurd({None{} == last(id, covered, ps, F.Batch{num, ls} <> rest) : Maybe<&2, R.Record>}, ht)
    case 1n+less Nil{}:
      +low = less
      Empty.absurd({Laws.asked(I.Ids.asks(1n+low, covered, ps), id, log) == None{} : Maybe<&2, R.Record>}, ht)
    case 1n+less Con{F.Batch{+num, +ls}, +rest}:
      match hn:
        case (n, ns):
          match ht:
            case (t, ts):
              +low = less
              asked_step(id, low, covered, ps, num, ls, rest, log, n, t,
                asked_last(id, low, covered, ps, rest, log, ns, ts))

# what the last record says is current is what is found first says
def now_then(
  got: Maybe<&2, R.Record>,
  -next: Maybe<&2, R.Record>
) -> {I.Ids.now(F.either(R.Record, got, next)) == F.then(got, I.Ids.now(next)) : Maybe<&2, R.Record>}:
  match got:
    case Some{+rec}:
      {==}
    case None{}:
      {==}

# what is found is what the last record says
law now_last:
  for +id: String
  for +covered: U32
  for +ps: List<&2, I.Place>
  for bs: List<&2, F.Batch>
  {I.Ids.now(last(id, covered, ps, bs)) == F.find(id, covered, ps, bs) : Maybe<&2, R.Record>}

def now_last(id, covered, ps, bs):
  match bs:
    case Nil{}:
      {==}
    case Con{F.Batch{+num, +ls}, +rest}:
      %now_last(id, covered, ps, rest)
        : {I.Ids.now(F.either(R.Record, F.found(I.Ids.ask(num, covered, ps), id, ls), last(id, covered, ps, rest)))
          == F.then(F.found(I.Ids.ask(num, covered, ps), id, ls), _) : Maybe<&2, R.Record>}
      now_then(F.found(I.Ids.ask(num, covered, ps), id, ls), last(id, covered, ps, rest))

def Laws.asks_reach_the_log(id, top, covered, ps, log, hn, ht):
  %Equal.sym(Maybe<&2, R.Record>, Laws.asked(I.Ids.asks(top, covered, ps), id, log), last(id, covered, ps, log),
    asked_last(id, top, covered, ps, log, log, hn, ht))
    : {I.Ids.now(_) == F.find(id, covered, ps, log) : Maybe<&2, R.Record>}
  now_last(id, covered, ps, log)

# the last record with the id among records, a removal too, or none
def raw(+id: String, xs: List<&2, R.Record>) -> Maybe<&2, R.Record>:
  match xs:
    case Nil{}:
      None{}
    case Con{+x, rest}:
      F.either(R.Record, raw(id, rest), I.Ids.kept.if(String.eq(L.Live.id(x), id), x, None{}))

# the last of two lists' records is the second's, or else the first's
law raw_app:
  for +id: String
  for xs: List<&2, R.Record>
  for +ys: List<&2, R.Record>
  {raw(id, List.append(&2, R.Record, xs, ys)) == F.either(R.Record, raw(id, ys), raw(id, xs)) : Maybe<&2, R.Record>}

def raw_app(id, xs, ys):
  match xs:
    case Nil{}:
      Equal.sym(Maybe<&2, R.Record>, F.either(R.Record, raw(id, ys), None{}), raw(id, ys),
        P2.either_none(R.Record, raw(id, ys)))
    case Con{+x, +rest}:
      %Equal.sym(Maybe<&2, R.Record>, raw(id, List.append(&2, R.Record, rest, ys)),
        F.either(R.Record, raw(id, ys), raw(id, rest)), raw_app(id, rest, ys))
        : {F.either(R.Record, _, I.Ids.kept.if(String.eq(L.Live.id(x), id), x, None{}))
          == F.either(R.Record, raw(id, ys), F.either(R.Record, raw(id, rest),
            I.Ids.kept.if(String.eq(L.Live.id(x), id), x, None{}))) : Maybe<&2, R.Record>}
      P2.either_assoc(R.Record, raw(id, ys), raw(id, rest), I.Ids.kept.if(String.eq(L.Live.id(x), id), x, None{}))

# a batch read whole gives the last record of its lines
law whole_raw:
  for +id: String
  for ls: List<&2, F.Line>
  {F.whole(id, ls, None{}) == raw(id, F.recs(ls)) : Maybe<&2, R.Record>}

def whole_raw(id, ls):
  match ls:
    case Nil{}:
      {==}
    case Con{F.Line{+off, +rec}, +rest}:
      %whole_raw(id, rest)
        : {F.whole(id, rest, I.Ids.kept.if(String.eq(L.Live.id(rec), id), rec, None{}))
          == F.either(R.Record, _, I.Ids.kept.if(String.eq(L.Live.id(rec), id), rec, None{})) : Maybe<&2, R.Record>}
      P2.whole_kept(id, rest, I.Ids.kept.if(String.eq(L.Live.id(rec), id), rec, None{}))

# one more batch, the last of the log
def last_step(
  +id: String,
  +covered: U32,
  +news: List<&2, U32>,
  +olds: List<&2, U32>,
  +num: U32,
  +ls: List<&2, F.Line>,
  +rest: List<&2, F.Batch>,
  +log: List<&2, F.Batch>,
  n: {F.lines(num, log) == ls : List<&2, F.Line>},
  b: F.begun(ls, ls),
  m: {Bool.or(U32.is_gt(num, covered), F.among(num, List.append(&2, U32, news, olds))) == True{} : Bool},
  h: {last(id, covered, P2.known(I.Ids.key(id), news, olds, log), rest) == raw(id, F.flat(rest)) : Maybe<&2, R.Record>}
) -> {last(id, covered, P2.known(I.Ids.key(id), news, olds, log), F.Batch{num, ls} <> rest)
    == raw(id, F.flat(F.Batch{num, ls} <> rest)) : Maybe<&2, R.Record>}:
  %Equal.sym(Maybe<&2, R.Record>, raw(id, List.append(&2, R.Record, F.flat(rest), F.recs(ls))),
    F.either(R.Record, raw(id, F.recs(ls)), raw(id, F.flat(rest))), raw_app(id, F.flat(rest), F.recs(ls)))
    : {last(id, covered, P2.known(I.Ids.key(id), news, olds, log), F.Batch{num, ls} <> rest) == _
      : Maybe<&2, R.Record>}
  %h
    : {last(id, covered, P2.known(I.Ids.key(id), news, olds, log), F.Batch{num, ls} <> rest)
      == F.either(R.Record, raw(id, F.recs(ls)), _) : Maybe<&2, R.Record>}
  %whole_raw(id, ls)
    : {last(id, covered, P2.known(I.Ids.key(id), news, olds, log), F.Batch{num, ls} <> rest)
      == F.either(R.Record, _, last(id, covered, P2.known(I.Ids.key(id), news, olds, log), rest))
      : Maybe<&2, R.Record>}
  %Equal.sym(Maybe<&2, R.Record>,
    F.found(I.Ids.ask(num, covered, P2.known(I.Ids.key(id), news, olds, log)), id, ls), F.whole(id, ls, None{}),
    P2.found_whole(U32.is_gt(num, covered), id, covered, num, ls, news, olds, log, {==}, n, b, m))
    : {F.either(R.Record, _, last(id, covered, P2.known(I.Ids.key(id), news, olds, log), rest))
      == F.either(R.Record, F.whole(id, ls, None{}), last(id, covered, P2.known(I.Ids.key(id), news, olds, log), rest))
      : Maybe<&2, R.Record>}
  {==}

# the last record found by what is noted of the batches is the log's last
law last_raw:
  for +id: String
  for +covered: U32
  for +news: List<&2, U32>
  for +olds: List<&2, U32>
  for bs: List<&2, F.Batch>
  for +log: List<&2, F.Batch>
  for hn: F.numbered(bs, log)
  for hb: F.begun_all(bs)
  for hm: Laws.noted(bs, covered, List.append(&2, U32, news, olds))
  {last(id, covered, P2.known(I.Ids.key(id), news, olds, log), bs) == raw(id, F.flat(bs)) : Maybe<&2, R.Record>}

def last_raw(id, covered, news, olds, bs, log, hn, hb, hm):
  match bs:
    case Nil{}:
      {==}
    case Con{F.Batch{+num, +ls}, +rest}:
      match hn:
        case (n, ns):
          match hb:
            case (b, br):
              match hm:
                case (_g, mm):
                  match mm:
                    case (m, ms):
                      last_step(id, covered, news, olds, num, ls, rest, log, n, b,
                        M2.or_t(U32.is_gt(num, covered), F.among(num, List.append(&2, U32, news, olds)), m),
                        last_raw(id, covered, news, olds, rest, log, ns, br, ms))

# an id no batch has a place for is in none of those noted
law none_last:
  for +id: String
  for +covered: U32
  for +nums: List<&2, U32>
  for bs: List<&2, F.Batch>
  for hm: Laws.noted(bs, covered, nums)
  {None{} == last(id, covered, [], bs) : Maybe<&2, R.Record>}

def none_last(id, covered, nums, bs, hm):
  match bs:
    case Nil{}:
      {==}
    case Con{F.Batch{+num, +ls}, +rest}:
      match hm:
        case (g, mm):
          match mm:
            case (_m, ms):
              %Equal.sym(Bool, U32.is_gt(num, covered), False{}, g)
                : {None{} == F.either(R.Record, F.found(I.Ids.ask.if(_, num, []), id, ls), last(id, covered, [], rest))
                  : Maybe<&2, R.Record>}
              none_last(id, covered, nums, rest, ms)

# the lines read for an id give the last record of all
def lines_last(
  ps: List<&2, I.Place>,
  +id: String,
  +top: Nat,
  +covered: U32,
  +nums: List<&2, U32>,
  +log: List<&2, F.Batch>,
  hn: F.numbered(log, log),
  ht: Laws.counted(log, top),
  hm: Laws.noted(log, covered, nums)
) -> {Laws.asked(I.Ids.lines(top, covered, ps), id, log) == last(id, covered, ps, log) : Maybe<&2, R.Record>}:
  match ps:
    case Nil{}:
      none_last(id, covered, nums, log, hm)
    case Con{+pl, +rest}:
      asked_last(id, top, covered, pl <> rest, log, log, hn, ht)

# the batches are noted, said twice: a run reads for many ids
def Noted(+log: List<&2, F.Batch>, +covered: U32, +nums: List<&2, U32>) -> Type:
  Pair(Laws.noted(log, covered, nums), Laws.noted(log, covered, nums))

# what a run reads for an id of its input is the last record the log has of it
def read_raw(
  +id: String,
  +top: Nat,
  +covered: U32,
  +keys: List<&2, U32>,
  +news: List<&2, U32>,
  +olds: List<&2, U32>,
  +log: List<&2, F.Batch>,
  hn: Pair(F.numbered(log, log), F.numbered(log, log)),
  hb: F.begun_all(log),
  ht: Laws.counted(log, top),
  hm: Noted(log, covered, List.append(&2, U32, news, olds)),
  w: {I.Ids.wanted(I.Ids.key(id), keys) == True{} : Bool}
) -> {Laws.asked(I.Ids.lines(top, covered, I.Ids.places(I.Ids.key(id), noted_of(keys, news, olds, log))), id, log)
    == raw(id, F.flat(log)) : Maybe<&2, R.Record>}:
  match hn:
    case (na, nb):
      match hm:
        case (ma, mb):
          %Equal.sym(List<&2, I.Place>, I.Ids.places(I.Ids.key(id), noted_of(keys, news, olds, log)),
            P2.known(I.Ids.key(id), news, olds, log), known_places(I.Ids.key(id), keys, news, olds, log, w))
            : {Laws.asked(I.Ids.lines(top, covered, _), id, log) == raw(id, F.flat(log)) : Maybe<&2, R.Record>}
          Equal.trans(Maybe<&2, R.Record>,
            Laws.asked(I.Ids.lines(top, covered, P2.known(I.Ids.key(id), news, olds, log)), id, log),
            last(id, covered, P2.known(I.Ids.key(id), news, olds, log), log), raw(id, F.flat(log)),
            lines_last(P2.known(I.Ids.key(id), news, olds, log), id, top, covered, List.append(&2, U32, news, olds),
              log, na, ht, ma),
            last_raw(id, covered, news, olds, log, log, nb, hb, mb))

# --- what is assumed of the log, as often as it is needed ---

# two of a pair are two pairs
def two(-A: Type, -B: Type, a: Pair(A, A), b: Pair(B, B)) -> Pair(Pair(A, B), Pair(A, B)):
  match a:
    case (a1, a2):
      match b:
        case (b1, b2):
          ((a1, b1), (a2, b2))

# every batch is its number's
def numbered_two(
  bs: List<&2, F.Batch>,
  +log: List<&2, F.Batch>,
  h: F.numbered(bs, log)
) -> Pair(F.numbered(bs, log), F.numbered(bs, log)):
  match bs:
    case Nil{}:
      (Unit{}, Unit{})
    case Con{F.Batch{+num, +ls}, +rest}:
      match h:
        case (+n, ns):
          two({F.lines(num, log) == ls : List<&2, F.Line>}, F.numbered(rest, log), (n, n),
            numbered_two(rest, log, ns))

# every line is its byte's
def begun_two(
  ls: List<&2, F.Line>,
  +batch: List<&2, F.Line>,
  h: F.begun(ls, batch)
) -> Pair(F.begun(ls, batch), F.begun(ls, batch)):
  match ls:
    case Nil{}:
      (Unit{}, Unit{})
    case Con{F.Line{+off, +rec}, +rest}:
      match h:
        case (+n, ns):
          two({F.line_at(off, batch) == Some{rec} : Maybe<&2, R.Record>}, F.begun(rest, batch), (n, n),
            begun_two(rest, batch, ns))

# every batch's lines are
def begun_all_two(bs: List<&2, F.Batch>, h: F.begun_all(bs)) -> Pair(F.begun_all(bs), F.begun_all(bs)):
  match bs:
    case Nil{}:
      (Unit{}, Unit{})
    case Con{F.Batch{_num, +ls}, +rest}:
      match h:
        case (n, ns):
          two(F.begun(ls, ls), F.begun_all(rest), begun_two(ls, ls, n), begun_all_two(rest, ns))

# the batches are counted
def counted_two(
  bs: List<&2, F.Batch>,
  top: Nat,
  h: Laws.counted(bs, top)
) -> Pair(Laws.counted(bs, top), Laws.counted(bs, top)):
  match bs top:
    case Nil{} 0n:
      (Unit{}, Unit{})
    case Con{F.Batch{+num, _ls}, +rest} 1n+less:
      match h:
        case (+n, ns):
          +low = less
          two({num == U32.from_nat(1n+low) : U32}, Laws.counted(rest, low), (n, n), counted_two(rest, low, ns))
    case Nil{} 1n+less:
      Empty.absurd(Pair(Empty, Empty), h)
    case Con{_batch, _rest} 0n:
      Empty.absurd(Pair(Empty, Empty), h)

# every batch is noted
def noted_two(
  bs: List<&2, F.Batch>,
  +covered: U32,
  +nums: List<&2, U32>,
  h: Laws.noted(bs, covered, nums)
) -> Pair(Laws.noted(bs, covered, nums), Laws.noted(bs, covered, nums)):
  match bs:
    case Nil{}:
      (Unit{}, Unit{})
    case Con{F.Batch{+num, _ls}, +rest}:
      match h:
        case (+g, mm):
          match mm:
            case (+m, ms):
              two({U32.is_gt(num, covered) == False{} : Bool},
                Pair({F.among(num, nums) == True{} : Bool}, Laws.noted(rest, covered, nums)), (g, g),
                two({F.among(num, nums) == True{} : Bool}, Laws.noted(rest, covered, nums), (m, m),
                  noted_two(rest, covered, nums, ms)))

# --- an input's ids ---

# the number of every record's id is one of keys
def keyed(xs: List<&2, R.Record>, +keys: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      Bool.and(I.Ids.wanted(I.Ids.key(L.Live.id(x)), keys), keyed(rest, keys))

# both hold
def both(
  a: Bool,
  b: Bool,
  ea: {a == True{} : Bool},
  eb: {b == True{} : Bool}
) -> {Bool.and(a, b) == True{} : Bool}:
  match a:
    case True{}:
      eb
    case False{}:
      ea

# a number more leaves them so
law keyed_more:
  for xs: List<&2, R.Record>
  for +key: U32
  for +keys: List<&2, U32>
  for +e: {keyed(xs, keys) == True{} : Bool}
  {keyed(xs, key <> keys) == True{} : Bool}

def keyed_more(xs, key, keys, e):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      both(I.Ids.wanted(I.Ids.key(L.Live.id(x)), key <> keys), keyed(rest, key <> keys),
        M2.or_t(U32.is_eq(key, I.Ids.key(L.Live.id(x))), I.Ids.wanted(I.Ids.key(L.Live.id(x)), keys),
          M1.and_l(I.Ids.wanted(I.Ids.key(L.Live.id(x)), keys), keyed(rest, keys), e)),
        keyed_more(rest, key, keys,
          M1.and_r(I.Ids.wanted(I.Ids.key(L.Live.id(x)), keys), keyed(rest, keys), e)))

# the first of numbers is one of them
def first_wanted(+key: U32, +keys: List<&2, U32>) -> {I.Ids.wanted(key, key <> keys) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(key, key), True{}, P1.u32_refl(key))
    : {Bool.or(_, I.Ids.wanted(key, keys)) == True{} : Bool}
  {==}

# an input's numbers are those of its ids
law keyed_input:
  for xs: List<&2, R.Record>
  {keyed(xs, I.Ids.keys(xs)) == True{} : Bool}

def keyed_input(xs):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      both(I.Ids.wanted(I.Ids.key(L.Live.id(x)), I.Ids.key(L.Live.id(x)) <> I.Ids.keys(rest)),
        keyed(rest, I.Ids.key(L.Live.id(x)) <> I.Ids.keys(rest)),
        first_wanted(I.Ids.key(L.Live.id(x)), I.Ids.keys(rest)),
        keyed_more(rest, I.Ids.key(L.Live.id(x)), I.Ids.keys(rest), keyed_input(rest)))

# a record kept or not
def keyed_put(
  keep: Bool,
  +x: R.Record,
  +xs: List<&2, R.Record>,
  +keys: List<&2, U32>,
  a: {I.Ids.wanted(I.Ids.key(L.Live.id(x)), keys) == True{} : Bool},
  h: {keyed(xs, keys) == True{} : Bool}
) -> {keyed(N.Intake.put(keep, x, xs), keys) == True{} : Bool}:
  match keep:
    case True{}:
      both(I.Ids.wanted(I.Ids.key(L.Live.id(x)), keys), keyed(xs, keys), a, h)
    case False{}:
      h

# a source's records of an input are the input's
law keyed_source:
  for +src: String
  for xs: List<&2, R.Record>
  for +keys: List<&2, U32>
  for +e: {keyed(xs, keys) == True{} : Bool}
  {keyed(N.Intake.of_source(src, xs), keys) == True{} : Bool}

def keyed_source(src, xs, keys, e):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      keyed_put(String.eq(N.Intake.source(x), src), x, N.Intake.of_source(src, rest), keys,
        M1.and_l(I.Ids.wanted(I.Ids.key(L.Live.id(x)), keys), keyed(rest, keys), e),
        keyed_source(src, rest, keys, M1.and_r(I.Ids.wanted(I.Ids.key(L.Live.id(x)), keys), keyed(rest, keys), e)))

# so are the last of each id
law keyed_lasts:
  for xs: List<&2, R.Record>
  for +keys: List<&2, U32>
  for +e: {keyed(xs, keys) == True{} : Bool}
  {keyed(D2.lasts(xs), keys) == True{} : Bool}

def keyed_lasts(xs, keys, e):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      keyed_put(Bool.not(L.Live.has(L.Live.id(x), rest)), x, D2.lasts(rest), keys,
        M1.and_l(I.Ids.wanted(I.Ids.key(L.Live.id(x)), keys), keyed(rest, keys), e),
        keyed_lasts(rest, keys, M1.and_r(I.Ids.wanted(I.Ids.key(L.Live.id(x)), keys), keyed(rest, keys), e)))

# so is what a source is given
def keyed_given(
  +src: String,
  +input: List<&2, R.Record>
) ->{keyed(Laws.given(src, input), I.Ids.keys(input)) == True{} : Bool}:
  %Equal.sym(List<&2, R.Record>, N.Intake.last(N.Intake.of_source(src, input)),
    D2.lasts(N.Intake.of_source(src, input)),
    RC.input_last(N.Intake.of_source(src, input))) : {keyed(_, I.Ids.keys(input)) == True{} : Bool}
  keyed_lasts(N.Intake.of_source(src, input), I.Ids.keys(input),
    keyed_source(src, input, I.Ids.keys(input), keyed_input(input)))

# --- the last records of an input's ids ---

# the last record of each id among records
def raws(xs: List<&2, R.Record>, +all: List<&2, R.Record>) -> List<&2, Maybe<&2, R.Record>>:
  match xs:
    case Nil{}:
      []
    case Con{x, rest}:
      raw(L.Live.id(x), all) <> raws(rest, all)

# what a run finds of its input's ids are the log's last records of them
law lasts_raws:
  for xs: List<&2, R.Record>
  for +top: Nat
  for +covered: U32
  for +keys: List<&2, U32>
  for +news: List<&2, U32>
  for +olds: List<&2, U32>
  for +log: List<&2, F.Batch>
  for hn: F.numbered(log, log)
  for hb: F.begun_all(log)
  for ht: Laws.counted(log, top)
  for hm: Laws.noted(log, covered, List.append(&2, U32, news, olds))
  for +w: {keyed(xs, keys) == True{} : Bool}
  {Laws.lasts(xs, top, covered, noted_of(keys, news, olds, log), log) == raws(xs, F.flat(log))
    : List<&2, Maybe<&2, R.Record>>}

# what is claimed of the ids after the first
def Rests(
  +rest: List<&2, R.Record>,
  +top: Nat,
  +covered: U32,
  +keys: List<&2, U32>,
  +news: List<&2, U32>,
  +olds: List<&2, U32>,
  +log: List<&2, F.Batch>
) -> Type:
  F.numbered(log, log) -> F.begun_all(log) -> Laws.counted(log, top)
    -> Laws.noted(log, covered, List.append(&2, U32, news, olds))
    -> {Laws.lasts(rest, top, covered, noted_of(keys, news, olds, log), log) == raws(rest, F.flat(log))
      : List<&2, Maybe<&2, R.Record>>}

# one more id of the input
def lasts_step(
  +x: R.Record,
  +rest: List<&2, R.Record>,
  +top: Nat,
  +covered: U32,
  +keys: List<&2, U32>,
  +news: List<&2, U32>,
  +olds: List<&2, U32>,
  +log: List<&2, F.Batch>,
  hn: Pair(F.numbered(log, log), F.numbered(log, log)),
  hb: Pair(F.begun_all(log), F.begun_all(log)),
  ht: Pair(Laws.counted(log, top), Laws.counted(log, top)),
  hm: Noted(log, covered, List.append(&2, U32, news, olds)),
  +w: {keyed(x <> rest, keys) == True{} : Bool},
  next: Rests(rest, top, covered, keys, news, olds, log)
) -> {Laws.lasts(x <> rest, top, covered, noted_of(keys, news, olds, log), log) == raws(x <> rest, F.flat(log))
    : List<&2, Maybe<&2, R.Record>>}:
  match hn:
    case (na, nb):
      match hb:
        case (ba, bb):
          match ht:
            case (ta, tb):
              match hm:
                case (ma, mb):
                  %next(na)(ba)(ta)(ma)
                    : {Laws.lasts(x <> rest, top, covered, noted_of(keys, news, olds, log), log)
                      == raw(L.Live.id(x), F.flat(log)) <> _ : List<&2, Maybe<&2, R.Record>>}
                  %read_raw(L.Live.id(x), top, covered, keys, news, olds, log, numbered_two(log, log, nb), bb, tb,
                    noted_two(log, covered, List.append(&2, U32, news, olds), mb),
                    M1.and_l(I.Ids.wanted(I.Ids.key(L.Live.id(x)), keys), keyed(rest, keys), w))
                    : {Laws.lasts(x <> rest, top, covered, noted_of(keys, news, olds, log), log)
                      == _ <> Laws.lasts(rest, top, covered, noted_of(keys, news, olds, log), log)
                      : List<&2, Maybe<&2, R.Record>>}
                  {==}

def lasts_raws(xs, top, covered, keys, news, olds, log, hn, hb, ht, hm, w):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      lasts_step(x, rest, top, covered, keys, news, olds, log, numbered_two(log, log, hn), begun_all_two(log, hb),
        counted_two(log, top, ht), noted_two(log, covered, List.append(&2, U32, news, olds), hm), w,
        n => b => t => m => lasts_raws(rest, top, covered, keys, news, olds, log, n, b, t, m,
          M1.and_r(I.Ids.wanted(I.Ids.key(L.Live.id(x)), keys), keyed(rest, keys), w)))

# --- current records ---

# a record with the id ahead of others: theirs is the last, if they have one
def now_hit(
  m: Maybe<&2, R.Record>,
  gone: Bool,
  +id: String,
  +x: R.Record,
  +rest: List<&2, R.Record>,
  eg: {L.Live.gone(x) == gone : Bool},
  f: {L.Live.find(id, rest) == I.Ids.now(m) : Maybe<&2, R.Record>}
) -> {L.Live.found(told(R.Record, m), gone, x, L.Live.find(id, rest)) == I.Ids.now(F.either(R.Record, m, Some{x}))
    : Maybe<&2, R.Record>}:
  match m gone:
    case Some{+y} _:
      f
    case None{} True{}:
      %Equal.sym(Bool, L.Live.gone(x), True{}, eg)
        : {None{} == Bool.pick(Maybe<&2, R.Record>, _, None{}, Some{x}) : Maybe<&2, R.Record>}
      {==}
    case None{} False{}:
      %Equal.sym(Bool, L.Live.gone(x), False{}, eg)
        : {Some{x} == Bool.pick(Maybe<&2, R.Record>, _, None{}, Some{x}) : Maybe<&2, R.Record>}
      {==}

# what is found when the last record of an id among some is so
def now_step(
  hit: Bool,
  gone: Bool,
  +id: String,
  +x: R.Record,
  +rest: List<&2, R.Record>,
  m: Maybe<&2, R.Record>,
  eh: {String.eq(L.Live.id(x), id) == hit : Bool},
  eg: {L.Live.gone(x) == gone : Bool},
  h: {L.Live.has(id, rest) == told(R.Record, m) : Bool},
  f: {L.Live.find(id, rest) == I.Ids.now(m) : Maybe<&2, R.Record>}
) -> {L.Live.found.at(hit, _u => L.Live.has(L.Live.id(x), rest), gone, x, L.Live.find(id, rest))
    == I.Ids.now(F.either(R.Record, m, I.Ids.kept.if(hit, x, None{}))) : Maybe<&2, R.Record>}:
  match hit:
    case False{}:
      %Equal.sym(Maybe<&2, R.Record>, F.either(R.Record, m, None{}), m, P2.either_none(R.Record, m))
        : {L.Live.find(id, rest) == I.Ids.now(_) : Maybe<&2, R.Record>}
      f
    case True{}:
      %Equal.sym(String, L.Live.id(x), id, M3.eq_true(L.Live.id(x), id, eh))
        : {L.Live.found(L.Live.has(_, rest), gone, x, L.Live.find(id, rest))
          == I.Ids.now(F.either(R.Record, m, Some{x})) : Maybe<&2, R.Record>}
      %Equal.sym(Bool, L.Live.has(id, rest), told(R.Record, m), h)
        : {L.Live.found(_, gone, x, L.Live.find(id, rest)) == I.Ids.now(F.either(R.Record, m, Some{x}))
          : Maybe<&2, R.Record>}
      now_hit(m, gone, id, x, rest, eg, f)

# whether an id is there is whether it has a last record
law has_raw:
  for +id: String
  for xs: List<&2, R.Record>
  {L.Live.has(id, xs) == told(R.Record, raw(id, xs)) : Bool}

# one more record ahead, the others having the id or not
def has_more(
  hit: Bool,
  -x: R.Record,
  m: Maybe<&2, R.Record>
) -> {Bool.or(hit, told(R.Record, m)) == told(R.Record, F.either(R.Record, m, I.Ids.kept.if(hit, x, None{}))) : Bool}:
  match hit m:
    case True{} None{}:
      {==}
    case True{} Some{_y}:
      {==}
    case False{} None{}:
      {==}
    case False{} Some{_y}:
      {==}

def has_raw(id, xs):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %Equal.sym(Bool, L.Live.has(id, rest), told(R.Record, raw(id, rest)), has_raw(id, rest))
        : {Bool.or(String.eq(L.Live.id(x), id), _) == told(R.Record, raw(id, x <> rest)) : Bool}
      has_more(String.eq(L.Live.id(x), id), x, raw(id, rest))

# what the last record of an id says is what is found of it
law raw_find:
  for +id: String
  for xs: List<&2, R.Record>
  {L.Live.find(id, xs) == I.Ids.now(raw(id, xs)) : Maybe<&2, R.Record>}

def raw_find(id, xs):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      now_step(String.eq(L.Live.id(x), id), L.Live.gone(x), id, x, rest, raw(id, rest), {==}, {==}, has_raw(id, rest),
        raw_find(id, rest))

# --- the source's own records ---

# the last record found, when there is one, is the source's
def mine(+src: String, m: Maybe<&2, R.Record>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{rec}:
      String.eq(N.Intake.source(rec), src)

# so is the last of the records after the first, when there is one
def mine_rest(
  +src: String,
  m: Maybe<&2, R.Record>,
  -k: Maybe<&2, R.Record>,
  e: {mine(src, F.either(R.Record, m, k)) == True{} : Bool}
) -> {mine(src, m) == True{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{+rec}:
      e

# one more record ahead that is another source's: the last with the id is not it
def other_step(
  m: Maybe<&2, R.Record>,
  hit: Bool,
  +id: String,
  +src: String,
  +x: R.Record,
  +xs: List<&2, R.Record>,
  eo: {String.eq(N.Intake.source(x), src) == False{} : Bool},
  h: {raw(id, xs) == m : Maybe<&2, R.Record>},
  e: {mine(src, F.either(R.Record, m, I.Ids.kept.if(hit, x, None{}))) == True{} : Bool}
) -> {raw(id, xs) == F.either(R.Record, m, I.Ids.kept.if(hit, x, None{})) : Maybe<&2, R.Record>}:
  match m hit:
    case Some{+rec} _:
      h
    case None{} False{}:
      h
    case None{} True{}:
      Empty.absurd({raw(id, xs) == Some{x} : Maybe<&2, R.Record>},
        M1.clash(Equal.trans(Bool, False{}, String.eq(N.Intake.source(x), src), True{},
          Equal.sym(Bool, String.eq(N.Intake.source(x), src), False{}, eo), e)))

# one more record ahead, the source's or not
def source_step(
  own: Bool,
  hit: Bool,
  m: Maybe<&2, R.Record>,
  +id: String,
  +src: String,
  +x: R.Record,
  +xs: List<&2, R.Record>,
  eo: {String.eq(N.Intake.source(x), src) == own : Bool},
  eh: {String.eq(L.Live.id(x), id) == hit : Bool},
  h: {raw(id, xs) == m : Maybe<&2, R.Record>},
  e: {mine(src, F.either(R.Record, m, I.Ids.kept.if(hit, x, None{}))) == True{} : Bool}
) -> {raw(id, N.Intake.put(own, x, xs)) == F.either(R.Record, m, I.Ids.kept.if(hit, x, None{})) : Maybe<&2, R.Record>}:
  match own:
    case True{}:
      %Equal.sym(Bool, String.eq(L.Live.id(x), id), hit, eh)
        : {F.either(R.Record, raw(id, xs), I.Ids.kept.if(_, x, None{}))
          == F.either(R.Record, m, I.Ids.kept.if(hit, x, None{})) : Maybe<&2, R.Record>}
      %Equal.sym(Maybe<&2, R.Record>, raw(id, xs), m, h)
        : {F.either(R.Record, _, I.Ids.kept.if(hit, x, None{}))
          == F.either(R.Record, m, I.Ids.kept.if(hit, x, None{})) : Maybe<&2, R.Record>}
      {==}
    case False{}:
      other_step(m, hit, id, src, x, xs, eo, h, e)

# the last record of an id, when it is the source's, is the last of the
# source's own
law raw_source:
  for +src: String
  for +id: String
  for xs: List<&2, R.Record>
  for +e: {mine(src, raw(id, xs)) == True{} : Bool}
  {raw(id, N.Intake.of_source(src, xs)) == raw(id, xs) : Maybe<&2, R.Record>}

def raw_source(src, id, xs, e):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      source_step(String.eq(N.Intake.source(x), src), String.eq(L.Live.id(x), id), raw(id, rest), id, src, x,
        N.Intake.of_source(src, rest), {==}, {==},
        raw_source(src, id, rest,
          mine_rest(src, raw(id, rest), I.Ids.kept.if(String.eq(L.Live.id(x), id), x, None{}), e)), e)

# a source's current record of an id is what its last record says, when that
# is the source's
def find_source(
  +src: String,
  +id: String,
  +all: List<&2, R.Record>,
  e: {mine(src, raw(id, all)) == True{} : Bool}
) -> {L.Live.find(id, N.Intake.of_source(src, all)) == I.Ids.now(raw(id, all)) : Maybe<&2, R.Record>}:
  %raw_source(src, id, all, e)
    : {L.Live.find(id, N.Intake.of_source(src, all)) == I.Ids.now(_) : Maybe<&2, R.Record>}
  raw_find(id, N.Intake.of_source(src, all))

# a last record, when there is one, has the id
def named(+id: String, m: Maybe<&2, R.Record>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{rec}:
      String.eq(L.Live.id(rec), id)

# the last of others, or the first
def named_step(
  m: Maybe<&2, R.Record>,
  hit: Bool,
  +id: String,
  +x: R.Record,
  eh: {String.eq(L.Live.id(x), id) == hit : Bool},
  h: {named(id, m) == True{} : Bool}
) -> {named(id, F.either(R.Record, m, I.Ids.kept.if(hit, x, None{}))) == True{} : Bool}:
  match m hit:
    case Some{+rec} _:
      h
    case None{} True{}:
      eh
    case None{} False{}:
      {==}

law raw_named:
  for +id: String
  for xs: List<&2, R.Record>
  {named(id, raw(id, xs)) == True{} : Bool}

def raw_named(id, xs):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      named_step(raw(id, rest), String.eq(L.Live.id(x), id), id, x, {==}, raw_named(id, rest))

# --- what is known of the source ---

# what is found of the source for an id of the input, by its last record
def found_is(
  +src: String,
  +id: String,
  +x: R.Record,
  +all: List<&2, R.Record>,
  +m: Maybe<&2, R.Record>,
  +em: {raw(L.Live.id(x), all) == m : Maybe<&2, R.Record>},
  eo: {mine(src, m) == True{} : Bool},
  h: {String.eq(L.Live.id(x), id) == True{} : Bool}
) -> {L.Live.find(id, N.Intake.of_source(src, all)) == I.Ids.now(m) : Maybe<&2, R.Record>}:
  %M3.eq_true(L.Live.id(x), id, h)
    : {L.Live.find(_, N.Intake.of_source(src, all)) == I.Ids.now(m) : Maybe<&2, R.Record>}
  %em : {L.Live.find(L.Live.id(x), N.Intake.of_source(src, all)) == I.Ids.now(_) : Maybe<&2, R.Record>}
  find_source(src, L.Live.id(x), all,
    %Equal.sym(Maybe<&2, R.Record>, raw(L.Live.id(x), all), m, em) : {mine(src, _) == True{} : Bool}
    eo)

# nothing is nothing, there or not
def pick_none(w: Bool) -> {Bool.pick(Maybe<&2, R.Record>, w, None{}, None{}) == None{} : Maybe<&2, R.Record>}:
  match w:
    case True{}:
      {==}
    case False{}:
      {==}

# an id with nothing current adds nothing
def none_more(
  hit: Bool,
  +w: Bool,
  +p: Maybe<&2, R.Record>,
  +f: Maybe<&2, R.Record>,
  fx: {hit == True{} : Bool} -> {f == None{} : Maybe<&2, R.Record>},
  ih: {p == Bool.pick(Maybe<&2, R.Record>, w, f, None{}) : Maybe<&2, R.Record>}
) -> {p == Bool.pick(Maybe<&2, R.Record>, Bool.or(hit, w), f, None{}) : Maybe<&2, R.Record>}:
  match hit:
    case False{}:
      ih
    case True{}:
      +n : {f == None{} : Maybe<&2, R.Record>} = fx({==})
      %Equal.sym(Maybe<&2, R.Record>, f, None{}, n) : {p == _ : Maybe<&2, R.Record>}
      Equal.trans(Maybe<&2, R.Record>, p, Bool.pick(Maybe<&2, R.Record>, w, f, None{}), None{}, ih,
        (%Equal.sym(Maybe<&2, R.Record>, f, None{}, n)
          : {Bool.pick(Maybe<&2, R.Record>, w, _, None{}) == None{} : Maybe<&2, R.Record>}
          pick_none(w)))

# a current record ahead of others is what is picked for its id
def some_more(
  hit: Bool,
  +w: Bool,
  +id: String,
  +rec: R.Record,
  +p: Maybe<&2, R.Record>,
  +f: Maybe<&2, R.Record>,
  er: {String.eq(L.Live.id(rec), id) == hit : Bool},
  fx: {hit == True{} : Bool} -> {f == Some{rec} : Maybe<&2, R.Record>},
  ih: {p == Bool.pick(Maybe<&2, R.Record>, w, f, None{}) : Maybe<&2, R.Record>}
) -> {L.Live.pick.if(String.eq(L.Live.id(rec), id), rec, p)
    == Bool.pick(Maybe<&2, R.Record>, Bool.or(hit, w), f, None{}) : Maybe<&2, R.Record>}:
  match hit:
    case False{}:
      %Equal.sym(Bool, String.eq(L.Live.id(rec), id), False{}, er)
        : {L.Live.pick.if(_, rec, p) == Bool.pick(Maybe<&2, R.Record>, w, f, None{}) : Maybe<&2, R.Record>}
      ih
    case True{}:
      %Equal.sym(Bool, String.eq(L.Live.id(rec), id), True{}, er)
        : {L.Live.pick.if(_, rec, p) == f : Maybe<&2, R.Record>}
      Equal.sym(Maybe<&2, R.Record>, f, Some{rec}, fx({==}))

# what is known by the last records of the rest of an input's ids
def Known(
  +src: String,
  +id: String,
  +rest: List<&2, R.Record>,
  +all: List<&2, R.Record>
) -> Type:
  @+rs: List<&2, R.Record> -> {N.Intake.known(src, raws(rest, all)) == Some{rs} : Maybe<&2, List<&2, R.Record>>}
    -> {L.Live.pick(id, rs) == Bool.pick(Maybe<&2, R.Record>, L.Live.has(id, rest),
      L.Live.find(id, N.Intake.of_source(src, all)), None{}) : Maybe<&2, R.Record>}

# the last record of one more id: the source's and no removal, or a removal,
# or another source's, when nothing is known
def known_some(
  own: Bool,
  gone: Bool,
  k: Maybe<&2, List<&2, R.Record>>,
  +rec: R.Record,
  +src: String,
  +id: String,
  +x: R.Record,
  +rest: List<&2, R.Record>,
  +all: List<&2, R.Record>,
  +recs: List<&2, R.Record>,
  em: {raw(L.Live.id(x), all) == Some{rec} : Maybe<&2, R.Record>},
  en: {String.eq(L.Live.id(rec), L.Live.id(x)) == True{} : Bool},
  eo: {String.eq(N.Intake.source(rec), src) == own : Bool},
  eg: {L.Live.gone(rec) == gone : Bool},
  ek: {N.Intake.known(src, raws(rest, all)) == k : Maybe<&2, List<&2, R.Record>>},
  e: {N.Intake.known.put(own, gone, rec, k) == Some{recs} : Maybe<&2, List<&2, R.Record>>},
  ih: Known(src, id, rest, all)
) -> {L.Live.pick(id, recs) == Bool.pick(Maybe<&2, R.Record>, L.Live.has(id, x <> rest),
      L.Live.find(id, N.Intake.of_source(src, all)), None{}) : Maybe<&2, R.Record>}:
  match own gone k:
    case True{} True{} _:
      none_more(String.eq(L.Live.id(x), id), L.Live.has(id, rest), L.Live.pick(id, recs),
        L.Live.find(id, N.Intake.of_source(src, all)),
        h => Equal.trans(Maybe<&2, R.Record>, L.Live.find(id, N.Intake.of_source(src, all)), I.Ids.now(Some{rec}),
          None{}, found_is(src, id, x, all, Some{rec}, em, eo, h),
          (%Equal.sym(Bool, L.Live.gone(rec), True{}, eg)
            : {Bool.pick(Maybe<&2, R.Record>, _, None{}, Some{rec}) == None{} : Maybe<&2, R.Record>}
            {==})),
        ih(recs)(Equal.trans(Maybe<&2, List<&2, R.Record>>, N.Intake.known(src, raws(rest, all)), k, Some{recs},
          ek, e)))
    case True{} False{} Some{+rs}:
      %some_eq(List<&2, R.Record>, rec <> rs, recs, e)
        : {L.Live.pick(id, _) == Bool.pick(Maybe<&2, R.Record>, L.Live.has(id, x <> rest),
          L.Live.find(id, N.Intake.of_source(src, all)), None{}) : Maybe<&2, R.Record>}
      some_more(String.eq(L.Live.id(x), id), L.Live.has(id, rest), id, rec, L.Live.pick(id, rs),
        L.Live.find(id, N.Intake.of_source(src, all)),
        (%M3.eq_true(L.Live.id(rec), L.Live.id(x), en) : {String.eq(L.Live.id(rec), id) == String.eq(_, id) : Bool}
          {==}),
        h => Equal.trans(Maybe<&2, R.Record>, L.Live.find(id, N.Intake.of_source(src, all)), I.Ids.now(Some{rec}),
          Some{rec}, found_is(src, id, x, all, Some{rec}, em, eo, h),
          (%Equal.sym(Bool, L.Live.gone(rec), False{}, eg)
            : {Bool.pick(Maybe<&2, R.Record>, _, None{}, Some{rec}) == Some{rec} : Maybe<&2, R.Record>}
            {==})),
        ih(rs)(ek))
    case True{} False{} None{}:
      Empty.absurd({L.Live.pick(id, recs) == Bool.pick(Maybe<&2, R.Record>, L.Live.has(id, x <> rest),
        L.Live.find(id, N.Intake.of_source(src, all)), None{}) : Maybe<&2, R.Record>},
        none_some(List<&2, R.Record>, recs, e))
    case False{} _ _:
      Empty.absurd({L.Live.pick(id, recs) == Bool.pick(Maybe<&2, R.Record>, L.Live.has(id, x <> rest),
        L.Live.find(id, N.Intake.of_source(src, all)), None{}) : Maybe<&2, R.Record>},
        none_some(List<&2, R.Record>, recs, e))

# the last record of one more id, if there is one
def known_step(
  m: Maybe<&2, R.Record>,
  +src: String,
  +id: String,
  +x: R.Record,
  +rest: List<&2, R.Record>,
  +all: List<&2, R.Record>,
  +recs: List<&2, R.Record>,
  em: {raw(L.Live.id(x), all) == m : Maybe<&2, R.Record>},
  en: {named(L.Live.id(x), m) == True{} : Bool},
  e: {N.Intake.known(src, m <> raws(rest, all)) == Some{recs} : Maybe<&2, List<&2, R.Record>>},
  ih: Known(src, id, rest, all)
) -> {L.Live.pick(id, recs) == Bool.pick(Maybe<&2, R.Record>, L.Live.has(id, x <> rest),
      L.Live.find(id, N.Intake.of_source(src, all)), None{}) : Maybe<&2, R.Record>}:
  match m:
    case None{}:
      none_more(String.eq(L.Live.id(x), id), L.Live.has(id, rest), L.Live.pick(id, recs),
        L.Live.find(id, N.Intake.of_source(src, all)), h => found_is(src, id, x, all, None{}, em, {==}, h),
        ih(recs)(e))
    case Some{+rec}:
      known_some(String.eq(N.Intake.source(rec), src), L.Live.gone(rec), N.Intake.known(src, raws(rest, all)), rec, src,
        id, x, rest, all, recs, em, en, {==}, {==}, {==}, e, ih)

# of what is known by an input's ids, an id picks what is found of the source
# when the input has it, and else nothing
law known_pick:
  for +src: String
  for +id: String
  for xs: List<&2, R.Record>
  for +all: List<&2, R.Record>
  for +recs: List<&2, R.Record>
  for e: {N.Intake.known(src, raws(xs, all)) == Some{recs} : Maybe<&2, List<&2, R.Record>>}
  {L.Live.pick(id, recs) == Bool.pick(Maybe<&2, R.Record>, L.Live.has(id, xs),
    L.Live.find(id, N.Intake.of_source(src, all)), None{}) : Maybe<&2, R.Record>}

def known_pick(src, id, xs, all, recs, e):
  match xs:
    case Nil{}:
      %some_eq(List<&2, R.Record>, [], recs, e) : {L.Live.pick(id, _) == None{} : Maybe<&2, R.Record>}
      {==}
    case Con{+x, +rest}:
      known_step(raw(L.Live.id(x), all), src, id, x, rest, all, recs, {==}, raw_named(L.Live.id(x), all), e,
        rs => er => known_pick(src, id, rest, all, rs, er))

# --- what a run appends ---

# the id of every record of ys is one of those of xs
def within(ys: List<&2, R.Record>, +xs: List<&2, R.Record>) -> Bool:
  match ys:
    case Nil{}:
      True{}
    case Con{y, rest}:
      Bool.and(L.Live.has(L.Live.id(y), xs), within(rest, xs))

# a record more leaves them so
law within_more:
  for ys: List<&2, R.Record>
  for +x: R.Record
  for +xs: List<&2, R.Record>
  for +e: {within(ys, xs) == True{} : Bool}
  {within(ys, x <> xs) == True{} : Bool}

def within_more(ys, x, xs, e):
  match ys:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      both(L.Live.has(L.Live.id(y), x <> xs), within(rest, x <> xs),
        M2.or_t(String.eq(L.Live.id(x), L.Live.id(y)), L.Live.has(L.Live.id(y), xs),
          M1.and_l(L.Live.has(L.Live.id(y), xs), within(rest, xs), e)),
        within_more(rest, x, xs, M1.and_r(L.Live.has(L.Live.id(y), xs), within(rest, xs), e)))

# the first of records has its id
def first_has(+x: R.Record, +rest: List<&2, R.Record>) -> {L.Live.has(L.Live.id(x), x <> rest) == True{} : Bool}:
  %Equal.sym(Bool, String.eq(L.Live.id(x), L.Live.id(x)), True{}, P7.eq_refl(L.Live.id(x)))
    : {Bool.or(_, L.Live.has(L.Live.id(x), rest)) == True{} : Bool}
  {==}

# records have their own ids
law within_self:
  for xs: List<&2, R.Record>
  {within(xs, xs) == True{} : Bool}

def within_self(xs):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      both(L.Live.has(L.Live.id(x), x <> rest), within(rest, x <> rest), first_has(x, rest),
        within_more(rest, x, rest, within_self(rest)))

# an id of the input picks the same of what is known and of the shards
def same_pick(
  +id: String,
  +xs: List<&2, R.Record>,
  +src: String,
  +all: List<&2, R.Record>,
  +bs: List<&2, List<&2, R.Record>>,
  +recs: List<&2, R.Record>,
  n: {L.Live.has(id, xs) == True{} : Bool},
  e: {N.Intake.known(src, raws(xs, all)) == Some{recs} : Maybe<&2, List<&2, R.Record>>},
  hs: {D1.flat(bs) == N.Intake.of_source(src, all) : List<&2, R.Record>}
) -> {L.Live.pick(id, recs) == L.Live.pick(id, D1.after(bs, [])) : Maybe<&2, R.Record>}:
  %Equal.sym(Maybe<&2, R.Record>, L.Live.pick(id, D1.after(bs, [])), L.Live.find(id, D1.flat(bs)),
    P3.pick_after(id, bs))
    : {L.Live.pick(id, recs) == _ : Maybe<&2, R.Record>}
  %Equal.sym(List<&2, R.Record>, D1.flat(bs), N.Intake.of_source(src, all), hs)
    : {L.Live.pick(id, recs) == L.Live.find(id, _) : Maybe<&2, R.Record>}
  %n
    : {L.Live.pick(id, recs) == Bool.pick(Maybe<&2, R.Record>, _, L.Live.find(id, N.Intake.of_source(src, all)), None{})
      : Maybe<&2, R.Record>}
  known_pick(src, id, xs, all, recs, e)

# records of the input give the same against what is known and the shards
law each_same:
  for ys: List<&2, R.Record>
  for +xs: List<&2, R.Record>
  for +src: String
  for +all: List<&2, R.Record>
  for +bs: List<&2, List<&2, R.Record>>
  for +recs: List<&2, R.Record>
  for +n: {within(ys, xs) == True{} : Bool}
  for +e: {N.Intake.known(src, raws(xs, all)) == Some{recs} : Maybe<&2, List<&2, R.Record>>}
  for +hs: {D1.flat(bs) == N.Intake.of_source(src, all) : List<&2, R.Record>}
  {D2.each(recs, ys) == D2.each(D1.after(bs, []), ys) : List<&2, R.Record>}

def each_same(ys, xs, src, all, bs, recs, n, e, hs):
  match ys:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      %each_same(rest, xs, src, all, bs, recs, M1.and_r(L.Live.has(L.Live.id(y), xs), within(rest, xs), n), e, hs)
        : {N.Intake.vs(L.Live.pick(L.Live.id(y), recs), y, D2.each(recs, rest))
          == N.Intake.vs(L.Live.pick(L.Live.id(y), D1.after(bs, [])), y, _) : List<&2, R.Record>}
      %same_pick(L.Live.id(y), xs, src, all, bs, recs,
        M1.and_l(L.Live.has(L.Live.id(y), xs), within(rest, xs), n), e, hs)
        : {N.Intake.vs(L.Live.pick(L.Live.id(y), recs), y, D2.each(recs, rest))
          == N.Intake.vs(_, y, D2.each(recs, rest)) : List<&2, R.Record>}
      {==}

# what a run knows of the source is recs
def Given(
  src: String,
  xs: List<&2, R.Record>,
  top: Nat,
  got: I.Known,
  log: List<&2, F.Batch>,
  recs: List<&2, R.Record>
) -> Type:
  {Laws.current(src, xs, top, got, log) == Some{recs} : Maybe<&2, List<&2, R.Record>>}

# what a run finds, as the last records of the log
def current_raws(
  +src: String,
  +xs: List<&2, R.Record>,
  +top: Nat,
  +covered: U32,
  +keys: List<&2, U32>,
  +news: List<&2, U32>,
  +olds: List<&2, U32>,
  +log: List<&2, F.Batch>,
  +recs: List<&2, R.Record>,
  hn: F.numbered(log, log),
  hb: F.begun_all(log),
  ht: Laws.counted(log, top),
  hm: Laws.noted(log, covered, List.append(&2, U32, news, olds)),
  w: {keyed(xs, keys) == True{} : Bool},
  e: Given(src, xs, top, Laws.known(keys, covered, news, olds, log), log, recs)
) -> {N.Intake.known(src, raws(xs, F.flat(log))) == Some{recs} : Maybe<&2, List<&2, R.Record>>}:
  %lasts_raws(xs, top, covered, keys, news, olds, log, hn, hb, ht, hm, w)
    : {N.Intake.known(src, _) == Some{recs} : Maybe<&2, List<&2, R.Record>>}
  %known_notes(keys, covered, news, olds, log)
    : {Laws.current(src, xs, top, _, log) == Some{recs} : Maybe<&2, List<&2, R.Record>>}
  e

def Laws.same_as_the_shards(cap, src, input, top, covered, news, olds, log, bs, recs, hn, hb, ht, hm, hc, hf, hs, e):
  %Equal.sym(List<&2, R.Record>, L.Live.held(S.Shard.pack(cap, 1, D1.after(bs, []))), D1.after(bs, []),
    P3.held_after(cap, bs, hc, hf))
    : {N.Intake.ones(recs, Laws.given(src, input)) == N.Intake.ones(_, Laws.given(src, input)) : List<&2, R.Record>}
  %Equal.sym(List<&2, R.Record>, N.Intake.ones(recs, Laws.given(src, input)), D2.each(recs, Laws.given(src, input)),
    RC.input_each(recs, Laws.given(src, input)))
    : {_ == N.Intake.ones(D1.after(bs, []), Laws.given(src, input)) : List<&2, R.Record>}
  %Equal.sym(List<&2, R.Record>, N.Intake.ones(D1.after(bs, []), Laws.given(src, input)),
    D2.each(D1.after(bs, []), Laws.given(src, input)), RC.input_each(D1.after(bs, []), Laws.given(src, input)))
    : {D2.each(recs, Laws.given(src, input)) == _ : List<&2, R.Record>}
  each_same(Laws.given(src, input), Laws.given(src, input), src, F.flat(log), bs, recs,
    within_self(Laws.given(src, input)),
    current_raws(src, Laws.given(src, input), top, covered, I.Ids.keys(input), news, olds, log, recs, hn, hb, ht, hm,
      keyed_given(src, input), e), hs)

# --- what a run leaves out ---

# a record found that is x word for word is so only when l holds
def fine(+x: R.Record, m: Maybe<&2, R.Record>, l: Bool) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{rec}:
      Bool.or(Bool.not(N.Intake.same(rec, x)), l)

# what holds by one reason holds by one it gives
def or_mono(
  a: Bool,
  l: Bool,
  -k: Bool,
  e: {Bool.or(a, l) == True{} : Bool},
  f: {l == True{} : Bool} -> {k == True{} : Bool}
) -> {Bool.or(a, k) == True{} : Bool}:
  match a l:
    case True{} _:
      {==}
    case False{} True{}:
      f({==})
    case False{} False{}:
      Empty.absurd({k == True{} : Bool}, M1.clash(e))

def fine_mono(
  +x: R.Record,
  m: Maybe<&2, R.Record>,
  +l: Bool,
  -k: Bool,
  e: {fine(x, m, l) == True{} : Bool},
  f: {l == True{} : Bool} -> {k == True{} : Bool}
) -> {fine(x, m, k) == True{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{+rec}:
      or_mono(Bool.not(N.Intake.same(rec, x)), l, k, e, f)

# a record is itself or it is not x
def fine_self(same: Bool, l: Bool) -> {Bool.or(Bool.not(same), Bool.or(same, l)) == True{} : Bool}:
  match same:
    case True{}:
      {==}
    case False{}:
      {==}

# one of two is found
def fine_either(
  +x: R.Record,
  a: Maybe<&2, R.Record>,
  -b: Maybe<&2, R.Record>,
  +l: Bool,
  ea: {fine(x, a, l) == True{} : Bool},
  eb: {fine(x, b, l) == True{} : Bool}
) -> {fine(x, F.either(R.Record, a, b), l) == True{} : Bool}:
  match a:
    case None{}:
      eb
    case Some{+rec}:
      ea

# a record kept for its id, or not
def fine_kept(
  hit: Bool,
  +x: R.Record,
  +rec: R.Record,
  +l: Bool,
  e: {fine(x, Some{rec}, l) == True{} : Bool}
) -> {fine(x, I.Ids.kept.if(hit, rec, None{}), l) == True{} : Bool}:
  match hit:
    case True{}:
      e
    case False{}:
      {==}

def fine_kept_of(
  m: Maybe<&2, R.Record>,
  +x: R.Record,
  +id: String,
  +l: Bool,
  e: {fine(x, m, l) == True{} : Bool}
) -> {fine(x, I.Ids.kept(id, m, None{}), l) == True{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{+rec}:
      fine_kept(String.eq(L.Live.id(rec), id), x, rec, l, e)

# the last record with an id is one of the records
law fine_raw:
  for +x: R.Record
  for +id: String
  for xs: List<&2, R.Record>
  {fine(x, raw(id, xs), Laws.logged(x, xs)) == True{} : Bool}

def fine_raw(x, id, xs):
  match xs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      fine_either(x, raw(id, rest), I.Ids.kept.if(String.eq(L.Live.id(y), id), y, None{}),
        Laws.logged(x, y <> rest),
        fine_mono(x, raw(id, rest), Laws.logged(x, rest), Laws.logged(x, y <> rest), fine_raw(x, id, rest),
          h => M2.or_t(N.Intake.same(y, x), Laws.logged(x, rest), h)),
        fine_kept(String.eq(L.Live.id(y), id), x, y, Laws.logged(x, y <> rest),
          fine_self(N.Intake.same(y, x), Laws.logged(x, rest))))

# the line at a byte or another
def fine_line(
  hit: Bool,
  +x: R.Record,
  +rec: R.Record,
  +m: Maybe<&2, R.Record>,
  +l: Bool,
  h: {fine(x, m, l) == True{} : Bool}
) -> {fine(x, Bool.pick(Maybe<&2, R.Record>, hit, Some{rec}, m), Bool.or(N.Intake.same(rec, x), l)) == True{} : Bool}:
  match hit:
    case True{}:
      fine_self(N.Intake.same(rec, x), l)
    case False{}:
      fine_mono(x, m, l, Bool.or(N.Intake.same(rec, x), l), h, e => M2.or_t(N.Intake.same(rec, x), l, e))

# the line that begins at a byte is one of the lines
law fine_at:
  for +x: R.Record
  for +off: U32
  for ls: List<&2, F.Line>
  {fine(x, F.line_at(off, ls), Laws.logged(x, F.recs(ls))) == True{} : Bool}

def fine_at(x, off, ls):
  match ls:
    case Nil{}:
      {==}
    case Con{F.Line{+at, +rec}, +rest}:
      fine_line(U32.is_eq(at, off), x, rec, F.line_at(off, rest), Laws.logged(x, F.recs(rest)), fine_at(x, off, rest))

# a batch read whole
def fine_whole(
  +x: R.Record,
  +id: String,
  +ls: List<&2, F.Line>
) ->{fine(x, F.whole(id, ls, None{}), Laws.logged(x, F.recs(ls))) == True{} : Bool}:
  %Equal.sym(Maybe<&2, R.Record>, F.whole(id, ls, None{}), raw(id, F.recs(ls)), whole_raw(id, ls))
    : {fine(x, _, Laws.logged(x, F.recs(ls))) == True{} : Bool}
  fine_raw(x, id, F.recs(ls))

# whatever is asked of a batch, what is found is one of its records
def fine_found(
  ask: I.Ask,
  +x: R.Record,
  +id: String,
  +ls: List<&2, F.Line>
) ->{fine(x, F.found(ask, id, ls), Laws.logged(x, F.recs(ls))) == True{} : Bool}:
  match ask:
    case I.Skip{}:
      {==}
    case I.At{+off}:
      fine_either(x, I.Ids.kept(id, F.line_at(off, ls), None{}), F.whole(id, ls, None{}), Laws.logged(x, F.recs(ls)),
        fine_kept_of(F.line_at(off, ls), x, id, Laws.logged(x, F.recs(ls)), fine_at(x, off, ls)), fine_whole(x, id, ls))
    case I.Whole{}:
      fine_whole(x, id, ls)

# a record of two lists
law logged_app:
  for +x: R.Record
  for xs: List<&2, R.Record>
  for +ys: List<&2, R.Record>
  {Laws.logged(x, List.append(&2, R.Record, xs, ys)) == Bool.or(Laws.logged(x, xs), Laws.logged(x, ys)) : Bool}

def logged_app(x, xs, ys):
  match xs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      %Equal.sym(Bool, Laws.logged(x, List.append(&2, R.Record, rest, ys)),
        Bool.or(Laws.logged(x, rest), Laws.logged(x, ys)), logged_app(x, rest, ys))
        : {Bool.or(N.Intake.same(y, x), _) == Bool.or(Laws.logged(x, y <> rest), Laws.logged(x, ys)) : Bool}
      Equal.sym(Bool, Bool.or(Bool.or(N.Intake.same(y, x), Laws.logged(x, rest)), Laws.logged(x, ys)),
        Bool.or(N.Intake.same(y, x), Bool.or(Laws.logged(x, rest), Laws.logged(x, ys))),
        M2.or_assoc(N.Intake.same(y, x), Laws.logged(x, rest), Laws.logged(x, ys)))

# the first holds, or the second
def or_l(a: Bool, -b: Bool, e: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({b == True{} : Bool}, M1.clash(e))

# the batch's records or the others'
def batch_or(
  hit: Bool,
  +x: R.Record,
  +ls: List<&2, F.Line>,
  +others: List<&2, F.Line>,
  +rest: List<&2, F.Batch>,
  h: {Laws.logged(x, F.recs(others)) == True{} : Bool} -> {Laws.logged(x, F.flat(rest)) == True{} : Bool},
  e: {Laws.logged(x, F.recs(Bool.pick(List<&2, F.Line>, hit, ls, others))) == True{} : Bool}
) -> {Bool.or(Laws.logged(x, F.flat(rest)), Laws.logged(x, F.recs(ls))) == True{} : Bool}:
  match hit:
    case True{}:
      M2.or_t(Laws.logged(x, F.flat(rest)), Laws.logged(x, F.recs(ls)), e)
    case False{}:
      or_l(Laws.logged(x, F.flat(rest)), Laws.logged(x, F.recs(ls)), h(e))

# the batch of a number is one of the log's, or has no lines
def batch_logged(
  hit: Bool,
  +x: R.Record,
  +ls: List<&2, F.Line>,
  +others: List<&2, F.Line>,
  +rest: List<&2, F.Batch>,
  h: {Laws.logged(x, F.recs(others)) == True{} : Bool} -> {Laws.logged(x, F.flat(rest)) == True{} : Bool},
  e: {Laws.logged(x, F.recs(Bool.pick(List<&2, F.Line>, hit, ls, others))) == True{} : Bool}
) -> {Laws.logged(x, List.append(&2, R.Record, F.flat(rest), F.recs(ls))) == True{} : Bool}:
  %Equal.sym(Bool, Laws.logged(x, List.append(&2, R.Record, F.flat(rest), F.recs(ls))),
    Bool.or(Laws.logged(x, F.flat(rest)), Laws.logged(x, F.recs(ls))), logged_app(x, F.flat(rest), F.recs(ls)))
    : {_ == True{} : Bool}
  batch_or(hit, x, ls, others, rest, h, e)

law lines_logged:
  for +x: R.Record
  for +num: U32
  for log: List<&2, F.Batch>
  for e: {Laws.logged(x, F.recs(F.lines(num, log))) == True{} : Bool}
  {Laws.logged(x, F.flat(log)) == True{} : Bool}

def lines_logged(x, num, log, e):
  match log:
    case Nil{}:
      e
    case Con{F.Batch{+at, +ls}, +rest}:
      batch_logged(U32.is_eq(at, num), x, ls, F.lines(num, rest), rest, h => lines_logged(x, num, rest, h), e)

# whatever batches are asked, what is found is one of the log's records
law fine_asked:
  for +x: R.Record
  for asks: List<&2, I.Asked>
  for +id: String
  for +log: List<&2, F.Batch>
  {fine(x, Laws.asked(asks, id, log), Laws.logged(x, F.flat(log))) == True{} : Bool}

def fine_asked(x, asks, id, log):
  match asks:
    case Nil{}:
      {==}
    case Con{I.Asked{+num, +ask}, +rest}:
      fine_either(x, F.found(ask, id, F.lines(num, log)), Laws.asked(rest, id, log), Laws.logged(x, F.flat(log)),
        fine_mono(x, F.found(ask, id, F.lines(num, log)), Laws.logged(x, F.recs(F.lines(num, log))),
          Laws.logged(x, F.flat(log)), fine_found(ask, x, id, F.lines(num, log)), h => lines_logged(x, num, log, h)),
        fine_asked(x, rest, id, log))

# every record found is
def fine_all(+x: R.Record, ms: List<&2, Maybe<&2, R.Record>>, +l: Bool) -> Bool:
  match ms:
    case Nil{}:
      True{}
    case Con{m, rest}:
      Bool.and(fine(x, m, l), fine_all(x, rest, l))

law fine_lasts:
  for +x: R.Record
  for xs: List<&2, R.Record>
  for +top: Nat
  for +covered: U32
  for +notes: List<&2, I.Note>
  for +log: List<&2, F.Batch>
  {fine_all(x, Laws.lasts(xs, top, covered, notes, log), Laws.logged(x, F.flat(log))) == True{} : Bool}

def fine_lasts(x, xs, top, covered, notes, log):
  match xs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      both(fine(x, Laws.asked(I.Ids.lines(top, covered, I.Ids.places(I.Ids.key(L.Live.id(y)), notes)),
          L.Live.id(y), log), Laws.logged(x, F.flat(log))),
        fine_all(x, Laws.lasts(rest, top, covered, notes, log), Laws.logged(x, F.flat(log))),
        fine_asked(x, I.Ids.lines(top, covered, I.Ids.places(I.Ids.key(L.Live.id(y)), notes)), L.Live.id(y), log),
        fine_lasts(x, rest, top, covered, notes, log))

# a record ahead of others is picked, or one of them
def fine_picked(
  hit: Bool,
  +x: R.Record,
  +rec: R.Record,
  +m: Maybe<&2, R.Record>,
  +l: Bool,
  f: {fine(x, Some{rec}, l) == True{} : Bool},
  h: {fine(x, m, l) == True{} : Bool}
) -> {fine(x, L.Live.pick.if(hit, rec, m), l) == True{} : Bool}:
  match hit:
    case True{}:
      f
    case False{}:
      h

# what an id picks of what is known is fine
def Picks(+x: R.Record, +id: String, +k: Maybe<&2, List<&2, R.Record>>, +l: Bool) -> Type:
  @+rs: List<&2, R.Record> -> {k == Some{rs} : Maybe<&2, List<&2, R.Record>>}
    -> {fine(x, L.Live.pick(id, rs), l) == True{} : Bool}

# what is known is some of what was found
def fine_put(
  own: Bool,
  gone: Bool,
  k: Maybe<&2, List<&2, R.Record>>,
  +x: R.Record,
  +id: String,
  +rec: R.Record,
  +recs: List<&2, R.Record>,
  +l: Bool,
  f: {fine(x, Some{rec}, l) == True{} : Bool},
  e: {N.Intake.known.put(own, gone, rec, k) == Some{recs} : Maybe<&2, List<&2, R.Record>>},
  ih: Picks(x, id, k, l)
) -> {fine(x, L.Live.pick(id, recs), l) == True{} : Bool}:
  match own gone k:
    case True{} True{} _:
      ih(recs)(e)
    case True{} False{} Some{+rs}:
      %some_eq(List<&2, R.Record>, rec <> rs, recs, e) : {fine(x, L.Live.pick(id, _), l) == True{} : Bool}
      fine_picked(String.eq(L.Live.id(rec), id), x, rec, L.Live.pick(id, rs), l, f, ih(rs)({==}))
    case True{} False{} None{}:
      Empty.absurd({fine(x, L.Live.pick(id, recs), l) == True{} : Bool}, none_some(List<&2, R.Record>, recs, e))
    case False{} _ _:
      Empty.absurd({fine(x, L.Live.pick(id, recs), l) == True{} : Bool}, none_some(List<&2, R.Record>, recs, e))

law fine_known:
  for +x: R.Record
  for +id: String
  for +src: String
  for ms: List<&2, Maybe<&2, R.Record>>
  for +recs: List<&2, R.Record>
  for +l: Bool
  for +f: {fine_all(x, ms, l) == True{} : Bool}
  for e: {N.Intake.known(src, ms) == Some{recs} : Maybe<&2, List<&2, R.Record>>}
  {fine(x, L.Live.pick(id, recs), l) == True{} : Bool}

def fine_known(x, id, src, ms, recs, l, f, e):
  match ms:
    case Nil{}:
      %some_eq(List<&2, R.Record>, [], recs, e) : {fine(x, L.Live.pick(id, _), l) == True{} : Bool}
      {==}
    case Con{None{}, +rest}:
      fine_known(x, id, src, rest, recs, l, f, e)
    case Con{Some{+rec}, +rest}:
      fine_put(String.eq(N.Intake.source(rec), src), L.Live.gone(rec), N.Intake.known(src, rest), x, id, rec, recs, l,
        M1.and_l(fine(x, Some{rec}, l), fine_all(x, rest, l), f), e,
        rs => k => fine_known(x, id, src, rest, rs, l, M1.and_r(fine(x, Some{rec}, l), fine_all(x, rest, l), f), k))

# a run leaves a record out only when it found it word for word
def left_same(
  same: Bool,
  -x: R.Record,
  -l: Bool,
  e: {Bool.or(Bool.not(same), l) == True{} : Bool},
  o: {N.Intake.changed(same, x, []) == [] : List<&2, R.Record>}
) -> {l == True{} : Bool}:
  match same:
    case True{}:
      e
    case False{}:
      Empty.absurd({l == True{} : Bool}, M1.clash(%o : {False{} == List.is_empty(&2, R.Record, _) : Bool}
        {==}))

def left_out(
  m: Maybe<&2, R.Record>,
  +x: R.Record,
  -l: Bool,
  e: {fine(x, m, l) == True{} : Bool},
  o: {N.Intake.vs(m, x, []) == [] : List<&2, R.Record>}
) -> {l == True{} : Bool}:
  match m:
    case None{}:
      Empty.absurd({l == True{} : Bool}, M1.clash(%o : {False{} == List.is_empty(&2, R.Record, _) : Bool}
        {==}))
    case Some{+rec}:
      left_same(N.Intake.same(rec, x), x, l, e, o)

def Laws.left_out_is_logged(src, xs, top, got, log, recs, x, e, o):
  match got:
    case I.Known{+covered, +notes}:
      left_out(L.Live.pick(L.Live.id(x), recs), x, Laws.logged(x, F.flat(log)),
        fine_known(x, L.Live.id(x), src, Laws.lasts(xs, top, covered, notes, log), recs, Laws.logged(x, F.flat(log)),
          fine_lasts(x, xs, top, covered, notes, log), e), o)
