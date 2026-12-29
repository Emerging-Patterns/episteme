# proofs of laws/ShowFindsAnyId.bend
import Base
import ../src/record.bend as R
import ../src/live.bend as L
import ../src/ids.bend as I
import ../laws/ShowFindsAnyId.bend as Laws
import ./QuestionsRunWhileIngestWrites.bend as P1
import ./ShowReadsOneSource.bend as P2
import ./lemmas/BoolFacts.bend as M1
import ./lemmas/CurrentFacts.bend as M2
import ./lemmas/TextOrder.bend as M3

# --- one or the other ---

# nothing else than none after what there is
def either_none(-A: Data, a: Maybe<&2, A>) -> {Laws.either(A, a, None{}) == a : Maybe<&2, A>}:
  match a:
    case Some{val}:
      {==}
    case None{}:
      {==}

# the first of three, however they are paired
def either_assoc(
  -A: Data,
  a: Maybe<&2, A>,
  -b: Maybe<&2, A>,
  -c: Maybe<&2, A>
) -> {Laws.either(A, Laws.either(A, a, b), c) == Laws.either(A, a, Laws.either(A, b, c)) : Maybe<&2, A>}:
  match a:
    case Some{val}:
      {==}
    case None{}:
      {==}

# the same twice is it once
def either_twice(-A: Data, a: Maybe<&2, A>) -> {Laws.either(A, a, a) == a : Maybe<&2, A>}:
  match a:
    case Some{val}:
      {==}
    case None{}:
      {==}

# --- places ---

# the places of a note ahead of others
def put_app(
  hit: Bool,
  -pl: I.Place,
  -xs: List<&2, I.Place>,
  -ys: List<&2, I.Place>
) -> {I.Ids.places.put(hit, pl, List.append(&2, I.Place, xs, ys))
    == List.append(&2, I.Place, I.Ids.places.put(hit, pl, xs), ys) : List<&2, I.Place>}:
  match hit:
    case True{}:
      {==}
    case False{}:
      {==}

# the places of notes and more notes are those of each, in order
law places_app:
  for +key: U32
  for xs: List<&2, I.Note>
  for +ys: List<&2, I.Note>
  {I.Ids.places(key, List.append(&2, I.Note, xs, ys))
    == List.append(&2, I.Place, I.Ids.places(key, xs), I.Ids.places(key, ys)) : List<&2, I.Place>}

def places_app(key, xs, ys):
  match xs:
    case Nil{}:
      {==}
    case Con{I.Note{+at, +num, +off}, +rest}:
      %Equal.sym(List<&2, I.Place>, I.Ids.places(key, List.append(&2, I.Note, rest, ys)),
        List.append(&2, I.Place, I.Ids.places(key, rest), I.Ids.places(key, ys)), places_app(key, rest, ys))
        : {I.Ids.places.put(U32.is_eq(at, key), I.Place{num, off}, _)
          == List.append(&2, I.Place, I.Ids.places.put(U32.is_eq(at, key), I.Place{num, off}, I.Ids.places(key, rest)),
            I.Ids.places(key, ys)) : List<&2, I.Place>}
      put_app(U32.is_eq(at, key), I.Place{num, off}, I.Ids.places(key, rest), I.Ids.places(key, ys))

# a note goes on its shelf or not, and is had by its number when it does:
# notes with the number that are on another shelf there are none
def mine_put(
  hit: Bool,
  on: Bool,
  -key: U32,
  -nt: I.Note,
  -pl: I.Place,
  -xs: List<&2, I.Note>,
  -ps: List<&2, I.Place>,
  e: {I.Ids.places(key, nt <> xs) == I.Ids.places.put(hit, pl, I.Ids.places(key, xs)) : List<&2, I.Place>},
  h: {I.Ids.places(key, xs) == ps : List<&2, I.Place>},
  o: {Bool.or(Bool.not(hit), on) == True{} : Bool}
) -> {I.Ids.places(key, I.Ids.mine.put(on, nt, xs)) == I.Ids.places.put(hit, pl, ps) : List<&2, I.Place>}:
  match hit on:
    case True{} True{}:
      %h : {I.Ids.places(key, nt <> xs) == pl <> _ : List<&2, I.Place>}
      e
    case True{} False{}:
      Empty.absurd({I.Ids.places(key, xs) == pl <> ps : List<&2, I.Place>}, M1.clash(o))
    case False{} True{}:
      %h : {I.Ids.places(key, nt <> xs) == _ : List<&2, I.Place>}
      e
    case False{} False{}:
      h

# a number that is another is on its shelf
def same_shelf(
  hit: Bool,
  +at: U32,
  +key: U32,
  e: {U32.is_eq(at, key) == hit : Bool}
) -> {Bool.or(Bool.not(hit), U32.is_eq(I.Ids.shelf(at), I.Ids.shelf(key))) == True{} : Bool}:
  match hit:
    case False{}:
      {==}
    case True{}:
      %P1.u32_same(at, key, e) : {U32.is_eq(I.Ids.shelf(at), I.Ids.shelf(_)) == True{} : Bool}
      P1.u32_refl(I.Ids.shelf(at))

# a shelf has every place of a number whose shelf it is
law places_mine:
  for +key: U32
  for notes: List<&2, I.Note>
  {I.Ids.places(key, I.Ids.mine(I.Ids.shelf(key), notes)) == I.Ids.places(key, notes) : List<&2, I.Place>}

def places_mine(key, notes):
  match notes:
    case Nil{}:
      {==}
    case Con{I.Note{+at, +num, +off}, +rest}:
      mine_put(U32.is_eq(at, key), U32.is_eq(I.Ids.shelf(at), I.Ids.shelf(key)), key, I.Note{at, num, off},
        I.Place{num, off}, I.Ids.mine(I.Ids.shelf(key), rest), I.Ids.places(key, rest), {==},
        places_mine(key, rest), same_shelf(U32.is_eq(at, key), at, key, {==}))

# a place picked ahead of the rest or not, and what else there is
def pick_either(
  hit: Bool,
  -off: U32,
  -m: Maybe<&2, U32>,
  -n: Maybe<&2, U32>
) -> {I.Ids.place.or(hit, off, _u => Laws.either(U32, m, n))
    == Laws.either(U32, I.Ids.place.or(hit, off, _u => m), n) : Maybe<&2, U32>}:
  match hit:
    case True{}:
      {==}
    case False{}:
      {==}

# the first place of a batch among places and more is the first of them, else
# of those
law place_app:
  for +num: U32
  for ps: List<&2, I.Place>
  for +qs: List<&2, I.Place>
  {I.Ids.place(num, List.append(&2, I.Place, ps, qs))
    == Laws.either(U32, I.Ids.place(num, ps), I.Ids.place(num, qs)) : Maybe<&2, U32>}

def place_app(num, ps, qs):
  match ps:
    case Nil{}:
      {==}
    case Con{I.Place{+at, +off}, +rest}:
      %Equal.sym(Maybe<&2, U32>, I.Ids.place(num, List.append(&2, I.Place, rest, qs)),
        Laws.either(U32, I.Ids.place(num, rest), I.Ids.place(num, qs)), place_app(num, rest, qs))
        : {I.Ids.place.or(U32.is_eq(at, num), off, _u => _)
          == Laws.either(U32, I.Ids.place.or(U32.is_eq(at, num), off, _u => I.Ids.place(num, rest)),
            I.Ids.place(num, qs)) : Maybe<&2, U32>}
      pick_either(U32.is_eq(at, num), off, I.Ids.place(num, rest), I.Ids.place(num, qs))

# the same said with nothing between
def pick_split(
  hit: Bool,
  -off: U32,
  -m: Maybe<&2, U32>
) -> {I.Ids.place.or(hit, off, _u => m)
    == Laws.either(U32, Bool.pick(Maybe<&2, U32>, hit, Some{off}, None{}), m) : Maybe<&2, U32>}:
  match hit:
    case True{}:
      {==}
    case False{}:
      {==}

# nothing picked or nothing, and what else there is
def pick_none(
  hit: Bool,
  -m: Maybe<&2, U32>
) -> {m == Laws.either(U32, Bool.pick(Maybe<&2, U32>, hit, None{}, None{}), m) : Maybe<&2, U32>}:
  match hit:
    case True{}:
      {==}
    case False{}:
      {==}

# what there is, and it again or nothing
def twice_or_none(
  was: Bool,
  m: Maybe<&2, U32>
) -> {Laws.either(U32, m, Bool.pick(Maybe<&2, U32>, was, m, None{})) == m : Maybe<&2, U32>}:
  match was:
    case True{}:
      either_twice(U32, m)
    case False{}:
      either_none(U32, m)

# the first place of batch num among a note's and more: the note's when it is
# the batch's and has the number
def note_place(
  hit: Bool,
  same: Bool,
  -num: U32,
  -at: U32,
  -off: U32,
  -ps: List<&2, I.Place>,
  e: {U32.is_eq(at, num) == same : Bool}
) -> {I.Ids.place(num, I.Ids.places.put(hit, I.Place{at, off}, ps))
    == Laws.either(U32, Bool.pick(Maybe<&2, U32>, same,
      Bool.pick(Maybe<&2, U32>, hit, Some{off}, None{}), None{}), I.Ids.place(num, ps)) : Maybe<&2, U32>}:
  match hit:
    case False{}:
      match same:
        case True{}:
          {==}
        case False{}:
          {==}
    case True{}:
      %Equal.sym(Bool, U32.is_eq(at, num), same, e)
        : {I.Ids.place.or(_, off, _u => I.Ids.place(num, ps))
          == Laws.either(U32, Bool.pick(Maybe<&2, U32>, same, Some{off}, None{}), I.Ids.place(num, ps))
          : Maybe<&2, U32>}
      pick_split(same, off, I.Ids.place(num, ps))

# picked or not, both ways of saying which comes first
def same_pick(
  same: Bool,
  a: Maybe<&2, U32>,
  -b: Maybe<&2, U32>,
  -c: Maybe<&2, U32>
) -> {Laws.either(U32, Bool.pick(Maybe<&2, U32>, same, a, None{}),
      Laws.either(U32, Bool.pick(Maybe<&2, U32>, same, b, None{}), c))
    == Laws.either(U32, Bool.pick(Maybe<&2, U32>, same, Laws.either(U32, a, b), None{}), c) : Maybe<&2, U32>}:
  match same:
    case True{}:
      Equal.sym(Maybe<&2, U32>, Laws.either(U32, Laws.either(U32, a, b), c),
        Laws.either(U32, a, Laws.either(U32, b, c)), either_assoc(U32, a, b, c))
    case False{}:
      {==}

# the first place of batch num once the lines of batch at were noted ahead of
# notes: that of its last line with the number when it is that batch, else
# the one there was
law place_noted:
  for +key: U32
  for +num: U32
  for +at: U32
  for ls: List<&2, Laws.Line>
  for +notes: List<&2, I.Note>
  {I.Ids.place(num, I.Ids.places(key, Laws.noted(ls, at, notes)))
    == Laws.either(U32, Bool.pick(Maybe<&2, U32>, U32.is_eq(at, num), Laws.last_with(key, ls), None{}),
      I.Ids.place(num, I.Ids.places(key, notes))) : Maybe<&2, U32>}

def place_noted(key, num, at, ls, notes):
  match ls:
    case Nil{}:
      pick_none(U32.is_eq(at, num), I.Ids.place(num, I.Ids.places(key, notes)))
    case Con{Laws.Line{+off, +rec}, +rest}:
      Equal.trans(Maybe<&2, U32>,
        I.Ids.place(num, I.Ids.places(key, Laws.noted(rest, at, I.Ids.note(rec, at, off, notes)))),
        Laws.either(U32, Bool.pick(Maybe<&2, U32>, U32.is_eq(at, num), Laws.last_with(key, rest), None{}),
          I.Ids.place(num, I.Ids.places(key, I.Ids.note(rec, at, off, notes)))),
        Laws.either(U32, Bool.pick(Maybe<&2, U32>, U32.is_eq(at, num),
          Laws.last_with(key, Laws.Line{off, rec} <> rest), None{}), I.Ids.place(num, I.Ids.places(key, notes))),
        place_noted(key, num, at, rest, I.Ids.note(rec, at, off, notes)),
        (%Equal.sym(Maybe<&2, U32>, I.Ids.place(num, I.Ids.places(key, I.Ids.note(rec, at, off, notes))),
            Laws.either(U32, Bool.pick(Maybe<&2, U32>, U32.is_eq(at, num),
              Bool.pick(Maybe<&2, U32>, U32.is_eq(I.Ids.key(L.Live.id(rec)), key), Some{off}, None{}), None{}),
              I.Ids.place(num, I.Ids.places(key, notes))),
            note_place(U32.is_eq(I.Ids.key(L.Live.id(rec)), key), U32.is_eq(at, num), num, at, off,
              I.Ids.places(key, notes), {==}))
            : {Laws.either(U32, Bool.pick(Maybe<&2, U32>, U32.is_eq(at, num), Laws.last_with(key, rest), None{}), _)
              == Laws.either(U32, Bool.pick(Maybe<&2, U32>, U32.is_eq(at, num),
                Laws.last_with(key, Laws.Line{off, rec} <> rest), None{}), I.Ids.place(num, I.Ids.places(key, notes)))
              : Maybe<&2, U32>};
          same_pick(U32.is_eq(at, num), Laws.last_with(key, rest),
            Bool.pick(Maybe<&2, U32>, U32.is_eq(I.Ids.key(L.Live.id(rec)), key), Some{off}, None{}),
            I.Ids.place(num, I.Ids.places(key, notes)))))

# a batch noted ahead of a shelf that has, or not, the place asked for
def shelf_step(
  same: Bool,
  was: Bool,
  +at: U32,
  +num: U32,
  +key: U32,
  +log: List<&2, Laws.Batch>,
  e: {U32.is_eq(at, num) == same : Bool}
) -> {Laws.either(U32, Bool.pick(Maybe<&2, U32>, same, Laws.last_with(key, Laws.lines(at, log)), None{}),
      Bool.pick(Maybe<&2, U32>, was, Laws.last_with(key, Laws.lines(num, log)), None{}))
    == Bool.pick(Maybe<&2, U32>, Bool.or(same, was), Laws.last_with(key, Laws.lines(num, log)), None{})
    : Maybe<&2, U32>}:
  match same:
    case False{}:
      {==}
    case True{}:
      %P1.u32_same(at, num, e)
        : {Laws.either(U32, Laws.last_with(key, Laws.lines(at, log)),
            Bool.pick(Maybe<&2, U32>, was, Laws.last_with(key, Laws.lines(_, log)), None{}))
          == Laws.last_with(key, Laws.lines(_, log)) : Maybe<&2, U32>}
      twice_or_none(was, Laws.last_with(key, Laws.lines(at, log)))

# the first place of batch num once batch at was noted ahead of notes that
# have it or not (was): that of the batch's last line with the number when
# either has it, else none
law ahead_place:
  for +key: U32
  for +num: U32
  for +at: U32
  for +was: Bool
  for +log: List<&2, Laws.Batch>
  for +ys: List<&2, I.Note>
  for +xs: List<&2, I.Note>
  for hy: {I.Ids.places(key, ys) == I.Ids.places(key, Laws.noted(Laws.lines(at, log), at, [])) : List<&2, I.Place>}
  for hx: {I.Ids.place(num, I.Ids.places(key, xs))
    == Bool.pick(Maybe<&2, U32>, was, Laws.last_with(key, Laws.lines(num, log)), None{}) : Maybe<&2, U32>}
  {I.Ids.place(num, I.Ids.places(key, List.append(&2, I.Note, ys, xs)))
    == Bool.pick(Maybe<&2, U32>, Bool.or(U32.is_eq(at, num), was), Laws.last_with(key, Laws.lines(num, log)), None{})
    : Maybe<&2, U32>}

def ahead_place(key, num, at, was, log, ys, xs, hy, hx):
  %Equal.sym(List<&2, I.Place>, I.Ids.places(key, List.append(&2, I.Note, ys, xs)),
    List.append(&2, I.Place, I.Ids.places(key, ys), I.Ids.places(key, xs)), places_app(key, ys, xs))
    : {I.Ids.place(num, _) == Bool.pick(Maybe<&2, U32>, Bool.or(U32.is_eq(at, num), was),
      Laws.last_with(key, Laws.lines(num, log)), None{}) : Maybe<&2, U32>}
  %Equal.sym(List<&2, I.Place>, I.Ids.places(key, ys),
    I.Ids.places(key, Laws.noted(Laws.lines(at, log), at, [])), hy)
    : {I.Ids.place(num, List.append(&2, I.Place, _, I.Ids.places(key, xs)))
      == Bool.pick(Maybe<&2, U32>, Bool.or(U32.is_eq(at, num), was),
        Laws.last_with(key, Laws.lines(num, log)), None{}) : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>,
    I.Ids.place(num, List.append(&2, I.Place, I.Ids.places(key, Laws.noted(Laws.lines(at, log), at, [])),
      I.Ids.places(key, xs))),
    Laws.either(U32, I.Ids.place(num, I.Ids.places(key, Laws.noted(Laws.lines(at, log), at, []))),
      I.Ids.place(num, I.Ids.places(key, xs))),
    place_app(num, I.Ids.places(key, Laws.noted(Laws.lines(at, log), at, [])), I.Ids.places(key, xs)))
    : {_ == Bool.pick(Maybe<&2, U32>, Bool.or(U32.is_eq(at, num), was),
      Laws.last_with(key, Laws.lines(num, log)), None{}) : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, I.Ids.place(num, I.Ids.places(key, xs)),
    Bool.pick(Maybe<&2, U32>, was, Laws.last_with(key, Laws.lines(num, log)), None{}), hx)
    : {Laws.either(U32, I.Ids.place(num, I.Ids.places(key, Laws.noted(Laws.lines(at, log), at, []))), _)
      == Bool.pick(Maybe<&2, U32>, Bool.or(U32.is_eq(at, num), was),
        Laws.last_with(key, Laws.lines(num, log)), None{}) : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, I.Ids.place(num, I.Ids.places(key, Laws.noted(Laws.lines(at, log), at, []))),
    Bool.pick(Maybe<&2, U32>, U32.is_eq(at, num), Laws.last_with(key, Laws.lines(at, log)), None{}),
    Equal.trans(Maybe<&2, U32>, I.Ids.place(num, I.Ids.places(key, Laws.noted(Laws.lines(at, log), at, []))),
      Laws.either(U32, Bool.pick(Maybe<&2, U32>, U32.is_eq(at, num),
        Laws.last_with(key, Laws.lines(at, log)), None{}), None{}),
      Bool.pick(Maybe<&2, U32>, U32.is_eq(at, num), Laws.last_with(key, Laws.lines(at, log)), None{}),
      place_noted(key, num, at, Laws.lines(at, log), []),
      either_none(U32, Bool.pick(Maybe<&2, U32>, U32.is_eq(at, num),
        Laws.last_with(key, Laws.lines(at, log)), None{}))))
    : {Laws.either(U32, _, Bool.pick(Maybe<&2, U32>, was, Laws.last_with(key, Laws.lines(num, log)), None{}))
      == Bool.pick(Maybe<&2, U32>, Bool.or(U32.is_eq(at, num), was),
        Laws.last_with(key, Laws.lines(num, log)), None{}) : Maybe<&2, U32>}
  shelf_step(U32.is_eq(at, num), was, at, num, key, log, {==})

# the first place of batch num on the shelf of a number: that of the batch's
# last line with it when the batch was noted, else none
law shelf_place:
  for +key: U32
  for +num: U32
  for olds: List<&2, U32>
  for +log: List<&2, Laws.Batch>
  {I.Ids.place(num, I.Ids.places(key, Laws.shelf(I.Ids.shelf(key), olds, log)))
    == Bool.pick(Maybe<&2, U32>, Laws.among(num, olds), Laws.last_with(key, Laws.lines(num, log)), None{})
    : Maybe<&2, U32>}

def shelf_place(key, num, olds, log):
  match olds:
    case Nil{}:
      {==}
    case Con{+at, +rest}:
      ahead_place(key, num, at, Laws.among(num, rest), log,
        I.Ids.mine(I.Ids.shelf(key), Laws.noted(Laws.lines(at, log), at, [])),
        Laws.shelf(I.Ids.shelf(key), rest, log), places_mine(key, Laws.noted(Laws.lines(at, log), at, [])),
        shelf_place(key, num, rest, log))

# the places known for a number: of the batches news, whose notes are on no
# shelf, and of the batches olds, whose are
def known(+key: U32, +news: List<&2, U32>, +olds: List<&2, U32>, +log: List<&2, Laws.Batch>) -> List<&2, I.Place>:
  I.Ids.places(key, List.append(&2, I.Note, Laws.loose(news, log), Laws.shelf(I.Ids.shelf(key), olds, log)))

# notes appended to notes and more
def note_assoc(
  xs: List<&2, I.Note>,
  -ys: List<&2, I.Note>,
  -zs: List<&2, I.Note>
) -> {List.append(&2, I.Note, List.append(&2, I.Note, xs, ys), zs)
    == List.append(&2, I.Note, xs, List.append(&2, I.Note, ys, zs)) : List<&2, I.Note>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, rest}:
      %note_assoc(rest, ys, zs)
        : {x <> List.append(&2, I.Note, List.append(&2, I.Note, rest, ys), zs) == x <> _ : List<&2, I.Note>}
      {==}

# the first place known of batch num: that of its last line with the number
# when it was noted, on a shelf or not, else none
law known_place:
  for +key: U32
  for +num: U32
  for news: List<&2, U32>
  for +olds: List<&2, U32>
  for +log: List<&2, Laws.Batch>
  {I.Ids.place(num, known(key, news, olds, log))
    == Bool.pick(Maybe<&2, U32>, Laws.among(num, List.append(&2, U32, news, olds)),
      Laws.last_with(key, Laws.lines(num, log)), None{}) : Maybe<&2, U32>}

def known_place(key, num, news, olds, log):
  match news:
    case Nil{}:
      shelf_place(key, num, olds, log)
    case Con{+at, +rest}:
      %Equal.sym(List<&2, I.Note>,
        List.append(&2, I.Note, List.append(&2, I.Note, Laws.noted(Laws.lines(at, log), at, []),
          Laws.loose(rest, log)), Laws.shelf(I.Ids.shelf(key), olds, log)),
        List.append(&2, I.Note, Laws.noted(Laws.lines(at, log), at, []),
          List.append(&2, I.Note, Laws.loose(rest, log), Laws.shelf(I.Ids.shelf(key), olds, log))),
        note_assoc(Laws.noted(Laws.lines(at, log), at, []), Laws.loose(rest, log),
          Laws.shelf(I.Ids.shelf(key), olds, log)))
        : {I.Ids.place(num, I.Ids.places(key, _))
          == Bool.pick(Maybe<&2, U32>, Bool.or(U32.is_eq(at, num), Laws.among(num, List.append(&2, U32, rest, olds))),
            Laws.last_with(key, Laws.lines(num, log)), None{}) : Maybe<&2, U32>}
      ahead_place(key, num, at, Laws.among(num, List.append(&2, U32, rest, olds)), log,
        Laws.noted(Laws.lines(at, log), at, []),
        List.append(&2, I.Note, Laws.loose(rest, log), Laws.shelf(I.Ids.shelf(key), olds, log)), {==},
        known_place(key, num, rest, olds, log))

# --- a batch read whole ---

# a record kept when it has the id, over what was kept
def kept_either(
  hit: Bool,
  -rec: R.Record,
  -kept: Maybe<&2, R.Record>
) -> {I.Ids.kept.if(hit, rec, kept) == Laws.either(R.Record, I.Ids.kept.if(hit, rec, None{}), kept)
    : Maybe<&2, R.Record>}:
  match hit:
    case True{}:
      {==}
    case False{}:
      {==}

# what a batch gives after kept is what it gives by itself, else kept
law whole_kept:
  for +id: String
  for ls: List<&2, Laws.Line>
  for +kept: Maybe<&2, R.Record>
  {Laws.whole(id, ls, kept) == Laws.either(R.Record, Laws.whole(id, ls, None{}), kept) : Maybe<&2, R.Record>}

def whole_kept(id, ls, kept):
  match ls:
    case Nil{}:
      {==}
    case Con{Laws.Line{_off, +rec}, +rest}:
      Equal.trans(Maybe<&2, R.Record>,
        Laws.whole(id, rest, I.Ids.kept.if(String.eq(L.Live.id(rec), id), rec, kept)),
        Laws.either(R.Record, Laws.whole(id, rest, None{}),
          I.Ids.kept.if(String.eq(L.Live.id(rec), id), rec, kept)),
        Laws.either(R.Record, Laws.whole(id, rest, I.Ids.kept.if(String.eq(L.Live.id(rec), id), rec, None{})), kept),
        whole_kept(id, rest, I.Ids.kept.if(String.eq(L.Live.id(rec), id), rec, kept)),
        (%Equal.sym(Maybe<&2, R.Record>, I.Ids.kept.if(String.eq(L.Live.id(rec), id), rec, kept),
            Laws.either(R.Record, I.Ids.kept.if(String.eq(L.Live.id(rec), id), rec, None{}), kept),
            kept_either(String.eq(L.Live.id(rec), id), rec, kept))
            : {Laws.either(R.Record, Laws.whole(id, rest, None{}), _)
              == Laws.either(R.Record,
                Laws.whole(id, rest, I.Ids.kept.if(String.eq(L.Live.id(rec), id), rec, None{})), kept)
              : Maybe<&2, R.Record>};
          %Equal.sym(Maybe<&2, R.Record>,
            Laws.whole(id, rest, I.Ids.kept.if(String.eq(L.Live.id(rec), id), rec, None{})),
            Laws.either(R.Record, Laws.whole(id, rest, None{}),
              I.Ids.kept.if(String.eq(L.Live.id(rec), id), rec, None{})),
            whole_kept(id, rest, I.Ids.kept.if(String.eq(L.Live.id(rec), id), rec, None{})))
            : {Laws.either(R.Record, Laws.whole(id, rest, None{}),
                Laws.either(R.Record, I.Ids.kept.if(String.eq(L.Live.id(rec), id), rec, None{}), kept))
              == Laws.either(R.Record, _, kept) : Maybe<&2, R.Record>};
          Equal.sym(Maybe<&2, R.Record>,
            Laws.either(R.Record, Laws.either(R.Record, Laws.whole(id, rest, None{}),
              I.Ids.kept.if(String.eq(L.Live.id(rec), id), rec, None{})), kept),
            Laws.either(R.Record, Laws.whole(id, rest, None{}),
              Laws.either(R.Record, I.Ids.kept.if(String.eq(L.Live.id(rec), id), rec, None{}), kept)),
            either_assoc(R.Record, Laws.whole(id, rest, None{}),
              I.Ids.kept.if(String.eq(L.Live.id(rec), id), rec, None{}), kept))))

# a record with the id, a later one with it or not, and what follows
def current_step(
  later: Bool,
  gone: Bool,
  +rec: R.Record,
  -n: Maybe<&2, R.Record>,
  -m: Maybe<&2, R.Record>,
  e: {L.Live.gone(rec) == gone : Bool}
) -> {Bool.pick(Maybe<&2, R.Record>, later, n, Laws.then(Some{rec}, m))
    == L.Live.found(later, gone, rec, n) : Maybe<&2, R.Record>}:
  match later:
    case True{}:
      {==}
    case False{}:
      match gone:
        case True{}:
          %Equal.sym(Bool, L.Live.gone(rec), True{}, e)
            : {Bool.pick(Maybe<&2, R.Record>, _, None{}, Some{rec}) == None{} : Maybe<&2, R.Record>}
          {==}
        case False{}:
          %Equal.sym(Bool, L.Live.gone(rec), False{}, e)
            : {Bool.pick(Maybe<&2, R.Record>, _, None{}, Some{rec}) == Some{rec} : Maybe<&2, R.Record>}
          {==}

# a line ahead of the rest of a batch, whether it has the id or not
def whole_step(
  hit: Bool,
  +id: String,
  +rec: R.Record,
  +rs: List<&2, R.Record>,
  -kept: Maybe<&2, R.Record>,
  -next: Maybe<&2, R.Record>,
  e: {String.eq(L.Live.id(rec), id) == hit : Bool}
) -> {Bool.pick(Maybe<&2, R.Record>, L.Live.has(id, rs), L.Live.find(id, rs),
      Laws.then(I.Ids.kept.if(hit, rec, kept), next))
    == Bool.pick(Maybe<&2, R.Record>, Bool.or(hit, L.Live.has(id, rs)),
      L.Live.found.at(hit, _u => L.Live.has(L.Live.id(rec), rs), L.Live.gone(rec), rec, L.Live.find(id, rs)),
      Laws.then(kept, next)) : Maybe<&2, R.Record>}:
  match hit:
    case False{}:
      {==}
    case True{}:
      %Equal.sym(String, L.Live.id(rec), id, M3.eq_true(L.Live.id(rec), id, e))
        : {Bool.pick(Maybe<&2, R.Record>, L.Live.has(id, rs), L.Live.find(id, rs), Laws.then(Some{rec}, next))
          == L.Live.found(L.Live.has(_, rs), L.Live.gone(rec), rec, L.Live.find(id, rs)) : Maybe<&2, R.Record>}
      current_step(L.Live.has(id, rs), L.Live.gone(rec), rec, L.Live.find(id, rs), next, {==})

# what a batch read whole gives, and then what follows, is the current record
# of its own with the id when it has one, else what was kept and what follows
law whole_finds:
  for +id: String
  for ls: List<&2, Laws.Line>
  for +kept: Maybe<&2, R.Record>
  for +next: Maybe<&2, R.Record>
  {Laws.then(Laws.whole(id, ls, kept), next)
    == Bool.pick(Maybe<&2, R.Record>, L.Live.has(id, Laws.recs(ls)), L.Live.find(id, Laws.recs(ls)),
      Laws.then(kept, next)) : Maybe<&2, R.Record>}

def whole_finds(id, ls, kept, next):
  match ls:
    case Nil{}:
      {==}
    case Con{Laws.Line{_off, +rec}, +rest}:
      %Equal.sym(Maybe<&2, R.Record>,
        Laws.then(Laws.whole(id, rest, I.Ids.kept.if(String.eq(L.Live.id(rec), id), rec, kept)), next),
        Bool.pick(Maybe<&2, R.Record>, L.Live.has(id, Laws.recs(rest)), L.Live.find(id, Laws.recs(rest)),
          Laws.then(I.Ids.kept.if(String.eq(L.Live.id(rec), id), rec, kept), next)),
        whole_finds(id, rest, I.Ids.kept.if(String.eq(L.Live.id(rec), id), rec, kept), next))
        : {_ == Bool.pick(Maybe<&2, R.Record>,
            Bool.or(String.eq(L.Live.id(rec), id), L.Live.has(id, Laws.recs(rest))),
            L.Live.found.at(String.eq(L.Live.id(rec), id), _u => L.Live.has(L.Live.id(rec), Laws.recs(rest)),
              L.Live.gone(rec), rec, L.Live.find(id, Laws.recs(rest))), Laws.then(kept, next))
          : Maybe<&2, R.Record>}
      whole_step(String.eq(L.Live.id(rec), id), id, rec, Laws.recs(rest), kept, next, {==})

# --- the one line of a noted batch ---

# the record at a place, or none for no place
def at_place(off: Maybe<&2, U32>, +ls: List<&2, Laws.Line>) -> Maybe<&2, R.Record>:
  match off:
    case None{}:
      None{}
    case Some{at}:
      Laws.line_at(at, ls)

# the record at a place when it has the id, else none
def read_at(+id: String, off: Maybe<&2, U32>, +ls: List<&2, Laws.Line>) -> Maybe<&2, R.Record>:
  I.Ids.kept(id, at_place(off, ls), None{})

# neither of two is there when the first of them is none
def either_l(
  a: Maybe<&2, U32>,
  -b: Maybe<&2, U32>,
  e: {Laws.either(U32, a, b) == None{} : Maybe<&2, U32>}
) -> {a == None{} : Maybe<&2, U32>}:
  match a:
    case None{}:
      {==}
    case Some{val}:
      e

# a place is not none
def told(m: Maybe<&2, U32>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{_val}:
      True{}

def some_none(-off: U32, e: {Some{off} == None{} : Maybe<&2, U32>}) -> Empty:
  M1.clash(%e : {told(_) == True{} : Bool}
    {==})

# neither of two is there when the last of them is none
def either_r(
  a: Maybe<&2, U32>,
  -b: Maybe<&2, U32>,
  e: {Laws.either(U32, a, b) == None{} : Maybe<&2, U32>}
) -> {b == None{} : Maybe<&2, U32>}:
  match a:
    case None{}:
      e
    case Some{+val}:
      Empty.absurd({b == None{} : Maybe<&2, U32>}, some_none(val, e))

# the byte of a record's line when its id has the id's number, else none
def off_if(+id: String, +rec: R.Record, off: U32) -> Maybe<&2, U32>:
  Bool.pick(Maybe<&2, U32>, U32.is_eq(I.Ids.key(L.Live.id(rec)), I.Ids.key(id)), Some{off}, None{})

# a line without the id's number is none with the id
def other_id(
  hit: Bool,
  +id: String,
  +rec: R.Record,
  -off: U32,
  h: {String.eq(L.Live.id(rec), id) == hit : Bool},
  e: {off_if(id, rec, off) == None{} : Maybe<&2, U32>}
) -> {hit == False{} : Bool}:
  match hit:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, some_none(off,
        (%P1.u32_refl(I.Ids.key(id))
            : {Bool.pick(Maybe<&2, U32>, _, Some{off}, None{}) == None{} : Maybe<&2, U32>};
          %M3.eq_true(L.Live.id(rec), id, h)
            : {Bool.pick(Maybe<&2, U32>, U32.is_eq(I.Ids.key(_), I.Ids.key(id)), Some{off}, None{})
              == None{} : Maybe<&2, U32>};
          e)))

# a batch no line of which has the id's number has no record of it
law whole_none:
  for +id: String
  for ls: List<&2, Laws.Line>
  for +e: {Laws.last_with(I.Ids.key(id), ls) == None{} : Maybe<&2, U32>}
  {Laws.whole(id, ls, None{}) == None{} : Maybe<&2, R.Record>}

def whole_none(id, ls, e):
  match ls:
    case Nil{}:
      {==}
    case Con{Laws.Line{+off, +rec}, +rest}:
      %Equal.sym(Bool, String.eq(L.Live.id(rec), id), False{},
        other_id(String.eq(L.Live.id(rec), id), id, rec, off, {==},
          either_r(Laws.last_with(I.Ids.key(id), rest),
            Bool.pick(Maybe<&2, U32>, U32.is_eq(I.Ids.key(L.Live.id(rec)), I.Ids.key(id)), Some{off}, None{}), e)))
        : {Laws.whole(id, rest, I.Ids.kept.if(_, rec, None{})) == None{} : Maybe<&2, R.Record>}
      whole_none(id, rest, either_l(Laws.last_with(I.Ids.key(id), rest),
        Bool.pick(Maybe<&2, U32>, U32.is_eq(I.Ids.key(L.Live.id(rec)), I.Ids.key(id)), Some{off}, None{}), e))

# what adds nothing ahead of w adds nothing ahead of w and more
def one_more(
  +x: Maybe<&2, R.Record>,
  -w: Maybe<&2, R.Record>,
  -k: Maybe<&2, R.Record>,
  h: {Laws.either(R.Record, x, w) == w : Maybe<&2, R.Record>}
) -> {Laws.either(R.Record, x, Laws.either(R.Record, w, k)) == Laws.either(R.Record, w, k) : Maybe<&2, R.Record>}:
  %h : {Laws.either(R.Record, x, Laws.either(R.Record, w, k)) == Laws.either(R.Record, _, k) : Maybe<&2, R.Record>}
  Equal.sym(Maybe<&2, R.Record>, Laws.either(R.Record, Laws.either(R.Record, x, w), k),
    Laws.either(R.Record, x, Laws.either(R.Record, w, k)), either_assoc(R.Record, x, w, k))

# the line of a record with the id's number or not, read at its place, is it
# when it has the id, else none
def own_line(
  same: Bool,
  hit: Bool,
  +id: String,
  +rec: R.Record,
  +off: U32,
  +batch: List<&2, Laws.Line>,
  h: {String.eq(L.Live.id(rec), id) == hit : Bool},
  b: {Laws.line_at(off, batch) == Some{rec} : Maybe<&2, R.Record>}
) -> {Laws.either(R.Record, I.Ids.kept(id, at_place(Bool.pick(Maybe<&2, U32>, same, Some{off}, None{}), batch), None{}),
      I.Ids.kept.if(hit, rec, None{})) == I.Ids.kept.if(hit, rec, None{}) : Maybe<&2, R.Record>}:
  match same:
    case False{}:
      {==}
    case True{}:
      %Equal.sym(Maybe<&2, R.Record>, Laws.line_at(off, batch), Some{rec}, b)
        : {Laws.either(R.Record, I.Ids.kept(id, _, None{}), I.Ids.kept.if(hit, rec, None{}))
          == I.Ids.kept.if(hit, rec, None{}) : Maybe<&2, R.Record>}
      %Equal.sym(Bool, String.eq(L.Live.id(rec), id), hit, h)
        : {Laws.either(R.Record, I.Ids.kept.if(_, rec, None{}), I.Ids.kept.if(hit, rec, None{}))
          == I.Ids.kept.if(hit, rec, None{}) : Maybe<&2, R.Record>}
      either_twice(R.Record, I.Ids.kept.if(hit, rec, None{}))

# the record at a place of the batch adds nothing to what the lines ls give
def fits(+id: String, m: Maybe<&2, U32>, +batch: List<&2, Laws.Line>, +ls: List<&2, Laws.Line>) -> Type:
  {Laws.either(R.Record, read_at(id, m, batch), Laws.whole(id, ls, None{})) == Laws.whole(id, ls, None{})
    : Maybe<&2, R.Record>}

# the step of one_line, m being where the rest's last line with the number is
def one_line_step(
  m: Maybe<&2, U32>,
  +id: String,
  +rec: R.Record,
  +off: U32,
  +rest: List<&2, Laws.Line>,
  +batch: List<&2, Laws.Line>,
  e: {Laws.last_with(I.Ids.key(id), rest) == m : Maybe<&2, U32>},
  b: {Laws.line_at(off, batch) == Some{rec} : Maybe<&2, R.Record>},
  h: fits(id, m, batch, rest)
) -> {Laws.either(R.Record, read_at(id, Laws.either(U32, m, off_if(id, rec, off)), batch),
      Laws.either(R.Record, Laws.whole(id, rest, None{}),
        I.Ids.kept.if(String.eq(L.Live.id(rec), id), rec, None{})))
    == Laws.either(R.Record, Laws.whole(id, rest, None{}),
      I.Ids.kept.if(String.eq(L.Live.id(rec), id), rec, None{})) : Maybe<&2, R.Record>}:
  match m:
    case Some{+at}:
      one_more(I.Ids.kept(id, Laws.line_at(at, batch), None{}), Laws.whole(id, rest, None{}),
        I.Ids.kept.if(String.eq(L.Live.id(rec), id), rec, None{}), h)
    case None{}:
      %Equal.sym(Maybe<&2, R.Record>, Laws.whole(id, rest, None{}), None{}, whole_none(id, rest, e))
        : {Laws.either(R.Record, I.Ids.kept(id, at_place(
              Bool.pick(Maybe<&2, U32>, U32.is_eq(I.Ids.key(L.Live.id(rec)), I.Ids.key(id)), Some{off}, None{}), batch),
              None{}),
            Laws.either(R.Record, _, I.Ids.kept.if(String.eq(L.Live.id(rec), id), rec, None{})))
          == Laws.either(R.Record, _, I.Ids.kept.if(String.eq(L.Live.id(rec), id), rec, None{}))
          : Maybe<&2, R.Record>}
      own_line(U32.is_eq(I.Ids.key(L.Live.id(rec)), I.Ids.key(id)), String.eq(L.Live.id(rec), id), id, rec, off,
        batch, {==}, b)

# the record on the last line with the id's number adds nothing to what a
# batch read whole gives: it is that, or it is none with the id
law one_line:
  for +id: String
  for ls: List<&2, Laws.Line>
  for +batch: List<&2, Laws.Line>
  for hb: Laws.begun(ls, batch)
  {Laws.either(R.Record, I.Ids.kept(id, at_place(Laws.last_with(I.Ids.key(id), ls), batch), None{}),
      Laws.whole(id, ls, None{})) == Laws.whole(id, ls, None{}) : Maybe<&2, R.Record>}

def one_line(id, ls, batch, hb):
  match ls:
    case Nil{}:
      {==}
    case Con{Laws.Line{+off, +rec}, +rest}:
      match hb:
        case (b, br):
          %Equal.sym(Maybe<&2, R.Record>,
            Laws.whole(id, rest, I.Ids.kept.if(String.eq(L.Live.id(rec), id), rec, None{})),
            Laws.either(R.Record, Laws.whole(id, rest, None{}),
              I.Ids.kept.if(String.eq(L.Live.id(rec), id), rec, None{})),
            whole_kept(id, rest, I.Ids.kept.if(String.eq(L.Live.id(rec), id), rec, None{})))
            : {Laws.either(R.Record, I.Ids.kept(id, at_place(Laws.either(U32, Laws.last_with(I.Ids.key(id), rest),
                Bool.pick(Maybe<&2, U32>, U32.is_eq(I.Ids.key(L.Live.id(rec)), I.Ids.key(id)), Some{off}, None{})),
                batch), None{}), _) == _ : Maybe<&2, R.Record>}
          one_line_step(Laws.last_with(I.Ids.key(id), rest), id, rec, off, rest, batch, {==}, b,
            one_line(id, rest, batch, br))

# --- a batch, and the log ---

# what is found in a noted batch is what it gives read whole
def known_step(
  m: Maybe<&2, U32>,
  +id: String,
  +ls: List<&2, Laws.Line>,
  e: {Laws.last_with(I.Ids.key(id), ls) == m : Maybe<&2, U32>},
  h: fits(id, m, ls, ls)
) -> {Laws.found(Laws.one(m), id, ls) == Laws.whole(id, ls, None{}) : Maybe<&2, R.Record>}:
  match m:
    case Some{+at}:
      h
    case None{}:
      Equal.sym(Maybe<&2, R.Record>, Laws.whole(id, ls, None{}), None{}, whole_none(id, ls, e))

# a mark's batches were noted
def was_noted(
  a: Bool,
  -b: Bool,
  e: {Bool.or(a, b) == True{} : Bool},
  h: {a == False{} : Bool}
) -> {b == True{} : Bool}:
  match a:
    case False{}:
      e
    case True{}:
      Empty.absurd({b == True{} : Bool}, M1.clash(Equal.sym(Bool, True{}, False{}, h)))

# a place is asked for as one line, and no place as nothing
def at_one(off: Maybe<&2, U32>) -> {I.Ids.at(off) == Laws.one(off) : I.Ask}:
  match off:
    case None{}:
      {==}
    case Some{at}:
      {==}

def Laws.asks_one_line(key, covered, num, news, olds, log, hc, hn):
  %Equal.sym(Bool, U32.is_gt(num, covered), False{}, hc)
    : {I.Ids.ask.if(_, num, known(key, news, olds, log))
      == Laws.one(Laws.last_with(key, Laws.lines(num, log))) : I.Ask}
  %Equal.sym(Maybe<&2, U32>, I.Ids.place(num, known(key, news, olds, log)),
    Bool.pick(Maybe<&2, U32>, Laws.among(num, List.append(&2, U32, news, olds)),
      Laws.last_with(key, Laws.lines(num, log)), None{}), known_place(key, num, news, olds, log))
    : {I.Ids.at(_) == Laws.one(Laws.last_with(key, Laws.lines(num, log))) : I.Ask}
  %Equal.sym(Bool, Laws.among(num, List.append(&2, U32, news, olds)), True{}, hn)
    : {I.Ids.at(Bool.pick(Maybe<&2, U32>, _, Laws.last_with(key, Laws.lines(num, log)), None{}))
      == Laws.one(Laws.last_with(key, Laws.lines(num, log))) : I.Ask}
  at_one(Laws.last_with(key, Laws.lines(num, log)))

# what is found in a batch of the log is what it gives read whole, after the
# last noted (c) or not
def found_whole(
  c: Bool,
  +id: String,
  +covered: U32,
  +num: U32,
  +ls: List<&2, Laws.Line>,
  +news: List<&2, U32>,
  +olds: List<&2, U32>,
  +log: List<&2, Laws.Batch>,
  +ec: {U32.is_gt(num, covered) == c : Bool},
  hn: {Laws.lines(num, log) == ls : List<&2, Laws.Line>},
  hb: Laws.begun(ls, ls),
  hm: {Bool.or(U32.is_gt(num, covered), Laws.among(num, List.append(&2, U32, news, olds))) == True{} : Bool}
) -> {Laws.found(I.Ids.ask(num, covered, known(I.Ids.key(id), news, olds, log)), id, ls)
    == Laws.whole(id, ls, None{}) : Maybe<&2, R.Record>}:
  match c:
    case True{}:
      %Equal.sym(Bool, U32.is_gt(num, covered), True{}, ec)
        : {Laws.found(I.Ids.ask.if(_, num, known(I.Ids.key(id), news, olds, log)), id, ls)
          == Laws.whole(id, ls, None{}) : Maybe<&2, R.Record>}
      {==}
    case False{}:
      %Equal.sym(I.Ask, I.Ids.ask(num, covered, known(I.Ids.key(id), news, olds, log)),
        Laws.one(Laws.last_with(I.Ids.key(id), Laws.lines(num, log))),
        Laws.asks_one_line(I.Ids.key(id), covered, num, news, olds, log, ec,
          was_noted(U32.is_gt(num, covered), Laws.among(num, List.append(&2, U32, news, olds)), hm, ec)))
        : {Laws.found(_, id, ls) == Laws.whole(id, ls, None{}) : Maybe<&2, R.Record>}
      %Equal.sym(List<&2, Laws.Line>, Laws.lines(num, log), ls, hn)
        : {Laws.found(Laws.one(Laws.last_with(I.Ids.key(id), _)), id, ls)
          == Laws.whole(id, ls, None{}) : Maybe<&2, R.Record>}
      known_step(Laws.last_with(I.Ids.key(id), ls), id, ls, {==}, one_line(id, ls, ls, hb))

# the batches bs of the log looked through, the last first
law walk:
  for +id: String
  for +covered: U32
  for +news: List<&2, U32>
  for +olds: List<&2, U32>
  for bs: List<&2, Laws.Batch>
  for +log: List<&2, Laws.Batch>
  for hn: Laws.numbered(bs, log)
  for hb: Laws.begun_all(bs)
  for hm: Laws.marked(bs, covered, List.append(&2, U32, news, olds))
  {Laws.find(id, covered, known(I.Ids.key(id), news, olds, log), bs)
    == L.Live.find(id, Laws.flat(bs)) : Maybe<&2, R.Record>}

def walk(id, covered, news, olds, bs, log, hn, hb, hm):
  match bs:
    case Nil{}:
      {==}
    case Con{Laws.Batch{+num, +ls}, +rest}:
      match hn:
        case (n, ns):
          match hb:
            case (b, br):
              match hm:
                case (m, ms):
                  %Equal.sym(Maybe<&2, R.Record>,
                    L.Live.find(id, List.append(&2, R.Record, Laws.flat(rest), Laws.recs(ls))),
                    Bool.pick(Maybe<&2, R.Record>, L.Live.has(id, Laws.recs(ls)), L.Live.find(id, Laws.recs(ls)),
                      L.Live.find(id, Laws.flat(rest))),
                    P2.find_app(id, Laws.flat(rest), Laws.recs(ls)))
                    : {Laws.then(Laws.found(I.Ids.ask(num, covered, known(I.Ids.key(id), news, olds, log)), id, ls),
                        Laws.find(id, covered, known(I.Ids.key(id), news, olds, log), rest)) == _
                      : Maybe<&2, R.Record>}
                  %walk(id, covered, news, olds, rest, log, ns, br, ms)
                    : {Laws.then(Laws.found(I.Ids.ask(num, covered, known(I.Ids.key(id), news, olds, log)), id, ls),
                        Laws.find(id, covered, known(I.Ids.key(id), news, olds, log), rest))
                      == Bool.pick(Maybe<&2, R.Record>, L.Live.has(id, Laws.recs(ls)),
                        L.Live.find(id, Laws.recs(ls)), _) : Maybe<&2, R.Record>}
                  %Equal.sym(Maybe<&2, R.Record>,
                    Laws.found(I.Ids.ask(num, covered, known(I.Ids.key(id), news, olds, log)), id, ls),
                    Laws.whole(id, ls, None{}),
                    found_whole(U32.is_gt(num, covered), id, covered, num, ls, news, olds, log, {==}, n, b, m))
                    : {Laws.then(_, Laws.find(id, covered, known(I.Ids.key(id), news, olds, log), rest))
                      == Bool.pick(Maybe<&2, R.Record>, L.Live.has(id, Laws.recs(ls)),
                        L.Live.find(id, Laws.recs(ls)),
                        Laws.find(id, covered, known(I.Ids.key(id), news, olds, log), rest)) : Maybe<&2, R.Record>}
                  whole_finds(id, ls, None{}, Laws.find(id, covered, known(I.Ids.key(id), news, olds, log), rest))

def Laws.finds_the_last(id, covered, news, olds, log, hn, hb, hm):
  walk(id, covered, news, olds, log, log, hn, hb, hm)

def Laws.lost_notes_read_the_log(id, _covered, _notes, log, hn, hb, hm):
  walk(id, 0, [], [], log, log, hn, hb, hm)

def Laws.cut_example(_u):
  {==}

def Laws.told_example(_u):
  {==}

def Laws.key_example(_u):
  {==}

def Laws.text_example(_u):
  {==}

def Laws.size_example(_u):
  {==}

def Laws.lead_example(_u):
  {==}

def Laws.of_line_example(_u):
  {==}

def Laws.noted_example(_u):
  {==}
