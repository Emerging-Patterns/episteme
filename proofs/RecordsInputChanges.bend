# proofs of laws/RecordsInputChanges.bend
import Base
import ../src/para.bend as P
import ../src/record.bend as R
import ../src/live.bend as L
import ../src/intake.bend as I
import ../laws/RecordsInputChanges.bend as Laws
import ../laws/LiveKeepsLastVersion.bend as LK
import ../laws/defs/CurrentRecords.bend as D2
import ../laws/defs/InputRecords.bend as D1
import ../laws/defs/ListMembership.bend as D3
import ../laws/defs/Specification.bend as D4
import ../src/filter.bend as F
import ezjson@1.6.0.0/main.bend as Json
import ezjson@1.6.0.0/src/value.bend as Value
import ./lemmas/BoolFacts.bend as M4
import ./lemmas/TextOrder.bend as M5
import ./lemmas/CurrentFacts.bend as M1
import ./lemmas/PackingSteps.bend as M2
import ./lemmas/RecordsById.bend as M3

# a pattern's code point as the texts that fit it have it, digits as 0
def mark(+pc: Char) -> Char:
  Bool.pick(Char, Char.is_eq(pc, 'd'), '0', Bool.pick(Char, Char.is_digit(pc), '0', pc))

# a pattern as the texts that fit it are, digits as 0
def marks(pat: String) -> String:
  match pat:
    case SNil{}:
      ""
    case SCon{+pc, more}:
      SCon{mark(pc), marks(more)}

# code points Char.is_eq calls equal are one
def char_eq(a: Char, b: Char, e: {Char.is_eq(a, b) == True{} : Bool}) -> {a == b : Char}:
  match a b:
    case Chr{+x} Chr{+y}:
      Equal.cong(U32, Char, n => Chr{n}, x, y, M5.u32_eq(x, y, M5.cmp_eq(U32.cmp(x, y), e)))

# a code point that fits a pattern's, its digits as 0, is that one's mark
def fits_mark(
  b: Bool,
  +ch: Char,
  +pc: Char,
  e: {F.Filter.fits.if(b, ch, pc) == True{} : Bool}
) -> {Bool.pick(Char, Char.is_digit(ch), '0', ch)
  == Bool.pick(Char, b, '0', Bool.pick(Char, Char.is_digit(pc), '0', pc)) : Char}:
  match b:
    case True{}:
      %Equal.sym(Bool, Char.is_digit(ch), True{}, e) : {Bool.pick(Char, _, '0', ch) == '0' : Char}
      {==}
    case False{}:
      %char_eq(ch, pc, e) : {Bool.pick(Char, Char.is_digit(ch), '0', ch)
        == Bool.pick(Char, Char.is_digit(_), '0', _) : Char}
      {==}

# the first test of two passed one after the other
def all_first(rest: Unit -> Bool, hit: Bool, e: {List.all.if(rest, hit) == True{} : Bool}) -> {hit == True{} : Bool}:
  match hit:
    case True{}:
      {==}
    case False{}:
      e

# the second test of two passed one after the other
def all_rest(
  rest: Unit -> Bool,
  hit: Bool,
  e: {List.all.if(rest, hit) == True{} : Bool}
) -> {rest(Unit{}) == True{} : Bool}:
  match hit:
    case True{}:
      e
    case False{}:
      Empty.absurd({rest(Unit{}) == True{} : Bool}, M4.clash(e))

# a text that fits a pattern is the pattern's marks, its digits as 0
def shaped_marks(
  +text: String,
  +pat: String,
  +e: {F.Filter.shaped(text, pat) == True{} : Bool}
) -> {D1.digits_as_0(text) == marks(pat) : String}:
  match text pat:
    case SNil{} SNil{}:
      {==}
    case SNil{} SCon{_pc, _more}:
      Empty.absurd({D1.digits_as_0(SNil{}) == marks(SCon{_pc, _more}) : String}, M4.clash(e))
    case SCon{_ch, _rest} SNil{}:
      Empty.absurd({D1.digits_as_0(SCon{_ch, _rest}) == marks(SNil{}) : String}, M4.clash(e))
    case SCon{+ch, +rest} SCon{+pc, +more}:
      +one = all_first(_u => F.Filter.shaped(rest, more), F.Filter.fits.if(Char.is_eq(pc, 'd'), ch, pc), e)
      +two = all_rest(_u => F.Filter.shaped(rest, more), F.Filter.fits.if(Char.is_eq(pc, 'd'), ch, pc), e)
      %fits_mark(Char.is_eq(pc, 'd'), ch, pc, one)
        : {SCon{Bool.pick(Char, Char.is_digit(ch), '0', ch), D1.digits_as_0(rest)} == SCon{_, marks(more)} : String}
      %shaped_marks(rest, more, two)
        : {SCon{Bool.pick(Char, Char.is_digit(ch), '0', ch), D1.digits_as_0(rest)}
          == SCon{Bool.pick(Char, Char.is_digit(ch), '0', ch), _} : String}
      {==}

# True of no record, and of one that can be taken
def oked(got: Maybe<&2, R.Record>) -> Bool:
  match got:
    case None{}:
      True{}
    case Some{rec}:
      I.Intake.ok(rec)

# a record kept when it can be taken is one that can
def pick_oked(
  b: Bool,
  +rec: R.Record,
  eb: {I.Intake.ok(rec) == b : Bool}
) -> {oked(Bool.pick(Maybe<&2, R.Record>, b, Some{rec}, None{})) == True{} : Bool}:
  match b:
    case True{}:
      eb
    case False{}:
      {==}

# what a line keeps can be taken
def keep_oked(got: Maybe<&2, R.Record>) -> {oked(I.Intake.keep(got)) == True{} : Bool}:
  match got:
    case None{}:
      {==}
    case Some{+rec}:
      pick_oked(I.Intake.ok(rec), rec, {==})

# the record of a parsed line can be taken
def of_oked(got: Maybe<&2, Value.Json>) -> {oked(I.Intake.of(got)) == True{} : Bool}:
  match got:
    case None{}:
      {==}
    case Some{+js}:
      keep_oked(R.Record.of.go(R.Record.full(js, "id"), R.Record.full(js, "ts"),
        R.Record.full(js, "source"), I.Intake.opt(js, "author"), I.Intake.opt(js, "thread"),
        I.Intake.opt(js, "parent"), I.Intake.body(js), I.Intake.opt(js, "ptr")))

# the records read, none when a line was no record
def read(res: Result<&2, &2, U32, List<&2, R.Record>>) -> List<&2, R.Record>:
  match res:
    case Fail{_bad}:
      []
    case Done{recs}:
      recs

# a record of those read is the first of them or one of the rest
def cons_oked(
  +rec: R.Record,
  res: Result<&2, &2, U32, List<&2, R.Record>>,
  +r: R.Record,
  o: {I.Intake.ok(rec) == True{} : Bool},
  h: D3.Elem(R.Record, r, read(I.Intake.cons(rec, res))),
  ih: D3.Elem(R.Record, r, read(res)) -> {I.Intake.ok(r) == True{} : Bool}
) -> {I.Intake.ok(r) == True{} : Bool}:
  match res:
    case Fail{_bad}:
      Empty.absurd({I.Intake.ok(r) == True{} : Bool}, h)
    case Done{_recs}:
      match h:
        case Inl{e}:
          %Equal.sym(R.Record, r, rec, e) : {I.Intake.ok(_) == True{} : Bool}
          o
        case Inr{t}:
          ih(t)

# a line's record ahead of the rest's: each can be taken
def line_oked(
  got: Maybe<&2, R.Record>,
  num: U32,
  rest: Unit -> Result<&2, &2, U32, List<&2, R.Record>>,
  +r: R.Record,
  o: {oked(got) == True{} : Bool},
  h: D3.Elem(R.Record, r, read(I.Intake.lines.if(got, num, rest))),
  ih: D3.Elem(R.Record, r, read(rest(Unit{}))) -> {I.Intake.ok(r) == True{} : Bool}
) -> {I.Intake.ok(r) == True{} : Bool}:
  match got:
    case None{}:
      Empty.absurd({I.Intake.ok(r) == True{} : Bool}, h)
    case Some{+rec}:
      cons_oked(rec, rest(Unit{}), r, o, h, ih)

# every record read from lines can be taken
def lines_oked(
  ls: List<&2, String>,
  +num: U32,
  +r: R.Record,
  h: D3.Elem(R.Record, r, read(I.Intake.lines(ls, num)))
) -> {I.Intake.ok(r) == True{} : Bool}:
  match ls:
    case Nil{}:
      Empty.absurd({I.Intake.ok(r) == True{} : Bool}, h)
    case Con{SNil{}, rest}:
      lines_oked(rest, U32.inc(num), r, h)
    case Con{SCon{+c, +t}, +rest}:
      line_oked(I.Intake.line(SCon{c, t}), num, _u => I.Intake.lines(rest, U32.inc(num)), r,
        of_oked(Json.parse(SCon{c, t})), h, x => lines_oked(rest, U32.inc(num), r, x))

# a record that can be taken fits the log and has a time of the form
def ok_timed(
  +r: R.Record,
  +o: {I.Intake.ok(r) == True{} : Bool}
) -> Pair({R.Record.fits(r) == True{} : Bool}, {D1.digits_as_0(D4.rec.ts(r)) == "0000-00-00T00:00:00.000Z" : String}):
  match r:
    case R.Record{+id, +ts, +source, +author, +thread, +parent, +paras, +ptr}:
      +rec = {R.Record{id, ts, source, author, thread, parent, paras, ptr} : R.Record}
      +more = Bool.and(F.Filter.full(ts), Bool.not(L.Live.gone(rec)))
      (M4.and_l(R.Record.fits(rec), more, o),
        shaped_marks(ts, "dddd-dd-ddTdd:dd:dd.dddZ",
          M4.and_l(F.Filter.full(ts), Bool.not(L.Live.gone(rec)), M4.and_r(R.Record.fits(rec), more, o))))

def Laws.input_timed(ls, num, recs, r, e, h):
  ok_timed(r, lines_oked(ls, num, r,
    %Equal.sym(Result<&2, &2, U32, List<&2, R.Record>>, I.Intake.lines(ls, num), Done{recs}, e)
      : D3.Elem(R.Record, r, read(_))
    h))

# the records by their ids beside the last of them are the tree of the
# records and those no later one has the id of
law last_both:
  for xs: List<&2, R.Record>
  {I.Intake.last.go(xs) == I.Lasts{L.Live.tree(xs), D1.lasts(xs)} : I.Lasts}

def last_both(xs):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %Equal.sym(I.Lasts, I.Intake.last.go(rest), I.Lasts{L.Live.tree(rest), D1.lasts(rest)}, last_both(rest))
        : {I.Intake.last.put(x, _) == I.Lasts{L.Live.tree(x <> rest), D1.lasts(x <> rest)} : I.Lasts}
      %M3.near_has(L.Live.id(x), rest)
        : {I.Lasts{L.Live.tree(x <> rest), I.Intake.put(Bool.not(L.Live.has(L.Live.id(x),
            L.Live.near(L.Live.id(x), L.Live.tree(rest)))), x, D1.lasts(rest))}
          == I.Lasts{L.Live.tree(x <> rest), I.Intake.put(Bool.not(_), x, D1.lasts(rest))} : I.Lasts}
      {==}

def Laws.input_last(xs):
  Equal.cong(I.Lasts, List<&2, R.Record>, got => I.Intake.last.recs(got), I.Intake.last.go(xs),
    I.Lasts{L.Live.tree(xs), D1.lasts(xs)}, last_both(xs))

def Laws.input_each(held, xs):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %Laws.input_each(held, rest)
        : {I.Intake.one(L.Live.near(L.Live.id(x), L.Live.tree(held)), x, I.Intake.ones(held, rest))
          == I.Intake.one(held, x, _) : List<&2, R.Record>}
      Equal.cong(Maybe<&2, R.Record>, List<&2, R.Record>, cur => I.Intake.vs(cur, x, I.Intake.ones(held, rest)),
        L.Live.pick(L.Live.id(x), L.Live.near(L.Live.id(x), L.Live.tree(held))), L.Live.pick(L.Live.id(x), held),
        M3.near_pick(L.Live.id(x), held))

def Laws.input_same(held, x, h, e, s):
  %Equal.sym(Maybe<&2, R.Record>, L.Live.pick(L.Live.id(x), held), Some{h}, e)
    : {I.Intake.vs(_, x, []) == [] : List<&2, R.Record>}
  %Equal.sym(Bool, I.Intake.same(h, x), True{}, s)
    : {I.Intake.changed(_, x, []) == [] : List<&2, R.Record>}
  {==}

def Laws.input_new(held, x, e):
  %Equal.sym(Maybe<&2, R.Record>, L.Live.pick(L.Live.id(x), held), None{}, e)
    : {I.Intake.vs(_, x, []) == [x] : List<&2, R.Record>}
  {==}

def Laws.input_changed(held, x, h, e, s):
  %Equal.sym(Maybe<&2, R.Record>, L.Live.pick(L.Live.id(x), held), Some{h}, e)
    : {I.Intake.vs(_, x, []) == [I.Intake.removal(x), x] : List<&2, R.Record>}
  %Equal.sym(Bool, I.Intake.same(h, x), False{}, s)
    : {I.Intake.changed(_, x, []) == [I.Intake.removal(x), x] : List<&2, R.Record>}
  {==}

# appending regroups
law app_assoc:
  for a: List<&2, R.Record>
  for +b: List<&2, R.Record>
  for +c: List<&2, R.Record>
  {List.append(&2, R.Record, List.append(&2, R.Record, a, b), c)
    == List.append(&2, R.Record, a, List.append(&2, R.Record, b, c)) : List<&2, R.Record>}

def app_assoc(a, b, c):
  match a:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(List<&2, R.Record>, List<&2, R.Record>, l => x <> l,
        List.append(&2, R.Record, List.append(&2, R.Record, rest, b), c),
        List.append(&2, R.Record, rest, List.append(&2, R.Record, b, c)), app_assoc(rest, b, c))

# the first with the id past a record kept or not, when it is known whether
# the record has the id (b)
law without_step:
  for b: Bool
  for +i: String
  for +z: R.Record
  for +r: List<&2, R.Record>
  for +m: List<&2, R.Record>
  for eb: {String.eq(i, L.Live.id(z)) == b : Bool}
  for ih: {D2.first(i, List.append(&2, R.Record, D2.without(i, r), m)) == D2.first(i, m)
    : Maybe<&2, R.Record>}
  {D2.first(i, List.append(&2, R.Record, D2.without.if(b, z, D2.without(i, r)), m))
    == D2.first(i, m) : Maybe<&2, R.Record>}

def without_step(b, i, z, r, m, eb, ih):
  match b:
    case True{}:
      ih
    case False{}:
      %Equal.sym(Bool, String.eq(L.Live.id(z), i), False{}, M1.eq_sym_false(L.Live.id(z), i, eb))
        : {D2.first.if(_, z, D2.first(i, List.append(&2, R.Record, D2.without(i, r), m)))
          == D2.first(i, m) : Maybe<&2, R.Record>}
      ih

# records without the id add no first with it
law first_without:
  for +i: String
  for l: List<&2, R.Record>
  for +m: List<&2, R.Record>
  {D2.first(i, List.append(&2, R.Record, D2.without(i, l), m)) == D2.first(i, m)
    : Maybe<&2, R.Record>}

def first_without(i, l, m):
  match l:
    case Nil{}:
      {==}
    case Con{+z, +r}:
      without_step(String.eq(i, L.Live.id(z)), i, z, r, m, {==}, first_without(i, r, m))

def Laws.input_current(ys, x, g):
  +rx = I.Intake.removal(x)
  +zs = List.append(&2, R.Record, ys, [rx])
  Equal.trans(Maybe<&2, R.Record>,
    L.Live.find(L.Live.id(x), List.append(&2, R.Record, ys, [rx, x])),
    D2.first(L.Live.id(x), L.Live.of(List.append(&2, R.Record, zs, [x]))),
    Some{x},
    (%Equal.sym(List<&2, R.Record>, List.append(&2, R.Record, zs, [x]),
        List.append(&2, R.Record, ys, [rx, x]), app_assoc(ys, [rx], [x]))
      : {L.Live.find(L.Live.id(x), List.append(&2, R.Record, ys, [rx, x]))
        == D2.first(L.Live.id(x), L.Live.of(_)) : Maybe<&2, R.Record>};
      LK.find_live(L.Live.id(x), List.append(&2, R.Record, ys, [rx, x]))),
    (%Equal.sym(List<&2, R.Record>, L.Live.of(List.append(&2, R.Record, zs, [x])),
        List.append(&2, R.Record, D2.without(L.Live.id(x), L.Live.of(zs)), D2.alone(x)),
        LK.live_last(zs, x))
      : {D2.first(L.Live.id(x), _) == Some{x} : Maybe<&2, R.Record>};
      Equal.trans(Maybe<&2, R.Record>,
        D2.first(L.Live.id(x), List.append(&2, R.Record, D2.without(L.Live.id(x), L.Live.of(zs)), D2.alone(x))),
        D2.first(L.Live.id(x), D2.alone(x)), Some{x},
        first_without(L.Live.id(x), L.Live.of(zs), D2.alone(x)),
        (%Equal.sym(Bool, L.Live.gone(x), False{}, g)
          : {D2.first(L.Live.id(x), D2.alone.if(_, x)) == Some{x} : Maybe<&2, R.Record>};
          %Equal.sym(Bool, String.eq(L.Live.id(x), L.Live.id(x)), True{}, M2.eq_refl(L.Live.id(x)))
            : {D2.first.if(_, x, None{}) == Some{x} : Maybe<&2, R.Record>};
          {==}))))

def Laws.removal_clears(ys, x):
  match x:
    case R.Record{+id, +ts, +source, _author, _thread, _parent, _paras, _ptr}:
      +rx = {R.Record{id, ts, source, "", "", "", [P.Para{1, 0, 0, "(removed)"}], L.Live.removed()} : R.Record}
      Equal.trans(Maybe<&2, R.Record>,
        L.Live.find(id, List.append(&2, R.Record, ys, [rx])),
        D2.first(id, L.Live.of(List.append(&2, R.Record, ys, [rx]))),
        None{},
        LK.find_live(id, List.append(&2, R.Record, ys, [rx])),
        (%Equal.sym(List<&2, R.Record>, L.Live.of(List.append(&2, R.Record, ys, [rx])),
            List.append(&2, R.Record, D2.without(id, L.Live.of(ys)), D2.alone(rx)),
            LK.live_last(ys, rx))
          : {D2.first(id, _) == None{} : Maybe<&2, R.Record>};
          first_without(id, L.Live.of(ys), [])))

# a changed record and its removal, or nothing, keep an id missing
def ch_frame(
  b: Bool,
  x: R.Record,
  +rest: List<&2, R.Record>,
  +i: String,
  ex: {String.eq(L.Live.id(x), i) == False{} : Bool},
  er: {L.Live.has(i, rest) == False{} : Bool}
) -> {L.Live.has(i, I.Intake.changed(b, x, rest)) == False{} : Bool}:
  match b:
    case True{}:
      er
    case False{}:
      match x:
        case R.Record{+id, ts, source, author, thread, parent, paras, ptr}:
          %Equal.sym(Bool, String.eq(id, i), False{}, ex)
            : {Bool.or(_, Bool.or(_, L.Live.has(i, rest))) == False{} : Bool}
          er

# what a record gives keeps an id it lacks missing
def vs_frame(
  cur: Maybe<&2, R.Record>,
  +x: R.Record,
  +rest: List<&2, R.Record>,
  +i: String,
  +ex: {String.eq(L.Live.id(x), i) == False{} : Bool},
  er: {L.Live.has(i, rest) == False{} : Bool}
) -> {L.Live.has(i, I.Intake.vs(cur, x, rest)) == False{} : Bool}:
  match cur:
    case None{}:
      %Equal.sym(Bool, String.eq(L.Live.id(x), i), False{}, ex)
        : {Bool.or(_, L.Live.has(i, rest)) == False{} : Bool}
      er
    case Some{h}:
      ch_frame(I.Intake.same(h, x), x, rest, i, ex, er)

# what the records each give keeps an id they lack missing
law each_frame:
  for +i: String
  for +held: List<&2, R.Record>
  for xs: List<&2, R.Record>
  for +h: {L.Live.has(i, xs) == False{} : Bool}
  {L.Live.has(i, D1.each(held, xs)) == False{} : Bool}

def each_frame(i, held, xs, h):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      vs_frame(L.Live.pick(L.Live.id(x), held), x, D1.each(held, rest), i,
        M1.or_fl(String.eq(L.Live.id(x), i), L.Live.has(i, rest), h),
        each_frame(i, held, rest, M1.or_fr(String.eq(L.Live.id(x), i), L.Live.has(i, rest), h)))

def Laws.input_frame(i, held, xs, h):
  %Equal.sym(List<&2, R.Record>, I.Intake.ones(held, xs), D1.each(held, xs), Laws.input_each(held, xs))
    : {L.Live.has(i, _) == False{} : Bool}
  each_frame(i, held, xs, h)

# a removal kept or not, against the specification's
def lacks_step(
  b: Bool,
  +h: R.Record,
  -l: List<&2, R.Record>,
  -m: List<&2, R.Record>,
  ih: {l == D1.removals(m) : List<&2, R.Record>}
) -> {I.Intake.lacks.if(b, h, l) == D1.removals(D1.lacking.if(b, h, m)) : List<&2, R.Record>}:
  match b:
    case True{}:
      Equal.cong(List<&2, R.Record>, List<&2, R.Record>, z => I.Intake.removal(h) <> z, l,
        D1.removals(m), ih)
    case False{}:
      ih

# the removals a complete run appends are the specification's
law lacks_spec:
  for held: List<&2, R.Record>
  for +xs: List<&2, R.Record>
  {I.Intake.lacks(held, xs) == D1.removals(D1.lacking(held, xs)) : List<&2, R.Record>}

def lacks_spec(held, xs):
  match held:
    case Nil{}:
      {==}
    case Con{+h, +rest}:
      %M3.near_has(L.Live.id(h), xs)
        : {I.Intake.lacks(h <> rest, xs)
          == D1.removals(D1.lacking.if(Bool.not(_), h, D1.lacking(rest, xs))) : List<&2, R.Record>}
      lacks_step(Bool.not(L.Live.has(L.Live.id(h), L.Live.near(L.Live.id(h), L.Live.tree(xs)))), h,
        I.Intake.lacks(rest, xs), D1.lacking(rest, xs), lacks_spec(rest, xs))

def Laws.complete_lacking(held, xs):
  Equal.cong(List<&2, R.Record>, List<&2, R.Record>,
    z => List.append(&2, R.Record, I.Intake.ones(held, xs), z),
    I.Intake.lacks(held, xs), D1.removals(D1.lacking(held, xs)), lacks_spec(held, xs))
