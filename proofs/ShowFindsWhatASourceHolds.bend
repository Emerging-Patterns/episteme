# proofs of laws/ShowFindsWhatASourceHolds.bend
import Base
import ../src/record.bend as R
import ../src/shard.bend as S
import ../src/live.bend as L
import ../src/ids.bend as I
import ../laws/ShowFindsAnyId.bend as F
import ../laws/InputIsComparedByNotes.bend as D1
import ../laws/ShowFindsWhatASourceHolds.bend as Laws
import ../laws/ShowReadsOneSource.bend as SR
import ../laws/SourceSplitIsOnePass.bend as OP
import ../laws/defs/CurrentRecords.bend as D2
import ./InputIsComparedByNotes.bend as P1
import ./ShowFindsAnyId.bend as P2
import ./ShowReadsOneSource.bend as P3
import ./SourceSplitIsOnePass.bend as P4
import ./lemmas/BoolFacts.bend as M1
import ./lemmas/CurrentFacts.bend as M4
import ./lemmas/PackingSteps.bend as M2
import ./lemmas/TextOrder.bend as M3

# --- the records with an id ---

# a record ahead of two lists, or not
def more_app(
  hit: Bool,
  -x: R.Record,
  -xs: List<&2, R.Record>,
  -ys: List<&2, R.Record>
) -> {I.Ids.more.if(hit, x, List.append(&2, R.Record, xs, ys))
    == List.append(&2, R.Record, I.Ids.more.if(hit, x, xs), ys) : List<&2, R.Record>}:
  match hit:
    case True{}:
      {==}
    case False{}:
      {==}

# those of two lists are those of each
law having_app:
  for +id: String
  for xs: List<&2, R.Record>
  for +ys: List<&2, R.Record>
  {Laws.having(id, List.append(&2, R.Record, xs, ys))
    == List.append(&2, R.Record, Laws.having(id, xs), Laws.having(id, ys)) : List<&2, R.Record>}

def having_app(id, xs, ys):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %Equal.sym(List<&2, R.Record>, Laws.having(id, List.append(&2, R.Record, rest, ys)),
        List.append(&2, R.Record, Laws.having(id, rest), Laws.having(id, ys)), having_app(id, rest, ys))
        : {I.Ids.more.if(String.eq(L.Live.id(x), id), x, _)
          == List.append(&2, R.Record, I.Ids.more.if(String.eq(L.Live.id(x), id), x, Laws.having(id, rest)),
            Laws.having(id, ys)) : List<&2, R.Record>}
      more_app(String.eq(L.Live.id(x), id), x, Laws.having(id, rest), Laws.having(id, ys))

# a record kept or not, turned round ahead of others
def turn_more(
  hit: Bool,
  -x: R.Record,
  -kept: List<&2, R.Record>,
  -hs: List<&2, R.Record>,
  -acc: List<&2, R.Record>
) -> {List.reverse.go(&2, R.Record, I.Ids.more.if(hit, x, kept), List.append(&2, R.Record, hs, acc))
    == List.reverse.go(&2, R.Record, kept, List.append(&2, R.Record, I.Ids.more.if(hit, x, hs), acc))
    : List<&2, R.Record>}:
  match hit:
    case True{}:
      {==}
    case False{}:
      {==}

# a batch gone through and turned round is its records with the id, in order
law gone_turned:
  for +id: String
  for ls: List<&2, F.Line>
  for +kept: List<&2, R.Record>
  for +acc: List<&2, R.Record>
  {List.reverse.go(&2, R.Record, Laws.gone_through(id, ls, kept), acc)
    == List.reverse.go(&2, R.Record, kept, List.append(&2, R.Record, Laws.having(id, F.recs(ls)), acc))
    : List<&2, R.Record>}

def gone_turned(id, ls, kept, acc):
  match ls:
    case Nil{}:
      {==}
    case Con{F.Line{_off, +rec}, +rest}:
      Equal.trans(List<&2, R.Record>,
        List.reverse.go(&2, R.Record,
          Laws.gone_through(id, rest, I.Ids.more.if(String.eq(L.Live.id(rec), id), rec, kept)), acc),
        List.reverse.go(&2, R.Record, I.Ids.more.if(String.eq(L.Live.id(rec), id), rec, kept),
          List.append(&2, R.Record, Laws.having(id, F.recs(rest)), acc)),
        List.reverse.go(&2, R.Record, kept, List.append(&2, R.Record,
          I.Ids.more.if(String.eq(L.Live.id(rec), id), rec, Laws.having(id, F.recs(rest))), acc)),
        gone_turned(id, rest, I.Ids.more.if(String.eq(L.Live.id(rec), id), rec, kept), acc),
        turn_more(String.eq(L.Live.id(rec), id), rec, kept, Laws.having(id, F.recs(rest)), acc))

# nothing after a list
def app_none(xs: List<&2, R.Record>) -> {List.append(&2, R.Record, xs, []) == xs : List<&2, R.Record>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %Equal.sym(List<&2, R.Record>, List.append(&2, R.Record, rest, []), rest, app_none(rest))
        : {x <> _ == x <> rest : List<&2, R.Record>}
      {==}

# what a batch read whole gives
def batch_having(
  +id: String,
  +ls: List<&2, F.Line>
) -> {List.reverse(&2, R.Record, Laws.gone_through(id, ls, [])) == Laws.having(id, F.recs(ls)) : List<&2, R.Record>}:
  Equal.trans(List<&2, R.Record>, List.reverse.go(&2, R.Record, Laws.gone_through(id, ls, []), []),
    List.append(&2, R.Record, Laws.having(id, F.recs(ls)), []), Laws.having(id, F.recs(ls)),
    gone_turned(id, ls, [], []), app_none(Laws.having(id, F.recs(ls))))

# a batch no line of which has the id's number has no record of it
law none_having:
  for +id: String
  for ls: List<&2, F.Line>
  for +e: {F.last_with(I.Ids.key(id), ls) == None{} : Maybe<&2, U32>}
  {[] == Laws.having(id, F.recs(ls)) : List<&2, R.Record>}

def none_having(id, ls, e):
  match ls:
    case Nil{}:
      {==}
    case Con{F.Line{+off, +rec}, +rest}:
      %Equal.sym(Bool, String.eq(L.Live.id(rec), id), False{},
        P2.other_id(String.eq(L.Live.id(rec), id), id, rec, off, {==},
          P2.either_r(F.last_with(I.Ids.key(id), rest),
            Bool.pick(Maybe<&2, U32>, U32.is_eq(I.Ids.key(L.Live.id(rec)), I.Ids.key(id)), Some{off}, None{}), e)))
        : {[] == I.Ids.more.if(_, rec, Laws.having(id, F.recs(rest))) : List<&2, R.Record>}
      none_having(id, rest, P2.either_l(F.last_with(I.Ids.key(id), rest),
        Bool.pick(Maybe<&2, U32>, U32.is_eq(I.Ids.key(L.Live.id(rec)), I.Ids.key(id)), Some{off}, None{}), e))

# --- the batches asked ---

# asked so, a batch gives all its records with the id after what those before
# it give
def Gives(ask: I.Ask, +num: U32, +asks: List<&2, I.Asked>, +id: String, +log: List<&2, F.Batch>) -> Type:
  {Laws.versions(I.Ids.asks.put(ask, num, asks), id, log)
    == List.append(&2, R.Record, Laws.versions(asks, id, log), Laws.having(id, F.recs(F.lines(num, log))))
    : List<&2, R.Record>}

# a batch that is asked for its last place with the number, m, gives all its
# records with the id
def one_versions(
  m: Maybe<&2, U32>,
  +id: String,
  +num: U32,
  +log: List<&2, F.Batch>,
  +asks: List<&2, I.Asked>,
  +e: {F.last_with(I.Ids.key(id), F.lines(num, log)) == m : Maybe<&2, U32>}
) -> Gives(F.one(m), num, asks, id, log):
  match m:
    case Some{+at}:
      %batch_having(id, F.lines(num, log))
        : {List.append(&2, R.Record, Laws.versions(asks, id, log),
            List.reverse(&2, R.Record, Laws.gone_through(id, F.lines(num, log), [])))
          == List.append(&2, R.Record, Laws.versions(asks, id, log), _) : List<&2, R.Record>}
      {==}
    case None{}:
      %none_having(id, F.lines(num, log), e)
        : {Laws.versions(asks, id, log) == List.append(&2, R.Record, Laws.versions(asks, id, log), _)
          : List<&2, R.Record>}
      Equal.sym(List<&2, R.Record>, List.append(&2, R.Record, Laws.versions(asks, id, log), []),
        Laws.versions(asks, id, log), app_none(Laws.versions(asks, id, log)))

# a batch gives all its records with the id, after the last noted (c) or not
def ask_versions(
  c: Bool,
  +id: String,
  +covered: U32,
  +num: U32,
  +news: List<&2, U32>,
  +olds: List<&2, U32>,
  +log: List<&2, F.Batch>,
  +asks: List<&2, I.Asked>,
  +ec: {U32.is_gt(num, covered) == c : Bool},
  hm: {Bool.or(U32.is_gt(num, covered), F.among(num, List.append(&2, U32, news, olds))) == True{} : Bool}
) -> Gives(I.Ids.ask(num, covered, P2.known(I.Ids.key(id), news, olds, log)), num, asks, id, log):
  match c:
    case True{}:
      %Equal.sym(Bool, U32.is_gt(num, covered), True{}, ec)
        : Gives(I.Ids.ask.if(_, num, P2.known(I.Ids.key(id), news, olds, log)), num, asks, id, log)
      %batch_having(id, F.lines(num, log))
        : {List.append(&2, R.Record, Laws.versions(asks, id, log),
            List.reverse(&2, R.Record, Laws.gone_through(id, F.lines(num, log), [])))
          == List.append(&2, R.Record, Laws.versions(asks, id, log), _) : List<&2, R.Record>}
      {==}
    case False{}:
      %Equal.sym(I.Ask, I.Ids.ask(num, covered, P2.known(I.Ids.key(id), news, olds, log)),
        F.one(F.last_with(I.Ids.key(id), F.lines(num, log))),
        F.asks_one_line(I.Ids.key(id), covered, num, news, olds, log, ec,
          P2.was_noted(U32.is_gt(num, covered), F.among(num, List.append(&2, U32, news, olds)), hm, ec)))
        : Gives(_, num, asks, id, log)
      one_versions(F.last_with(I.Ids.key(id), F.lines(num, log)), id, num, log, asks, {==})

# one more batch, the last of the log
def versions_step(
  +id: String,
  +low: Nat,
  +covered: U32,
  +ps: List<&2, I.Place>,
  +num: U32,
  +ls: List<&2, F.Line>,
  +rest: List<&2, F.Batch>,
  +log: List<&2, F.Batch>,
  n: {F.lines(num, log) == ls : List<&2, F.Line>},
  t: {num == U32.from_nat(1n+low) : U32},
  a: Gives(I.Ids.ask(num, covered, ps), num, I.Ids.asks(low, covered, ps), id, log),
  h: {Laws.versions(I.Ids.asks(low, covered, ps), id, log) == Laws.having(id, F.flat(rest)) : List<&2, R.Record>}
) -> {Laws.versions(I.Ids.asks(1n+low, covered, ps), id, log)
    == Laws.having(id, List.append(&2, R.Record, F.flat(rest), F.recs(ls))) : List<&2, R.Record>}:
  %Equal.sym(List<&2, R.Record>, Laws.having(id, List.append(&2, R.Record, F.flat(rest), F.recs(ls))),
    List.append(&2, R.Record, Laws.having(id, F.flat(rest)), Laws.having(id, F.recs(ls))),
    having_app(id, F.flat(rest), F.recs(ls)))
    : {Laws.versions(I.Ids.asks(1n+low, covered, ps), id, log) == _ : List<&2, R.Record>}
  %h
    : {Laws.versions(I.Ids.asks(1n+low, covered, ps), id, log)
      == List.append(&2, R.Record, _, Laws.having(id, F.recs(ls))) : List<&2, R.Record>}
  %n
    : {Laws.versions(I.Ids.asks(1n+low, covered, ps), id, log)
      == List.append(&2, R.Record, Laws.versions(I.Ids.asks(low, covered, ps), id, log), Laws.having(id, F.recs(_)))
      : List<&2, R.Record>}
  %t
    : {Laws.versions(I.Ids.asks.put(I.Ids.ask(_, covered, ps), _, I.Ids.asks(low, covered, ps)), id, log)
      == List.append(&2, R.Record, Laws.versions(I.Ids.asks(low, covered, ps), id, log),
        Laws.having(id, F.recs(F.lines(num, log)))) : List<&2, R.Record>}
  a

# the batches asked have all the records with the id
law versions_all:
  for +id: String
  for top: Nat
  for +covered: U32
  for +news: List<&2, U32>
  for +olds: List<&2, U32>
  for bs: List<&2, F.Batch>
  for +log: List<&2, F.Batch>
  for hn: F.numbered(bs, log)
  for ht: D1.counted(bs, top)
  for hm: F.marked(bs, covered, List.append(&2, U32, news, olds))
  {Laws.versions(I.Ids.asks(top, covered, P2.known(I.Ids.key(id), news, olds, log)), id, log)
    == Laws.having(id, F.flat(bs)) : List<&2, R.Record>}

def versions_all(id, top, covered, news, olds, bs, log, hn, ht, hm):
  match top bs:
    case 0n Nil{}:
      {==}
    case 0n Con{F.Batch{+num, +ls}, +rest}:
      Empty.absurd({[] == Laws.having(id, F.flat(F.Batch{num, ls} <> rest)) : List<&2, R.Record>}, ht)
    case 1n+less Nil{}:
      +low = less
      Empty.absurd({Laws.versions(I.Ids.asks(1n+low, covered, P2.known(I.Ids.key(id), news, olds, log)), id, log) == []
        : List<&2, R.Record>}, ht)
    case 1n+less Con{F.Batch{+num, +ls}, +rest}:
      match hn:
        case (n, ns):
          match ht:
            case (t, ts):
              match hm:
                case (m, ms):
                  +low = less
                  versions_step(id, low, covered, P2.known(I.Ids.key(id), news, olds, log), num, ls, rest, log, n, t,
                    ask_versions(U32.is_gt(num, covered), id, covered, num, news, olds, log,
                      I.Ids.asks(low, covered, P2.known(I.Ids.key(id), news, olds, log)), {==}, m),
                    versions_all(id, low, covered, news, olds, rest, log, ns, ts, ms))

# the last record found in the batches asked is the log's last
law last_marked:
  for +id: String
  for +covered: U32
  for +news: List<&2, U32>
  for +olds: List<&2, U32>
  for bs: List<&2, F.Batch>
  for +log: List<&2, F.Batch>
  for hn: F.numbered(bs, log)
  for hb: F.begun_all(bs)
  for hm: F.marked(bs, covered, List.append(&2, U32, news, olds))
  {P1.last(id, covered, P2.known(I.Ids.key(id), news, olds, log), bs) == P1.raw(id, F.flat(bs)) : Maybe<&2, R.Record>}

def last_marked(id, covered, news, olds, bs, log, hn, hb, hm):
  match bs:
    case Nil{}:
      {==}
    case Con{F.Batch{+num, +ls}, +rest}:
      match hn:
        case (n, ns):
          match hb:
            case (b, br):
              match hm:
                case (m, ms):
                  P1.last_step(id, covered, news, olds, num, ls, rest, log, n, b, m,
                    last_marked(id, covered, news, olds, rest, log, ns, br, ms))

# --- the last record, and the one a source holds ---

# the last of a list
def end(xs: List<&2, R.Record>) -> Maybe<&2, R.Record>:
  match xs:
    case Nil{}:
      None{}
    case Con{x, rest}:
      F.either(R.Record, end(rest), Some{x})

# a record with the id or not, last or not
def end_step(
  hit: Bool,
  -x: R.Record,
  +hs: List<&2, R.Record>
) -> {F.either(R.Record, end(hs), I.Ids.kept.if(hit, x, None{})) == end(I.Ids.more.if(hit, x, hs))
    : Maybe<&2, R.Record>}:
  match hit:
    case True{}:
      {==}
    case False{}:
      P2.either_none(R.Record, end(hs))

# the last record with the id is the last of those with it
law raw_end:
  for +id: String
  for xs: List<&2, R.Record>
  {P1.raw(id, xs) == end(Laws.having(id, xs)) : Maybe<&2, R.Record>}

def raw_end(id, xs):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %Equal.sym(Maybe<&2, R.Record>, P1.raw(id, rest), end(Laws.having(id, rest)), raw_end(id, rest))
        : {F.either(R.Record, _, I.Ids.kept.if(String.eq(L.Live.id(x), id), x, None{}))
          == end(I.Ids.more.if(String.eq(L.Live.id(x), id), x, Laws.having(id, rest))) : Maybe<&2, R.Record>}
      end_step(String.eq(L.Live.id(x), id), x, Laws.having(id, rest))

# a last record there is, or the one before it
def no_last(
  m: Maybe<&2, R.Record>,
  +x: R.Record,
  e: {F.either(R.Record, m, Some{x}) == None{} : Maybe<&2, R.Record>}
) -> Empty:
  match m:
    case None{}:
      P1.none_some(R.Record, x, Equal.sym(Maybe<&2, R.Record>, Some{x}, None{}, e))
    case Some{+r}:
      P1.none_some(R.Record, r, Equal.sym(Maybe<&2, R.Record>, Some{r}, None{}, e))

# a list without a last has none
def end_none(
  hs: List<&2, R.Record>,
  e: {end(hs) == None{} : Maybe<&2, R.Record>}
) -> {hs == [] : List<&2, R.Record>}:
  match hs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Empty.absurd({x <> rest == [] : List<&2, R.Record>}, no_last(end(rest), x, e))

# one record of a source that is no removal is held
def alone_held(
  +x: R.Record,
  g: {L.Live.gone(x) == False{} : Bool}
) -> {L.Live.anywhere([x]) == Some{x} : Maybe<&2, R.Record>}:
  %Equal.sym(Bool, L.Live.gone(x), False{}, g)
    : {L.Live.anywhere.or(None{}, Bool.or(_, False{}), x) == Some{x} : Maybe<&2, R.Record>}
  {==}

# the last of two records or more is that of those after the first
def rest_end(
  m: Maybe<&2, R.Record>,
  +x: R.Record,
  +y: R.Record,
  +rest: List<&2, R.Record>,
  +rec: R.Record,
  +em: {end(y <> rest) == m : Maybe<&2, R.Record>},
  e: {F.either(R.Record, m, Some{x}) == Some{rec} : Maybe<&2, R.Record>}
) -> {end(y <> rest) == Some{rec} : Maybe<&2, R.Record>}:
  match m:
    case None{}:
      Empty.absurd({end(y <> rest) == Some{rec} : Maybe<&2, R.Record>}, no_last(end(rest), y, em))
    case Some{+r}:
      Equal.trans(Maybe<&2, R.Record>, end(y <> rest), Some{r}, Some{rec}, em, e)

# the last record, when it is no removal, is the one its source holds
def end_held_at(
  rest: List<&2, R.Record>,
  +x: R.Record,
  +rec: R.Record,
  g: {L.Live.gone(rec) == False{} : Bool},
  +e: {end(x <> rest) == Some{rec} : Maybe<&2, R.Record>},
  ih: {end(rest) == Some{rec} : Maybe<&2, R.Record>} -> {L.Live.anywhere(rest) == Some{rec} : Maybe<&2, R.Record>}
) -> {L.Live.anywhere(x <> rest) == Some{rec} : Maybe<&2, R.Record>}:
  match rest:
    case Nil{}:
      %P1.some_eq(R.Record, x, rec, e)
        : {L.Live.anywhere([x]) == Some{_} : Maybe<&2, R.Record>}
      alone_held(x, (%Equal.sym(R.Record, x, rec, P1.some_eq(R.Record, x, rec, e)) : {L.Live.gone(_) == False{} : Bool}
        g))
    case Con{+y, +more}:
      %Equal.sym(Maybe<&2, R.Record>, L.Live.anywhere(y <> more), Some{rec},
        ih(rest_end(end(y <> more), x, y, more, rec, {==}, e)))
        : {L.Live.anywhere.or(_, Bool.or(L.Live.gone(x), L.Live.sourced(S.Shard.src(x), y <> more)), x) == Some{rec}
          : Maybe<&2, R.Record>}
      {==}

law end_held:
  for hs: List<&2, R.Record>
  for +rec: R.Record
  for +g: {L.Live.gone(rec) == False{} : Bool}
  for e: {end(hs) == Some{rec} : Maybe<&2, R.Record>}
  {L.Live.anywhere(hs) == Some{rec} : Maybe<&2, R.Record>}

def end_held(hs, rec, g, e):
  match hs:
    case Nil{}:
      Empty.absurd({None{} == Some{rec} : Maybe<&2, R.Record>}, P1.none_some(R.Record, rec, e))
    case Con{+x, +rest}:
      end_held_at(rest, x, rec, g, e, er => end_held(rest, rec, g, er))

# --- what a source holds ---

# what is held of the id is got
def Held(+id: String, xs: List<&2, R.Record>, got: Maybe<&2, R.Record>) -> Data:
  {L.Live.anywhere(Laws.having(id, xs)) == got : Maybe<&2, R.Record>}

# what a source has for the id is got
def Found(+id: String, src: String, xs: List<&2, R.Record>, got: Maybe<&2, R.Record>) -> Data:
  {L.Live.find(id, S.Shard.only(src, xs)) == got : Maybe<&2, R.Record>}

# a source has a record among those with the id when it has one with the id
def sourced_step(
  hit: Bool,
  mine: Bool,
  +id: String,
  +src: String,
  +x: R.Record,
  +rest: List<&2, R.Record>,
  eh: {String.eq(L.Live.id(x), id) == hit : Bool},
  em: {String.eq(S.Shard.src(x), src) == mine : Bool},
  h: {L.Live.sourced(src, Laws.having(id, rest)) == L.Live.has(id, S.Shard.only(src, rest)) : Bool}
) -> {L.Live.sourced(src, I.Ids.more.if(hit, x, Laws.having(id, rest)))
    == L.Live.has(id, S.Shard.only.if(mine, x, S.Shard.only(src, rest))) : Bool}:
  match hit mine:
    case True{} True{}:
      %Equal.sym(Bool, String.eq(S.Shard.src(x), src), True{}, em)
        : {Bool.or(_, L.Live.sourced(src, Laws.having(id, rest)))
          == Bool.or(String.eq(L.Live.id(x), id), L.Live.has(id, S.Shard.only(src, rest))) : Bool}
      %Equal.sym(Bool, String.eq(L.Live.id(x), id), True{}, eh)
        : {True{} == Bool.or(_, L.Live.has(id, S.Shard.only(src, rest))) : Bool}
      {==}
    case True{} False{}:
      %Equal.sym(Bool, String.eq(S.Shard.src(x), src), False{}, em)
        : {Bool.or(_, L.Live.sourced(src, Laws.having(id, rest)))
          == L.Live.has(id, S.Shard.only(src, rest)) : Bool}
      h
    case False{} True{}:
      %Equal.sym(Bool, String.eq(L.Live.id(x), id), False{}, eh)
        : {L.Live.sourced(src, Laws.having(id, rest))
          == Bool.or(_, L.Live.has(id, S.Shard.only(src, rest))) : Bool}
      h
    case False{} False{}:
      h

law sourced_has:
  for +id: String
  for +src: String
  for xs: List<&2, R.Record>
  {L.Live.sourced(src, Laws.having(id, xs)) == L.Live.has(id, S.Shard.only(src, xs)) : Bool}

def sourced_has(id, src, xs):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      sourced_step(String.eq(L.Live.id(x), id), String.eq(S.Shard.src(x), src), id, src, x, rest, {==}, {==},
        sourced_has(id, src, rest))

# an id that no record has is found in none
def find_none_step(
  hit: Bool,
  -later: Unit -> Bool,
  -gone: Bool,
  -x: R.Record,
  -m: Maybe<&2, R.Record>,
  -b: Bool,
  e: {Bool.or(hit, b) == False{} : Bool},
  h: {m == None{} : Maybe<&2, R.Record>}
) -> {L.Live.found.at(hit, later, gone, x, m) == None{} : Maybe<&2, R.Record>}:
  match hit:
    case True{}:
      Empty.absurd({L.Live.found.at(True{}, later, gone, x, m) == None{} : Maybe<&2, R.Record>},
        M1.clash(Equal.sym(Bool, True{}, False{}, e)))
    case False{}:
      h

law find_none:
  for +id: String
  for xs: List<&2, R.Record>
  for +e: {L.Live.has(id, xs) == False{} : Bool}
  {L.Live.find(id, xs) == None{} : Maybe<&2, R.Record>}

def find_none(id, xs, e):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      find_none_step(String.eq(L.Live.id(x), id), _u => L.Live.has(L.Live.id(x), rest), L.Live.gone(x), x,
        L.Live.find(id, rest), L.Live.has(id, rest), e,
        find_none(id, rest, M4.or_fr(String.eq(L.Live.id(x), id), L.Live.has(id, rest), e)))

# nothing taken: nothing after, and the record is past
def none_after(
  m: Maybe<&2, R.Record>,
  past: Bool,
  +x: R.Record,
  e: {L.Live.anywhere.or(m, past, x) == None{} : Maybe<&2, R.Record>}
) -> {m == None{} : Maybe<&2, R.Record>}:
  match m past:
    case None{} _:
      {==}
    case Some{+r} _:
      e

def none_past(
  m: Maybe<&2, R.Record>,
  past: Bool,
  +x: R.Record,
  e: {L.Live.anywhere.or(m, past, x) == None{} : Maybe<&2, R.Record>}
) -> {past == True{} : Bool}:
  match m past:
    case _ True{}:
      {==}
    case None{} False{}:
      Empty.absurd({False{} == True{} : Bool},
        P1.none_some(R.Record, x, Equal.sym(Maybe<&2, R.Record>, Some{x}, None{}, e)))
    case Some{+r} False{}:
      Empty.absurd({False{} == True{} : Bool},
        P1.none_some(R.Record, r, Equal.sym(Maybe<&2, R.Record>, Some{r}, None{}, e)))

# nothing later and past: a removal
def gone_past(
  gone: Bool,
  -b: Bool,
  eb: {b == False{} : Bool},
  p: {Bool.or(gone, b) == True{} : Bool}
) -> {gone == True{} : Bool}:
  match gone:
    case True{}:
      {==}
    case False{}:
      Equal.trans(Bool, False{}, b, True{}, Equal.sym(Bool, b, False{}, eb), p)

# without a later one what follows has no say
def same_none(
  gone: Bool,
  -x: R.Record,
  -m: Maybe<&2, R.Record>
) -> {L.Live.found(False{}, gone, x, m) == L.Live.found(False{}, gone, x, None{}) : Maybe<&2, R.Record>}:
  match gone:
    case True{}:
      {==}
    case False{}:
      {==}

# what a source gives for the id of a record of its own: what follows, when a
# later one has the id
def later_here(
  +x: R.Record,
  +rs: List<&2, R.Record>,
  -got: Maybe<&2, R.Record>,
  el: {L.Live.has(L.Live.id(x), rs) == True{} : Bool},
  f: {L.Live.find(L.Live.id(x), rs) == got : Maybe<&2, R.Record>}
) -> {L.Live.find(L.Live.id(x), x <> rs) == got : Maybe<&2, R.Record>}:
  %Equal.sym(Bool, String.eq(L.Live.id(x), L.Live.id(x)), True{}, M2.eq_refl(L.Live.id(x)))
    : {L.Live.found.at(_, _u => L.Live.has(L.Live.id(x), rs), L.Live.gone(x), x, L.Live.find(L.Live.id(x), rs)) == got
      : Maybe<&2, R.Record>}
  %Equal.sym(Bool, L.Live.has(L.Live.id(x), rs), True{}, el)
    : {L.Live.found(_, L.Live.gone(x), x, L.Live.find(L.Live.id(x), rs)) == got : Maybe<&2, R.Record>}
  f

# else the record, or none when it is a removal
def last_here(
  +x: R.Record,
  +rs: List<&2, R.Record>,
  +gone: Bool,
  el: {L.Live.has(L.Live.id(x), rs) == False{} : Bool},
  eg: {L.Live.gone(x) == gone : Bool}
) -> {L.Live.find(L.Live.id(x), x <> rs) == L.Live.found(False{}, gone, x, None{}) : Maybe<&2, R.Record>}:
  %Equal.sym(Bool, String.eq(L.Live.id(x), L.Live.id(x)), True{}, M2.eq_refl(L.Live.id(x)))
    : {L.Live.found.at(_, _u => L.Live.has(L.Live.id(x), rs), L.Live.gone(x), x, L.Live.find(L.Live.id(x), rs))
      == L.Live.found(False{}, gone, x, None{}) : Maybe<&2, R.Record>}
  %Equal.sym(Bool, L.Live.has(L.Live.id(x), rs), False{}, el)
    : {L.Live.found(_, L.Live.gone(x), x, L.Live.find(L.Live.id(x), rs)) == L.Live.found(False{}, gone, x, None{})
      : Maybe<&2, R.Record>}
  %eg
    : {L.Live.found(False{}, L.Live.gone(x), x, L.Live.find(L.Live.id(x), rs)) == L.Live.found(False{}, _, x, None{})
      : Maybe<&2, R.Record>}
  same_none(L.Live.gone(x), x, L.Live.find(L.Live.id(x), rs))

# the record of another id ahead changes nothing
def other_here(
  +id: String,
  +x: R.Record,
  +rs: List<&2, R.Record>,
  -got: Maybe<&2, R.Record>,
  eh: {String.eq(L.Live.id(x), id) == False{} : Bool},
  f: {L.Live.find(id, rs) == got : Maybe<&2, R.Record>}
) -> {L.Live.find(id, x <> rs) == got : Maybe<&2, R.Record>}:
  %Equal.sym(Bool, String.eq(L.Live.id(x), id), False{}, eh)
    : {L.Live.found.at(_, _u => L.Live.has(L.Live.id(x), rs), L.Live.gone(x), x, L.Live.find(id, rs)) == got
      : Maybe<&2, R.Record>}
  f

# a source has nothing for the id of a record of its own that is past
def past_here(
  later: Bool,
  +x: R.Record,
  +rest: List<&2, R.Record>,
  +el: {L.Live.has(L.Live.id(x), S.Shard.only(S.Shard.src(x), rest)) == later : Bool},
  p: {Bool.or(L.Live.gone(x), L.Live.sourced(S.Shard.src(x), Laws.having(L.Live.id(x), rest))) == True{} : Bool},
  f: {L.Live.find(L.Live.id(x), S.Shard.only(S.Shard.src(x), rest)) == None{} : Maybe<&2, R.Record>}
) -> {L.Live.find(L.Live.id(x), x <> S.Shard.only(S.Shard.src(x), rest)) == None{} : Maybe<&2, R.Record>}:
  match later:
    case True{}:
      later_here(x, S.Shard.only(S.Shard.src(x), rest), None{}, el, f)
    case False{}:
      last_here(x, S.Shard.only(S.Shard.src(x), rest), True{}, el, gone_past(L.Live.gone(x),
        L.Live.sourced(S.Shard.src(x), Laws.having(L.Live.id(x), rest)),
        Equal.trans(Bool, L.Live.sourced(S.Shard.src(x), Laws.having(L.Live.id(x), rest)),
          L.Live.has(L.Live.id(x), S.Shard.only(S.Shard.src(x), rest)), False{},
          sourced_has(L.Live.id(x), S.Shard.src(x), rest), el), p))

# a record of another id ahead, of the source (mine) or not
def miss(
  mine: Bool,
  +id: String,
  +x: R.Record,
  +rs: List<&2, R.Record>,
  -got: Maybe<&2, R.Record>,
  eh: {String.eq(L.Live.id(x), id) == False{} : Bool},
  f: {L.Live.find(id, rs) == got : Maybe<&2, R.Record>}
) -> {L.Live.find(id, S.Shard.only.if(mine, x, rs)) == got : Maybe<&2, R.Record>}:
  match mine:
    case False{}:
      f
    case True{}:
      other_here(id, x, rs, got, eh, f)

# one more record, with the id (hit) or not, of the source (mine) or not, when
# none is held
def none_step(
  hit: Bool,
  mine: Bool,
  +id: String,
  +src: String,
  +x: R.Record,
  +rest: List<&2, R.Record>,
  +eh: {String.eq(L.Live.id(x), id) == hit : Bool},
  +em: {String.eq(S.Shard.src(x), src) == mine : Bool},
  +e: {L.Live.anywhere(I.Ids.more.if(hit, x, Laws.having(id, rest))) == None{} : Maybe<&2, R.Record>},
  ih: Held(id, rest, None{}) -> Found(id, src, rest, None{})
) -> {L.Live.find(id, S.Shard.only.if(mine, x, S.Shard.only(src, rest))) == None{} : Maybe<&2, R.Record>}:
  match hit mine:
    case False{} _:
      miss(mine, id, x, S.Shard.only(src, rest), None{}, eh, ih(e))
    case True{} False{}:
      ih(none_after(L.Live.anywhere(Laws.having(id, rest)),
        Bool.or(L.Live.gone(x), L.Live.sourced(S.Shard.src(x), Laws.having(id, rest))), x, e))
    case True{} True{}:
      +f = ih(none_after(L.Live.anywhere(Laws.having(id, rest)),
        Bool.or(L.Live.gone(x), L.Live.sourced(S.Shard.src(x), Laws.having(id, rest))), x, e))
      +p = none_past(L.Live.anywhere(Laws.having(id, rest)),
        Bool.or(L.Live.gone(x), L.Live.sourced(S.Shard.src(x), Laws.having(id, rest))), x, e)
      %M3.eq_true(L.Live.id(x), id, eh)
        : {L.Live.find(_, x <> S.Shard.only(src, rest)) == None{} : Maybe<&2, R.Record>}
      %M3.eq_true(S.Shard.src(x), src, em)
        : {L.Live.find(L.Live.id(x), x <> S.Shard.only(_, rest)) == None{} : Maybe<&2, R.Record>}
      past_here(L.Live.has(L.Live.id(x), S.Shard.only(S.Shard.src(x), rest)), x, rest, {==},
        (%Equal.sym(String, L.Live.id(x), id, M3.eq_true(L.Live.id(x), id, eh))
            : {Bool.or(L.Live.gone(x), L.Live.sourced(S.Shard.src(x), Laws.having(_, rest))) == True{} : Bool}
          p),
        (%Equal.sym(String, L.Live.id(x), id, M3.eq_true(L.Live.id(x), id, eh))
            : {L.Live.find(_, S.Shard.only(S.Shard.src(x), rest)) == None{} : Maybe<&2, R.Record>};
          %Equal.sym(String, S.Shard.src(x), src, M3.eq_true(S.Shard.src(x), src, em))
            : {L.Live.find(id, S.Shard.only(_, rest)) == None{} : Maybe<&2, R.Record>};
          f))

def Laws.held_by_none(id, src, xs, e):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      none_step(String.eq(L.Live.id(x), id), String.eq(S.Shard.src(x), src), id, src, x, rest, {==}, {==}, e,
        er => Laws.held_by_none(id, src, rest, er))

# a source that has a record with the id has one of its records
def found_has(
  later: Bool,
  +id: String,
  +rs: List<&2, R.Record>,
  -rec: R.Record,
  el: {L.Live.has(id, rs) == later : Bool},
  f: {L.Live.find(id, rs) == Some{rec} : Maybe<&2, R.Record>}
) -> {later == True{} : Bool}:
  match later:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, P1.none_some(R.Record, rec,
        Equal.trans(Maybe<&2, R.Record>, None{}, L.Live.find(id, rs), Some{rec},
          Equal.sym(Maybe<&2, R.Record>, L.Live.find(id, rs), None{}, find_none(id, rs, el)), f)))

# one more record, its source rec's (mine) or not, that is not the one held
def some_later(
  mine: Bool,
  +id: String,
  +src: String,
  +x: R.Record,
  +rest: List<&2, R.Record>,
  +rec: R.Record,
  +eh: {String.eq(L.Live.id(x), id) == True{} : Bool},
  +f: {L.Live.find(id, S.Shard.only(src, rest)) == Some{rec} : Maybe<&2, R.Record>}
) -> {L.Live.find(id, S.Shard.only.if(mine, x, S.Shard.only(src, rest))) == Some{rec} : Maybe<&2, R.Record>}:
  match mine:
    case False{}:
      f
    case True{}:
      %M3.eq_true(L.Live.id(x), id, eh)
        : {L.Live.find(_, x <> S.Shard.only(src, rest)) == Some{rec} : Maybe<&2, R.Record>}
      later_here(x, S.Shard.only(src, rest), Some{rec},
        (%Equal.sym(String, L.Live.id(x), id, M3.eq_true(L.Live.id(x), id, eh))
            : {L.Live.has(_, S.Shard.only(src, rest)) == True{} : Bool}
          found_has(L.Live.has(id, S.Shard.only(src, rest)), id, S.Shard.only(src, rest), rec, {==}, f)),
        (%Equal.sym(String, L.Live.id(x), id, M3.eq_true(L.Live.id(x), id, eh))
            : {L.Live.find(_, S.Shard.only(src, rest)) == Some{rec} : Maybe<&2, R.Record>}
          f))

# the record held, no later one its source's
def this_here(
  +x: R.Record,
  +rest: List<&2, R.Record>,
  +p: {Bool.or(L.Live.gone(x), L.Live.sourced(S.Shard.src(x), Laws.having(L.Live.id(x), rest))) == False{} : Bool}
) -> {L.Live.find(L.Live.id(x), S.Shard.only.if(String.eq(S.Shard.src(x), S.Shard.src(x)), x,
      S.Shard.only(S.Shard.src(x), rest))) == Some{x} : Maybe<&2, R.Record>}:
  %Equal.sym(Bool, String.eq(S.Shard.src(x), S.Shard.src(x)), True{}, M2.eq_refl(S.Shard.src(x)))
    : {L.Live.find(L.Live.id(x), S.Shard.only.if(_, x, S.Shard.only(S.Shard.src(x), rest))) == Some{x}
      : Maybe<&2, R.Record>}
  last_here(x, S.Shard.only(S.Shard.src(x), rest), False{},
    Equal.trans(Bool, L.Live.has(L.Live.id(x), S.Shard.only(S.Shard.src(x), rest)),
      L.Live.sourced(S.Shard.src(x), Laws.having(L.Live.id(x), rest)), False{},
      Equal.sym(Bool, L.Live.sourced(S.Shard.src(x), Laws.having(L.Live.id(x), rest)),
        L.Live.has(L.Live.id(x), S.Shard.only(S.Shard.src(x), rest)),
        sourced_has(L.Live.id(x), S.Shard.src(x), rest)),
      M4.or_fr(L.Live.gone(x), L.Live.sourced(S.Shard.src(x), Laws.having(L.Live.id(x), rest)), p)),
    M4.or_fl(L.Live.gone(x), L.Live.sourced(S.Shard.src(x), Laws.having(L.Live.id(x), rest)), p))

# a record with the id: a later one is held, or it is
def some_hit(
  m: Maybe<&2, R.Record>,
  past: Bool,
  +id: String,
  +x: R.Record,
  +rest: List<&2, R.Record>,
  +rec: R.Record,
  +eh: {String.eq(L.Live.id(x), id) == True{} : Bool},
  +em: {L.Live.anywhere(Laws.having(id, rest)) == m : Maybe<&2, R.Record>},
  +p: {Bool.or(L.Live.gone(x), L.Live.sourced(S.Shard.src(x), Laws.having(id, rest))) == past : Bool},
  +e: {L.Live.anywhere.or(m, past, x) == Some{rec} : Maybe<&2, R.Record>},
  ih: Held(id, rest, Some{rec}) -> Found(id, S.Shard.src(rec), rest, Some{rec})
) -> {L.Live.find(id, S.Shard.only(S.Shard.src(rec), x <> rest)) == Some{rec} : Maybe<&2, R.Record>}:
  match m past:
    case Some{+r} _:
      some_later(String.eq(S.Shard.src(x), S.Shard.src(rec)), id, S.Shard.src(rec), x, rest, rec, eh,
        ih(Equal.trans(Maybe<&2, R.Record>, L.Live.anywhere(Laws.having(id, rest)), Some{r}, Some{rec}, em, e)))
    case None{} True{}:
      Empty.absurd({L.Live.find(id, S.Shard.only(S.Shard.src(rec), x <> rest)) == Some{rec} : Maybe<&2, R.Record>},
        P1.none_some(R.Record, rec, e))
    case None{} False{}:
      %P1.some_eq(R.Record, x, rec, e)
        : {L.Live.find(id, S.Shard.only(S.Shard.src(_), x <> rest)) == Some{_} : Maybe<&2, R.Record>}
      %M3.eq_true(L.Live.id(x), id, eh)
        : {L.Live.find(_, S.Shard.only(S.Shard.src(x), x <> rest)) == Some{x} : Maybe<&2, R.Record>}
      this_here(x, rest,
        (%Equal.sym(String, L.Live.id(x), id, M3.eq_true(L.Live.id(x), id, eh))
            : {Bool.or(L.Live.gone(x), L.Live.sourced(S.Shard.src(x), Laws.having(_, rest))) == False{} : Bool}
          p))

# one more record, with the id (hit) or not, when one is held
def some_step(
  hit: Bool,
  +id: String,
  +x: R.Record,
  +rest: List<&2, R.Record>,
  +rec: R.Record,
  +eh: {String.eq(L.Live.id(x), id) == hit : Bool},
  +e: {L.Live.anywhere(I.Ids.more.if(hit, x, Laws.having(id, rest))) == Some{rec} : Maybe<&2, R.Record>},
  ih: Held(id, rest, Some{rec}) -> Found(id, S.Shard.src(rec), rest, Some{rec})
) -> {L.Live.find(id, S.Shard.only(S.Shard.src(rec), x <> rest)) == Some{rec} : Maybe<&2, R.Record>}:
  match hit:
    case False{}:
      miss(String.eq(S.Shard.src(x), S.Shard.src(rec)), id, x, S.Shard.only(S.Shard.src(rec), rest), Some{rec},
        eh, ih(e))
    case True{}:
      some_hit(L.Live.anywhere(Laws.having(id, rest)),
        Bool.or(L.Live.gone(x), L.Live.sourced(S.Shard.src(x), Laws.having(id, rest))), id, x, rest, rec, eh, {==},
        {==}, e, ih)

def Laws.held_by_its_source(id, xs, rec, e):
  match xs:
    case Nil{}:
      e
    case Con{+x, +rest}:
      some_step(String.eq(L.Live.id(x), id), id, x, rest, rec, {==}, e,
        er => Laws.held_by_its_source(id, rest, rec, er))

# --- the source an id names ---

# a record with the id or not, of the source or not, ahead of a list that is
# the same put together either way
def only_step(
  hit: Bool,
  mine: Bool,
  +id: String,
  +src: String,
  +x: R.Record,
  hs: List<&2, R.Record>,
  +ys: List<&2, R.Record>,
  +eh: {String.eq(L.Live.id(x), id) == hit : Bool},
  em: {String.eq(S.Shard.src(x), src) == mine : Bool},
  ih: {S.Shard.only(src, hs) == Laws.having(id, ys) : List<&2, R.Record>}
) -> {S.Shard.only(src, I.Ids.more.if(hit, x, hs)) == Laws.having(id, S.Shard.only.if(mine, x, ys))
    : List<&2, R.Record>}:
  match hit mine:
    case False{} False{}:
      ih
    case False{} True{}:
      %Equal.sym(Bool, String.eq(L.Live.id(x), id), False{}, eh)
        : {S.Shard.only(src, hs) == I.Ids.more.if(_, x, Laws.having(id, ys)) : List<&2, R.Record>}
      ih
    case True{} False{}:
      %Equal.sym(Bool, String.eq(S.Shard.src(x), src), False{}, em)
        : {S.Shard.only.if(_, x, S.Shard.only(src, hs)) == Laws.having(id, ys) : List<&2, R.Record>}
      ih
    case True{} True{}:
      %Equal.sym(Bool, String.eq(S.Shard.src(x), src), True{}, em)
        : {S.Shard.only.if(_, x, S.Shard.only(src, hs)) == Laws.having(id, x <> ys) : List<&2, R.Record>}
      %Equal.sym(Bool, String.eq(L.Live.id(x), id), True{}, eh)
        : {x <> S.Shard.only(src, hs) == I.Ids.more.if(_, x, Laws.having(id, ys)) : List<&2, R.Record>}
      %ih : {x <> S.Shard.only(src, hs) == x <> _ : List<&2, R.Record>}
      {==}

# the records with an id that are of a source are the source's with the id
law only_having:
  for +id: String
  for +src: String
  for xs: List<&2, R.Record>
  {S.Shard.only(src, Laws.having(id, xs)) == Laws.having(id, S.Shard.only(src, xs)) : List<&2, R.Record>}

def only_having(id, src, xs):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      only_step(String.eq(L.Live.id(x), id), String.eq(S.Shard.src(x), src), id, src, x, Laws.having(id, rest),
        S.Shard.only(src, rest), {==}, {==}, only_having(id, src, rest))

# a record with the id or not ahead of a list that has none without it
def twice_step(
  hit: Bool,
  +id: String,
  +x: R.Record,
  hs: List<&2, R.Record>,
  eh: {String.eq(L.Live.id(x), id) == hit : Bool},
  ih: {Laws.having(id, hs) == hs : List<&2, R.Record>}
) -> {Laws.having(id, I.Ids.more.if(hit, x, hs)) == I.Ids.more.if(hit, x, hs) : List<&2, R.Record>}:
  match hit:
    case False{}:
      ih
    case True{}:
      %Equal.sym(Bool, String.eq(L.Live.id(x), id), True{}, eh)
        : {I.Ids.more.if(_, x, Laws.having(id, hs)) == x <> hs : List<&2, R.Record>}
      %ih : {x <> Laws.having(id, hs) == x <> _ : List<&2, R.Record>}
      {==}

# the records with the id are all of those with the id
law having_twice:
  for +id: String
  for xs: List<&2, R.Record>
  {Laws.having(id, Laws.having(id, xs)) == Laws.having(id, xs) : List<&2, R.Record>}

def having_twice(id, xs):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      twice_step(String.eq(L.Live.id(x), id), id, x, Laws.having(id, rest), {==}, having_twice(id, rest))

# what is found of an id is what the last of the records with it says
def find_end(
  +id: String,
  +xs: List<&2, R.Record>
) -> {L.Live.find(id, xs) == I.Ids.now(end(Laws.having(id, xs))) : Maybe<&2, R.Record>}:
  %raw_end(id, xs) : {L.Live.find(id, xs) == I.Ids.now(_) : Maybe<&2, R.Record>}
  P1.raw_find(id, xs)

# so the records with the id are enough to find it
def find_having(
  +id: String,
  +xs: List<&2, R.Record>
) -> {L.Live.find(id, Laws.having(id, xs)) == L.Live.find(id, xs) : Maybe<&2, R.Record>}:
  %Equal.sym(Maybe<&2, R.Record>, L.Live.find(id, xs), I.Ids.now(end(Laws.having(id, xs))), find_end(id, xs))
    : {L.Live.find(id, Laws.having(id, xs)) == _ : Maybe<&2, R.Record>}
  %having_twice(id, xs) : {L.Live.find(id, Laws.having(id, xs)) == I.Ids.now(end(_)) : Maybe<&2, R.Record>}
  find_end(id, Laws.having(id, xs))

# in a source too
def find_only(
  +id: String,
  +src: String,
  +xs: List<&2, R.Record>
) -> {L.Live.find(id, S.Shard.only(src, Laws.having(id, xs))) == L.Live.find(id, S.Shard.only(src, xs))
    : Maybe<&2, R.Record>}:
  %Equal.sym(List<&2, R.Record>, S.Shard.only(src, Laws.having(id, xs)), Laws.having(id, S.Shard.only(src, xs)),
    only_having(id, src, xs)) : {L.Live.find(id, _) == L.Live.find(id, S.Shard.only(src, xs)) : Maybe<&2, R.Record>}
  find_having(id, S.Shard.only(src, xs))

def Laws.named_wins(id, src, xs, rec, e):
  %Equal.sym(Maybe<&2, R.Record>, L.Live.find(id, S.Shard.only(src, Laws.having(id, xs))), Some{rec},
    Equal.trans(Maybe<&2, R.Record>, L.Live.find(id, S.Shard.only(src, Laws.having(id, xs))),
      L.Live.find(id, S.Shard.only(src, xs)), Some{rec}, find_only(id, src, xs), e))
    : {L.Live.or(_, L.Live.anywhere(Laws.having(id, xs))) == Some{rec} : Maybe<&2, R.Record>}
  {==}

def Laws.else_anywhere(id, src, xs, e):
  %Equal.sym(Maybe<&2, R.Record>, L.Live.find(id, S.Shard.only(src, Laws.having(id, xs))), None{},
    Equal.trans(Maybe<&2, R.Record>, L.Live.find(id, S.Shard.only(src, Laws.having(id, xs))),
      L.Live.find(id, S.Shard.only(src, xs)), None{}, find_only(id, src, xs), e))
    : {L.Live.or(_, L.Live.anywhere(Laws.having(id, xs))) == L.Live.anywhere(Laws.having(id, xs))
      : Maybe<&2, R.Record>}
  {==}

# an id is among the records with it when it is among all
def has_step(
  hit: Bool,
  +id: String,
  +x: R.Record,
  hs: List<&2, R.Record>,
  -has: Bool,
  eh: {String.eq(L.Live.id(x), id) == hit : Bool},
  ih: {L.Live.has(id, hs) == has : Bool}
) -> {L.Live.has(id, I.Ids.more.if(hit, x, hs)) == Bool.or(hit, has) : Bool}:
  match hit:
    case False{}:
      ih
    case True{}:
      %Equal.sym(Bool, String.eq(L.Live.id(x), id), True{}, eh) : {Bool.or(_, L.Live.has(id, hs)) == True{} : Bool}
      {==}

law has_having:
  for +id: String
  for xs: List<&2, R.Record>
  {L.Live.has(id, Laws.having(id, xs)) == L.Live.has(id, xs) : Bool}

def has_having(id, xs):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      has_step(String.eq(L.Live.id(x), id), id, x, Laws.having(id, rest), L.Live.has(id, rest), {==},
        has_having(id, rest))

# what a batch says of an id its records with it say
def latest_by(
  has: Bool,
  +id: String,
  +ys: List<&2, R.Record>,
  -held: List<&2, R.Record>
) -> {L.Live.latest.if(has, id, Laws.having(id, ys), held) == L.Live.latest.if(has, id, ys, held)
    : Maybe<&2, R.Record>}:
  match has:
    case True{}:
      find_having(id, ys)
    case False{}:
      {==}

# so what the batches waiting say of an id their records with it do
def latest_having(
  +id: String,
  +src: String,
  +waiting: List<&2, R.Record>,
  +held: List<&2, R.Record>
) -> {L.Live.latest(id, S.Shard.only(src, Laws.having(id, waiting)), held)
    == L.Live.latest(id, S.Shard.only(src, waiting), held) : Maybe<&2, R.Record>}:
  %Equal.sym(List<&2, R.Record>, S.Shard.only(src, Laws.having(id, waiting)),
    Laws.having(id, S.Shard.only(src, waiting)), only_having(id, src, waiting))
    : {L.Live.latest(id, _, held) == L.Live.latest(id, S.Shard.only(src, waiting), held) : Maybe<&2, R.Record>}
  %Equal.sym(Bool, L.Live.has(id, Laws.having(id, S.Shard.only(src, waiting))),
    L.Live.has(id, S.Shard.only(src, waiting)), has_having(id, S.Shard.only(src, waiting)))
    : {L.Live.latest.if(_, id, Laws.having(id, S.Shard.only(src, waiting)), held)
      == L.Live.latest(id, S.Shard.only(src, waiting), held) : Maybe<&2, R.Record>}
  latest_by(L.Live.has(id, S.Shard.only(src, waiting)), id, S.Shard.only(src, waiting), held)

def Laws.shards_say_the_same(cap, id, src, bs, olds, waiting, rec, hc, hf, hx, e):
  Laws.named_wins(id, src, List.append(&2, R.Record, olds, waiting), rec,
    (%Equal.sym(List<&2, R.Record>, S.Shard.only(src, List.append(&2, R.Record, olds, waiting)),
        List.append(&2, R.Record, S.Shard.only(src, olds), S.Shard.only(src, waiting)),
        OP.only_append(src, olds, waiting)) : {L.Live.find(id, _) == Some{rec} : Maybe<&2, R.Record>};
      %Equal.sym(List<&2, R.Record>, S.Shard.only(src, olds), D2.flat(bs), hx)
        : {L.Live.find(id, List.append(&2, R.Record, _, S.Shard.only(src, waiting))) == Some{rec}
          : Maybe<&2, R.Record>};
      %SR.show_waiting(cap, id, bs, S.Shard.only(src, waiting), hc, hf) : {_ == Some{rec} : Maybe<&2, R.Record>};
      %latest_having(id, src, waiting, L.Live.held(S.Shard.pack(cap, 1, D2.after(bs, []))))
        : {_ == Some{rec} : Maybe<&2, R.Record>};
      e))

# --- what is shown ---

# what is shown when there is a last record, a removal or not, and the id
# names no source
def shown_unnamed(
  gone: Bool,
  +rec: R.Record,
  +hs: List<&2, R.Record>,
  +g: {L.Live.gone(rec) == gone : Bool},
  e: {end(hs) == Some{rec} : Maybe<&2, R.Record>}
) -> {F.either(R.Record, I.Ids.current(rec), L.Live.anywhere(hs)) == L.Live.anywhere(hs) : Maybe<&2, R.Record>}:
  match gone:
    case True{}:
      %Equal.sym(Bool, L.Live.gone(rec), True{}, g)
        : {F.either(R.Record, Bool.pick(Maybe<&2, R.Record>, _, None{}, Some{rec}), L.Live.anywhere(hs))
          == L.Live.anywhere(hs) : Maybe<&2, R.Record>}
      {==}
    case False{}:
      %Equal.sym(Bool, L.Live.gone(rec), False{}, g)
        : {F.either(R.Record, Bool.pick(Maybe<&2, R.Record>, _, None{}, Some{rec}), L.Live.anywhere(hs))
          == L.Live.anywhere(hs) : Maybe<&2, R.Record>}
      Equal.sym(Maybe<&2, R.Record>, L.Live.anywhere(hs), Some{rec}, end_held(hs, rec, g, e))

# and when it names one, the record's own or not
def shown_named(
  own: Bool,
  gone: Bool,
  +named: String,
  +id: String,
  +xs: List<&2, R.Record>,
  +rec: R.Record,
  eo: {String.eq(S.Shard.src(rec), named) == own : Bool},
  +g: {L.Live.gone(rec) == gone : Bool},
  e: {end(Laws.having(id, xs)) == Some{rec} : Maybe<&2, R.Record>}
) -> {F.either(R.Record, I.Ids.now(I.Ids.own.if(own, rec)), L.Live.meant(Some{named}, id, Laws.having(id, xs)))
    == L.Live.meant(Some{named}, id, Laws.having(id, xs)) : Maybe<&2, R.Record>}:
  match own gone:
    case False{} _:
      {==}
    case True{} True{}:
      %Equal.sym(Bool, L.Live.gone(rec), True{}, g)
        : {F.either(R.Record, Bool.pick(Maybe<&2, R.Record>, _, None{}, Some{rec}),
            L.Live.meant(Some{named}, id, Laws.having(id, xs)))
          == L.Live.meant(Some{named}, id, Laws.having(id, xs)) : Maybe<&2, R.Record>}
      {==}
    case True{} False{}:
      %Equal.sym(Bool, L.Live.gone(rec), False{}, g)
        : {F.either(R.Record, Bool.pick(Maybe<&2, R.Record>, _, None{}, Some{rec}),
            L.Live.meant(Some{named}, id, Laws.having(id, xs)))
          == L.Live.meant(Some{named}, id, Laws.having(id, xs)) : Maybe<&2, R.Record>}
      Equal.sym(Maybe<&2, R.Record>, L.Live.meant(Some{named}, id, Laws.having(id, xs)), Some{rec},
        Laws.named_wins(id, named, xs, rec,
          (%M3.eq_true(S.Shard.src(rec), named, eo)
              : {L.Live.find(id, S.Shard.only(_, xs)) == Some{rec} : Maybe<&2, R.Record>}
            Laws.held_by_its_source(id, xs, rec, end_held(Laws.having(id, xs), rec, g, e)))))

# either way
def shown_some(
  src: Maybe<&2, String>,
  +id: String,
  +xs: List<&2, R.Record>,
  +rec: R.Record,
  e: {end(Laws.having(id, xs)) == Some{rec} : Maybe<&2, R.Record>}
) -> {F.either(R.Record, I.Ids.sure(src, Some{rec}), L.Live.meant(src, id, Laws.having(id, xs)))
    == L.Live.meant(src, id, Laws.having(id, xs)) : Maybe<&2, R.Record>}:
  match src:
    case None{}:
      shown_unnamed(L.Live.gone(rec), rec, Laws.having(id, xs), {==}, e)
    case Some{+named}:
      shown_named(String.eq(S.Shard.src(rec), named), L.Live.gone(rec), named, id, xs, rec, {==}, {==}, e)

# with no last record there is none to show
def sure_none(src: Maybe<&2, String>) -> {None{} == I.Ids.sure(src, None{}) : Maybe<&2, R.Record>}:
  match src:
    case None{}:
      {==}
    case Some{_named}:
      {==}

# what is shown, m being the last record of those of xs with the id
def shown_step(
  m: Maybe<&2, R.Record>,
  +src: Maybe<&2, String>,
  +id: String,
  +asks: List<&2, I.Asked>,
  +log: List<&2, F.Batch>,
  +xs: List<&2, R.Record>,
  e: {end(Laws.having(id, xs)) == m : Maybe<&2, R.Record>},
  v: {Laws.versions(asks, id, log) == Laws.having(id, xs) : List<&2, R.Record>}
) -> {F.either(R.Record, I.Ids.sure(src, m), L.Live.meant(src, id, Laws.versions(I.Ids.again(m, asks), id, log)))
    == L.Live.meant(src, id, Laws.having(id, xs)) : Maybe<&2, R.Record>}:
  match m:
    case None{}:
      %Equal.sym(List<&2, R.Record>, Laws.having(id, xs), [], end_none(Laws.having(id, xs), e))
        : {F.either(R.Record, I.Ids.sure(src, None{}), L.Live.meant(src, id, [])) == L.Live.meant(src, id, _)
          : Maybe<&2, R.Record>}
      %sure_none(src)
        : {F.either(R.Record, _, L.Live.meant(src, id, [])) == L.Live.meant(src, id, []) : Maybe<&2, R.Record>}
      {==}
    case Some{+rec}:
      %Equal.sym(List<&2, R.Record>, Laws.versions(asks, id, log), Laws.having(id, xs), v)
        : {F.either(R.Record, I.Ids.sure(src, Some{rec}), L.Live.meant(src, id, _))
          == L.Live.meant(src, id, Laws.having(id, xs)) : Maybe<&2, R.Record>}
      shown_some(src, id, xs, rec, e)

# a proof said twice, to be used twice
def Twice(T: Type) -> Type:
  Pair(T, T)

# the batches up to the mark are noted, said twice
def marked_two(
  bs: List<&2, F.Batch>,
  +covered: U32,
  +nums: List<&2, U32>,
  h: F.marked(bs, covered, nums)
) -> Twice(F.marked(bs, covered, nums)):
  match bs:
    case Nil{}:
      (Unit{}, Unit{})
    case Con{F.Batch{+num, _ls}, +rest}:
      match h:
        case (+m, ms):
          P1.two({Bool.or(U32.is_gt(num, covered), F.among(num, nums)) == True{} : Bool}, F.marked(rest, covered, nums),
            (m, m), marked_two(rest, covered, nums, ms))

# the last record found in the batches asked is the last of those with the id
def asked_end(
  +id: String,
  +top: Nat,
  +covered: U32,
  +news: List<&2, U32>,
  +olds: List<&2, U32>,
  +log: List<&2, F.Batch>,
  hn: Twice(F.numbered(log, log)),
  hb: F.begun_all(log),
  ht: D1.counted(log, top),
  hm: F.marked(log, covered, List.append(&2, U32, news, olds))
) -> {end(Laws.having(id, F.flat(log)))
    == D1.asked(I.Ids.asks(top, covered, P2.known(I.Ids.key(id), news, olds, log)), id, log) : Maybe<&2, R.Record>}:
  match hn:
    case (n1, n2):
      %raw_end(id, F.flat(log))
        : {_ == D1.asked(I.Ids.asks(top, covered, P2.known(I.Ids.key(id), news, olds, log)), id, log)
          : Maybe<&2, R.Record>}
      %last_marked(id, covered, news, olds, log, log, n1, hb, hm)
        : {_ == D1.asked(I.Ids.asks(top, covered, P2.known(I.Ids.key(id), news, olds, log)), id, log)
          : Maybe<&2, R.Record>}
      Equal.sym(Maybe<&2, R.Record>,
        D1.asked(I.Ids.asks(top, covered, P2.known(I.Ids.key(id), news, olds, log)), id, log),
        P1.last(id, covered, P2.known(I.Ids.key(id), news, olds, log), log),
        P1.asked_last(id, top, covered, P2.known(I.Ids.key(id), news, olds, log), log, log, n2, ht))

def finds(
  +id: String,
  +top: Nat,
  +covered: U32,
  +news: List<&2, U32>,
  +olds: List<&2, U32>,
  +log: List<&2, F.Batch>,
  hn: Twice(F.numbered(log, log)),
  hb: F.begun_all(log),
  ht: Twice(D1.counted(log, top)),
  hm: Twice(F.marked(log, covered, List.append(&2, U32, news, olds)))
) -> {Laws.held(I.Ids.asks(top, covered, P2.known(I.Ids.key(id), news, olds, log)), id, log)
    == L.Live.meant(L.Live.source(id), id, Laws.having(id, F.flat(log))) : Maybe<&2, R.Record>}:
  match hn:
    case (n1, n2):
      match ht:
        case (t1, t2):
          match hm:
            case (m1, m2):
              shown_step(D1.asked(I.Ids.asks(top, covered, P2.known(I.Ids.key(id), news, olds, log)), id, log),
                L.Live.source(id), id, I.Ids.asks(top, covered, P2.known(I.Ids.key(id), news, olds, log)), log,
                F.flat(log),
                asked_end(id, top, covered, news, olds, log, P1.numbered_two(log, log, n1), hb, t1, m1),
                versions_all(id, top, covered, news, olds, log, log, n2, t2, m2))

def Laws.finds_what_is_held(id, top, covered, news, olds, log, hn, hb, ht, hm):
  finds(id, top, covered, news, olds, log, P1.numbered_two(log, log, hn), hb, P1.counted_two(log, top, ht),
    marked_two(log, covered, List.append(&2, U32, news, olds), hm))

# --- what comes before ---

# the records before those that give one
def before_wins(
  hs: List<&2, R.Record>,
  +ys: List<&2, R.Record>,
  +rec: R.Record,
  +e: {L.Live.anywhere(ys) == Some{rec} : Maybe<&2, R.Record>}
) -> {L.Live.anywhere(List.append(&2, R.Record, hs, ys)) == Some{rec} : Maybe<&2, R.Record>}:
  match hs:
    case Nil{}:
      e
    case Con{+x, +rest}:
      %Equal.sym(Maybe<&2, R.Record>, L.Live.anywhere(List.append(&2, R.Record, rest, ys)), Some{rec},
        before_wins(rest, ys, rec, e))
        : {L.Live.anywhere.or(_, Bool.or(L.Live.gone(x),
            L.Live.sourced(S.Shard.src(x), List.append(&2, R.Record, rest, ys))), x) == Some{rec} : Maybe<&2, R.Record>}
      {==}

def Laws.later_wins(id, xs, ys, rec, e):
  %Equal.sym(List<&2, R.Record>, Laws.having(id, List.append(&2, R.Record, xs, ys)),
    List.append(&2, R.Record, Laws.having(id, xs), Laws.having(id, ys)), having_app(id, xs, ys))
    : {L.Live.anywhere(_) == Some{rec} : Maybe<&2, R.Record>}
  before_wins(Laws.having(id, xs), Laws.having(id, ys), rec, e)

def Laws.removed_example(_u):
  {==}
