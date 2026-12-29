# proofs of laws/ReshardHoldsAnIdOnce.bend
import Base
import ../src/record.bend as R
import ../src/shard.bend as S
import ../src/live.bend as L
import ../src/seen.bend as Sn
import ../laws/ReshardHoldsAnIdOnce.bend as Laws
import ../laws/SourceShardsHoldCurrentRecords.bend as SH
import ../laws/defs/CurrentRecords.bend as D1
import ../laws/defs/Specification.bend as D2
import ./ShardsGiveBackRecords.bend as GB
import ./ChangedRecordKeepsItsPlace.bend as CK
import ./QuestionsRunWhileIngestWrites.bend as Q
import ./ShowReadsOneSource.bend as SO
import ./SourceShardsHoldCurrentRecords.bend as P1
import ./lemmas/BoolFacts.bend as M1
import ./lemmas/CurrentFacts.bend as M2
import ./lemmas/PackingSteps.bend as M3
import ./lemmas/RecordsById.bend as BI
import ./lemmas/TextOrder.bend as M4

# --- the numbers seen ---

# num ahead of others or not
def ahead(there: Bool, num: Sn.Num, rest: List<&2, Sn.Num>) -> List<&2, Sn.Num>:
  match there:
    case True{}:
      num <> rest
    case False{}:
      rest

# a number put among the others is among those whose bits its own meet, ahead
# of them, and no others have changed
def puts(deep: Nat, g: U32, h: U32, num: Sn.Num, seen: Sn.Seen) -> Data:
  {Sn.Seen.near(deep, h, Sn.Seen.put(deep, g, num, seen))
    == ahead(BI.meet(deep, g, h), num, Sn.Seen.near(deep, h, seen)) : List<&2, Sn.Num>}

# the numbers for the bit b and then the bits h, after one was put where the
# bit a and then the bits g lead
def near_step(
  a: Bool,
  b: Bool,
  -n: Nat,
  -g: U32,
  -h: U32,
  -k: Sn.Num,
  -t: Sn.Seen,
  ih: puts(n, g, h, k, Sn.Seen.part(t, a))
) -> {Sn.Seen.near(n, h,
    Sn.Seen.part(Sn.Seen.join(a, Sn.Seen.put(n, g, k, Sn.Seen.part(t, a)), Sn.Seen.part(t, Bool.not(a))), b))
  == ahead(Bool.and(BI.same(a, b), BI.meet(n, g, h)), k, Sn.Seen.near(n, h, Sn.Seen.part(t, b)))
  : List<&2, Sn.Num>}:
  match a b:
    case True{} True{}:
      ih
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      ih

# puts holds of all numbers
law near_put:
  for deep: Nat
  for +g: U32
  for +h: U32
  for +num: Sn.Num
  for +seen: Sn.Seen
  puts(deep, g, h, num, seen)

def near_put(deep, g, h, num, seen):
  match deep:
    case 0n:
      {==}
    case 1n++less:
      near_step(L.Live.odd(g), L.Live.odd(h), less, U32.shr(g), U32.shr(h), num, seen,
        near_put(less, U32.shr(g), U32.shr(h), num, Sn.Seen.part(seen, L.Live.odd(g))))

# numbers are the same as themselves
def is_same(num: Sn.Num) -> {Sn.Seen.is(num, num) == True{} : Bool}:
  match num:
    case Sn.Num{+key, +more}:
      %Equal.sym(Bool, U32.is_eq(key, key), True{}, Q.u32_refl(key))
        : {Bool.and(_, U32.is_eq(more, more)) == True{} : Bool}
      Q.u32_refl(more)

# numbers that were added were seen
def seen_same(+k: Sn.Num, +seen: Sn.Seen) -> {Sn.Seen.has(k, Sn.Seen.add(k, seen)) == True{} : Bool}:
  +g = Sn.Seen.bits(k)
  %Equal.sym(List<&2, Sn.Num>, Sn.Seen.near(16n, g, Sn.Seen.put(16n, g, k, seen)),
    ahead(BI.meet(16n, g, g), k, Sn.Seen.near(16n, g, seen)), near_put(16n, g, g, k, seen))
    : {Sn.Seen.among(k, _) == True{} : Bool}
  %Equal.sym(Bool, BI.meet(16n, g, g), True{}, BI.meet_refl(16n, g))
    : {Sn.Seen.among(k, ahead(_, k, Sn.Seen.near(16n, g, seen))) == True{} : Bool}
  %Equal.sym(Bool, Sn.Seen.is(k, k), True{}, is_same(k))
    : {Bool.or(_, Sn.Seen.among(k, Sn.Seen.near(16n, g, seen))) == True{} : Bool}
  {==}

# one not there with a number ahead or not is not there without
def miss_step(
  there: Bool,
  +j: Sn.Num,
  k: Sn.Num,
  -rest: List<&2, Sn.Num>,
  e: {Sn.Seen.among(j, ahead(there, k, rest)) == False{} : Bool}
) -> {Sn.Seen.among(j, rest) == False{} : Bool}:
  match there:
    case True{}:
      M2.or_fr(Sn.Seen.is(k, j), Sn.Seen.among(j, rest), e)
    case False{}:
      e

# what was not seen once a number was added was not before
def seen_miss(
  +j: Sn.Num,
  +k: Sn.Num,
  +seen: Sn.Seen,
  e: {Sn.Seen.has(j, Sn.Seen.add(k, seen)) == False{} : Bool}
) -> {Sn.Seen.has(j, seen) == False{} : Bool}:
  miss_step(BI.meet(16n, Sn.Seen.bits(k), Sn.Seen.bits(j)), j, k, Sn.Seen.near(16n, Sn.Seen.bits(j), seen),
    (%near_put(16n, Sn.Seen.bits(k), Sn.Seen.bits(j), k, seen) : {Sn.Seen.among(j, _) == False{} : Bool}
      e))

# nor before records were added
law recs_miss:
  for +j: Sn.Num
  for recs: List<&2, R.Record>
  for +from: Sn.Num
  for +seen: Sn.Seen
  for e: {Sn.Seen.has(j, Sn.Seen.recs(recs, from, seen)) == False{} : Bool}
  {Sn.Seen.has(j, seen) == False{} : Bool}

def recs_miss(j, recs, from, seen, e):
  match recs:
    case Nil{}:
      e
    case Con{+x, rest}:
      seen_miss(j, Sn.Seen.num(from, x), seen, recs_miss(j, rest, from, Sn.Seen.add(Sn.Seen.num(from, x), seen), e))

# nor before a batch was
law parts_miss:
  for +j: Sn.Num
  for ps: List<&2, S.Part>
  for +seen: Sn.Seen
  for e: {Sn.Seen.has(j, Sn.Seen.parts(ps, seen)) == False{} : Bool}
  {Sn.Seen.has(j, seen) == False{} : Bool}

def parts_miss(j, ps, seen, e):
  match ps:
    case Nil{}:
      e
    case Con{S.Part{+src, +recs}, rest}:
      recs_miss(j, recs, Sn.Seen.source(src), seen,
        parts_miss(j, rest, Sn.Seen.recs(recs, Sn.Seen.source(src), seen), e))

# --- a record not seen is none of a source's ---

# the number of a source's record with the id
def num(from: Sn.Num, id: String) -> Sn.Num:
  Sn.Seen.text(from, id)

# a record whose number is another's than j does not have j's id
def other_id(
  c: Bool,
  +i: String,
  +x: R.Record,
  +from: Sn.Num,
  +seen: Sn.Seen,
  ec: {String.eq(L.Live.id(x), i) == c : Bool},
  e: {Sn.Seen.has(num(from, i), Sn.Seen.add(Sn.Seen.num(from, x), seen)) == False{} : Bool}
) -> {c == False{} : Bool}:
  match c:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool},
        M1.clash(Equal.trans(Bool, False{}, Sn.Seen.has(num(from, i), Sn.Seen.add(Sn.Seen.num(from, x), seen)),
          True{},
          Equal.sym(Bool, Sn.Seen.has(num(from, i), Sn.Seen.add(Sn.Seen.num(from, x), seen)), False{}, e),
          (%M4.eq_true(L.Live.id(x), i, ec)
            : {Sn.Seen.has(num(from, _), Sn.Seen.add(Sn.Seen.num(from, x), seen)) == True{} : Bool}
            seen_same(Sn.Seen.num(from, x), seen)))))

# an id whose number was not seen after records were is none of theirs
law recs_lack:
  for +i: String
  for recs: List<&2, R.Record>
  for +from: Sn.Num
  for +seen: Sn.Seen
  for +e: {Sn.Seen.has(num(from, i), Sn.Seen.recs(recs, from, seen)) == False{} : Bool}
  {L.Live.has(i, recs) == False{} : Bool}

def recs_lack(i, recs, from, seen, e):
  match recs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %Equal.sym(Bool, String.eq(L.Live.id(x), i), False{},
        other_id(String.eq(L.Live.id(x), i), i, x, from, seen, {==},
          recs_miss(num(from, i), rest, from, Sn.Seen.add(Sn.Seen.num(from, x), seen), e)))
        : {Bool.or(_, L.Live.has(i, rest)) == False{} : Bool}
      recs_lack(i, rest, from, Sn.Seen.add(Sn.Seen.num(from, x), seen), e)

# two false ones make a false or
def or_ff(
  a: Bool,
  -b: Bool,
  ea: {a == False{} : Bool},
  eb: {b == False{} : Bool}
) -> {Bool.or(a, b) == False{} : Bool}:
  match a:
    case False{}:
      eb
    case True{}:
      ea

# an id none of two lists has, none of both has
def app_lack(
  +i: String,
  +a: List<&2, R.Record>,
  +b: List<&2, R.Record>,
  ea: {L.Live.has(i, a) == False{} : Bool},
  eb: {L.Live.has(i, b) == False{} : Bool}
) -> {L.Live.has(i, List.append(&2, R.Record, a, b)) == False{} : Bool}:
  %Equal.sym(Bool, L.Live.has(i, List.append(&2, R.Record, a, b)), Bool.or(L.Live.has(i, a), L.Live.has(i, b)),
    M2.has_app(i, a, b)) : {_ == False{} : Bool}
  or_ff(L.Live.has(i, a), L.Live.has(i, b), ea, eb)

# the records of one part of a batch ahead of those of the others, when it is
# the source's
def part_step(
  c: Bool,
  +i: String,
  +src: String,
  +g: String,
  +recs: List<&2, R.Record>,
  +more: List<&2, R.Record>,
  +seen: Sn.Seen,
  ec: {String.eq(g, src) == c : Bool},
  e: {Sn.Seen.has(num(Sn.Seen.source(src), i), Sn.Seen.recs(recs, Sn.Seen.source(g), seen)) == False{} : Bool},
  em: {L.Live.has(i, more) == False{} : Bool}
) -> {L.Live.has(i, S.Shard.part.if(c, recs, more)) == False{} : Bool}:
  match c:
    case False{}:
      em
    case True{}:
      app_lack(i, recs, more,
        recs_lack(i, recs, Sn.Seen.source(src), seen,
          (%M4.eq_true(g, src, ec)
            : {Sn.Seen.has(num(Sn.Seen.source(src), i), Sn.Seen.recs(recs, Sn.Seen.source(_), seen)) == False{} : Bool}
            e)), em)

# an id whose number was not seen after a batch was is none of the source's
# records of it
law part_lack:
  for +i: String
  for +src: String
  for ps: List<&2, S.Part>
  for +seen: Sn.Seen
  for +e: {Sn.Seen.has(num(Sn.Seen.source(src), i), Sn.Seen.parts(ps, seen)) == False{} : Bool}
  {L.Live.has(i, S.Shard.part(src, ps)) == False{} : Bool}

def part_lack(i, src, ps, seen, e):
  match ps:
    case Nil{}:
      {==}
    case Con{S.Part{+g, +recs}, +rest}:
      part_step(String.eq(g, src), i, src, g, recs, S.Shard.part(src, rest), seen, {==},
        parts_miss(num(Sn.Seen.source(src), i), rest, Sn.Seen.recs(recs, Sn.Seen.source(g), seen), e),
        part_lack(i, src, rest, Sn.Seen.recs(recs, Sn.Seen.source(g), seen), e))

# --- the log so far ---

# the batches of a log seen
def many(log: List<&2, List<&2, S.Part>>, seen: Sn.Seen) -> Sn.Seen:
  match log:
    case Nil{}:
      seen
    case Con{ps, rest}:
      many(rest, Sn.Seen.parts(ps, seen))

# a source's current records after a log's batches
def held(+src: String, log: List<&2, List<&2, S.Part>>) -> List<&2, R.Record>:
  D1.after(Laws.mine(src, log), [])

# what was not seen after a log was not before
law many_miss:
  for +j: Sn.Num
  for log: List<&2, List<&2, S.Part>>
  for +seen: Sn.Seen
  for e: {Sn.Seen.has(j, many(log, seen)) == False{} : Bool}
  {Sn.Seen.has(j, seen) == False{} : Bool}

def many_miss(j, log, seen, e):
  match log:
    case Nil{}:
      e
    case Con{+ps, rest}:
      parts_miss(j, ps, seen, many_miss(j, rest, Sn.Seen.parts(ps, seen), e))

# an id a source's records and a batch lack, those after the batch lack
def next_lack(
  +i: String,
  +m: List<&2, R.Record>,
  +ys: List<&2, R.Record>,
  em: {L.Live.has(i, m) == False{} : Bool},
  ey: {L.Live.has(i, ys) == False{} : Bool}
) -> {L.Live.has(i, L.Live.next(m, ys)) == False{} : Bool}:
  app_lack(i, L.Live.kept(m, ys), L.Live.added(m, L.Live.of(ys)), CK.has_kept(i, m, ys, em),
    CK.has_added(i, m, L.Live.of(ys), M2.has_live(i, ys, ey)))

# an id whose number was not seen in a log is none of the source's records
law after_lack:
  for +i: String
  for +src: String
  for log: List<&2, List<&2, S.Part>>
  for +seen: Sn.Seen
  for +m: List<&2, R.Record>
  for em: {L.Live.has(i, m) == False{} : Bool}
  for +e: {Sn.Seen.has(num(Sn.Seen.source(src), i), many(log, seen)) == False{} : Bool}
  {L.Live.has(i, D1.after(Laws.mine(src, log), m)) == False{} : Bool}

def after_lack(i, src, log, seen, m, em, e):
  match log:
    case Nil{}:
      em
    case Con{+ps, +rest}:
      after_lack(i, src, rest, Sn.Seen.parts(ps, seen), L.Live.next(m, S.Shard.part(src, ps)),
        next_lack(i, m, S.Shard.part(src, ps), em,
          part_lack(i, src, ps, seen, many_miss(num(Sn.Seen.source(src), i), rest, Sn.Seen.parts(ps, seen), e))), e)

# one more batch of a log is seen last
law many_last:
  for log: List<&2, List<&2, S.Part>>
  for +ps: List<&2, S.Part>
  for +seen: Sn.Seen
  {many(List.append(&2, List<&2, S.Part>, log, [ps]), seen) == Sn.Seen.parts(ps, many(log, seen)) : Sn.Seen}

def many_last(log, ps, seen):
  match log:
    case Nil{}:
      {==}
    case Con{+one, rest}:
      many_last(rest, ps, Sn.Seen.parts(one, seen))

# and comes last in the source's records
law after_last:
  for +src: String
  for log: List<&2, List<&2, S.Part>>
  for +ps: List<&2, S.Part>
  for +m: List<&2, R.Record>
  {D1.after(Laws.mine(src, List.append(&2, List<&2, S.Part>, log, [ps])), m)
    == L.Live.next(D1.after(Laws.mine(src, log), m), S.Shard.part(src, ps)) : List<&2, R.Record>}

def after_last(src, log, ps, m):
  match log:
    case Nil{}:
      {==}
    case Con{+one, rest}:
      after_last(src, rest, ps, L.Live.next(m, S.Shard.part(src, one)))

# --- a batch none of whose numbers was there ---

# whether none of the records' numbers was seen
def new_all(recs: List<&2, R.Record>, +from: Sn.Num, +seen: Sn.Seen) -> Bool:
  match recs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      Bool.and(Bool.not(Sn.Seen.has(Sn.Seen.num(from, x), seen)), new_all(rest, from, seen))

# two true ones make a true and
def and_tt(
  a: Bool,
  -b: Bool,
  ea: {a == True{} : Bool},
  eb: {b == True{} : Bool}
) -> {Bool.and(a, b) == True{} : Bool}:
  match a:
    case True{}:
      eb
    case False{}:
      ea

# not of false
def not_f(a: Bool, e: {a == False{} : Bool}) -> {Bool.not(a) == True{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      Equal.sym(Bool, True{}, False{}, e)

# records whose numbers were not seen once one was added were not before
law new_less:
  for recs: List<&2, R.Record>
  for +from: Sn.Num
  for +k: Sn.Num
  for +seen: Sn.Seen
  for +e: {new_all(recs, from, Sn.Seen.add(k, seen)) == True{} : Bool}
  {new_all(recs, from, seen) == True{} : Bool}

def new_less(recs, from, k, seen, e):
  match recs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +j = Sn.Seen.num(from, x)
      +now = Sn.Seen.add(k, seen)
      and_tt(Bool.not(Sn.Seen.has(j, seen)), new_all(rest, from, seen),
        not_f(Sn.Seen.has(j, seen),
          seen_miss(j, k, seen, M2.not_t(Sn.Seen.has(j, now),
            M1.and_l(Bool.not(Sn.Seen.has(j, now)), new_all(rest, from, now), e)))),
        new_less(rest, from, k, seen, M1.and_r(Bool.not(Sn.Seen.has(j, now)), new_all(rest, from, now), e)))

# a source that is not packed again has a batch none of whose numbers was seen
law again_new:
  for recs: List<&2, R.Record>
  for +from: Sn.Num
  for +seen: Sn.Seen
  for +e: {Sn.Seen.again(recs, from, seen) == False{} : Bool}
  {new_all(recs, from, seen) == True{} : Bool}

def again_new(recs, from, seen, e):
  match recs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +j = Sn.Seen.num(from, x)
      +more = Sn.Seen.again(rest, from, Sn.Seen.add(j, seen))
      and_tt(Bool.not(Sn.Seen.has(j, seen)), new_all(rest, from, seen),
        not_f(Sn.Seen.has(j, seen), M2.or_fl(Sn.Seen.has(j, seen), more, e)),
        new_less(rest, from, j, seen,
          again_new(rest, from, Sn.Seen.add(j, seen), M2.or_fr(Sn.Seen.has(j, seen), more, e))))

# an id whose number was just added is not that of a record whose was not
def other_new(
  c: Bool,
  +i: String,
  +x: R.Record,
  +from: Sn.Num,
  +seen: Sn.Seen,
  ec: {String.eq(i, L.Live.id(x)) == c : Bool},
  e: {Sn.Seen.has(Sn.Seen.num(from, x), Sn.Seen.add(num(from, i), seen)) == False{} : Bool}
) -> {c == False{} : Bool}:
  match c:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool},
        M1.clash(Equal.trans(Bool, False{}, Sn.Seen.has(Sn.Seen.num(from, x), Sn.Seen.add(num(from, i), seen)),
          True{},
          Equal.sym(Bool, Sn.Seen.has(Sn.Seen.num(from, x), Sn.Seen.add(num(from, i), seen)), False{}, e),
          (%M4.eq_true(i, L.Live.id(x), ec)
            : {Sn.Seen.has(num(from, _), Sn.Seen.add(num(from, i), seen)) == True{} : Bool}
            seen_same(num(from, i), seen)))))

# such records lack an id whose number was just added
law new_lack:
  for +i: String
  for recs: List<&2, R.Record>
  for +from: Sn.Num
  for +seen: Sn.Seen
  for +e: {new_all(recs, from, Sn.Seen.add(num(from, i), seen)) == True{} : Bool}
  {L.Live.has(i, recs) == False{} : Bool}

def new_lack(i, recs, from, seen, e):
  match recs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +now = Sn.Seen.add(num(from, i), seen)
      +there = Bool.not(Sn.Seen.has(Sn.Seen.num(from, x), now))
      %Equal.sym(Bool, String.eq(L.Live.id(x), i), False{},
        M2.eq_sym_false(L.Live.id(x), i,
          other_new(String.eq(i, L.Live.id(x)), i, x, from, seen, {==},
            M2.not_t(Sn.Seen.has(Sn.Seen.num(from, x), now), M1.and_l(there, new_all(rest, from, now), e)))))
        : {Bool.or(_, L.Live.has(i, rest)) == False{} : Bool}
      new_lack(i, rest, from, seen, M1.and_r(there, new_all(rest, from, now), e))

# a record kept when no later one has its id and it is no removal
def put_kept(
  later: Bool,
  gone: Bool,
  +x: R.Record,
  +rest: List<&2, R.Record>,
  el: {later == False{} : Bool},
  eg: {gone == False{} : Bool}
) -> {L.Live.put(later, gone, x, rest) == x <> rest : List<&2, R.Record>}:
  match later gone:
    case False{} False{}:
      {==}
    case True{} _:
      Empty.absurd({rest == x <> rest : List<&2, R.Record>}, M1.clash(Equal.sym(Bool, True{}, False{}, el)))
    case False{} True{}:
      Empty.absurd({rest == x <> rest : List<&2, R.Record>}, M1.clash(Equal.sym(Bool, True{}, False{}, eg)))

# records none of which comes twice or is a removal are their own current ones
law again_own:
  for ys: List<&2, R.Record>
  for +from: Sn.Num
  for +seen: Sn.Seen
  for +e: {Sn.Seen.again(ys, from, seen) == False{} : Bool}
  for +mk: {L.Live.marked(ys) == False{} : Bool}
  {L.Live.of(ys) == ys : List<&2, R.Record>}

def again_own(ys, from, seen, e, mk):
  match ys:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +j = Sn.Seen.num(from, x)
      +ea = M2.or_fr(Sn.Seen.has(j, seen), Sn.Seen.again(rest, from, Sn.Seen.add(j, seen)), e)
      %Equal.sym(List<&2, R.Record>, L.Live.of(rest), rest,
        again_own(rest, from, Sn.Seen.add(j, seen), ea, M2.or_fr(L.Live.gone(x), L.Live.marked(rest), mk)))
        : {L.Live.put(L.Live.has(L.Live.id(x), rest), L.Live.gone(x), x, _) == x <> rest : List<&2, R.Record>}
      put_kept(L.Live.has(L.Live.id(x), rest), L.Live.gone(x), x, rest,
        new_lack(L.Live.id(x), rest, from, seen, again_new(rest, from, Sn.Seen.add(j, seen), ea)),
        M2.or_fl(L.Live.gone(x), L.Live.marked(rest), mk))

# no batch at all names an id of theirs
law fresh_none:
  for m: List<&2, R.Record>
  {D1.fresh(m, []) == True{} : Bool}

def fresh_none(m):
  match m:
    case Nil{}:
      {==}
    case Con{_x, rest}:
      fresh_none(rest)

# nor does one with a record more whose id they lack
law fresh_more:
  for m: List<&2, R.Record>
  for +y: R.Record
  for +ys: List<&2, R.Record>
  for +e: {L.Live.has(L.Live.id(y), m) == False{} : Bool}
  for +f: {D1.fresh(m, ys) == True{} : Bool}
  {D1.fresh(m, y <> ys) == True{} : Bool}

def fresh_more(m, y, ys, e, f):
  match m:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +old = Bool.not(L.Live.has(L.Live.id(x), ys))
      and_tt(Bool.not(Bool.or(String.eq(L.Live.id(y), L.Live.id(x)), L.Live.has(L.Live.id(x), ys))),
        D1.fresh(rest, y <> ys),
        not_f(Bool.or(String.eq(L.Live.id(y), L.Live.id(x)), L.Live.has(L.Live.id(x), ys)),
          or_ff(String.eq(L.Live.id(y), L.Live.id(x)), L.Live.has(L.Live.id(x), ys),
            M2.eq_sym_false(L.Live.id(y), L.Live.id(x),
              M2.or_fl(String.eq(L.Live.id(x), L.Live.id(y)), L.Live.has(L.Live.id(y), rest), e)),
            M2.not_t(L.Live.has(L.Live.id(x), ys), M1.and_l(old, D1.fresh(rest, ys), f)))),
        fresh_more(rest, y, ys, M2.or_fr(String.eq(L.Live.id(x), L.Live.id(y)), L.Live.has(L.Live.id(y), rest), e),
          M1.and_r(old, D1.fresh(rest, ys), f)))

# a batch none of whose numbers a log had names no id of the source's records
law fresh_new:
  for ys: List<&2, R.Record>
  for +src: String
  for +log: List<&2, List<&2, S.Part>>
  for +e: {new_all(ys, Sn.Seen.source(src), many(log, Sn.Seen.none())) == True{} : Bool}
  {D1.fresh(held(src, log), ys) == True{} : Bool}

def fresh_new(ys, src, log, e):
  match ys:
    case Nil{}:
      fresh_none(held(src, log))
    case Con{+y, +rest}:
      +from = Sn.Seen.source(src)
      +seen = many(log, Sn.Seen.none())
      +there = Sn.Seen.has(Sn.Seen.num(from, y), seen)
      fresh_more(held(src, log), y, rest,
        after_lack(L.Live.id(y), src, log, Sn.Seen.none(), [], {==},
          M2.not_t(there, M1.and_l(Bool.not(there), new_all(rest, from, seen), e))),
        fresh_new(rest, src, log, M1.and_r(Bool.not(there), new_all(rest, from, seen), e)))

# --- the shards ---

# the shards after a batch are those of the source's records after it
def put_step(
  again: Bool,
  +cap: U32,
  +src: String,
  +log: List<&2, List<&2, S.Part>>,
  +ys: List<&2, R.Record>,
  +ea: {Sn.Seen.redo(Some{many(log, Sn.Seen.none())}, src, ys) == again : Bool},
  hc: D2.counted(held(src, log)),
  hf: D1.filled(held(src, log))
) -> {Laws.put(again, cap, S.Shard.pack(cap, 1, held(src, log)), ys)
    == S.Shard.pack(cap, 1, L.Live.next(held(src, log), ys)) : List<&2, S.Shard>}:
  match again:
    case True{}:
      SH.repack_live(cap, held(src, log), ys, hc, hf, SO.after_distinct(Laws.mine(src, log), [], {==}))
    case False{}:
      +m = held(src, log)
      +seen = many(log, Sn.Seen.none())
      +old = Sn.Seen.again(ys, Sn.Seen.source(src), seen)
      +en = M2.or_fr(L.Live.marked(ys), old, ea)
      Equal.sym(List<&2, S.Shard>, S.Shard.pack(cap, 1, L.Live.next(m, ys)),
        Laws.put(False{}, cap, S.Shard.pack(cap, 1, m), ys),
        SH.extend_live(cap, 1, m, ys, hc,
          again_own(ys, Sn.Seen.source(src), seen, en, M2.or_fl(L.Live.marked(ys), old, ea)),
          fresh_new(ys, src, log, again_new(ys, Sn.Seen.source(src), seen, en))))

# the shards after the rest of a log, once those after the batches before are
# those of the source's records
law packed_on:
  for log: List<&2, List<&2, S.Part>>
  for +cap: U32
  for +src: String
  for +old: List<&2, List<&2, S.Part>>
  for +hm: P1.counted_d(held(src, old))
  for +hn: P1.filled_d(held(src, old))
  for hc: D1.counted_all(Laws.mine(src, log))
  for hf: D1.filled_all(Laws.mine(src, log))
  {Laws.packed(log, cap, src, many(old, Sn.Seen.none()), S.Shard.pack(cap, 1, held(src, old)))
    == S.Shard.pack(cap, 1, D1.after(Laws.mine(src, log), held(src, old))) : List<&2, S.Shard>}

def packed_on(log, cap, src, old, hm, hn, hc, hf):
  match log:
    case Nil{}:
      {==}
    case Con{+ps, +rest}:
      match hc:
        case (cb, cr):
          match hf:
            case (fb, fr):
              +ys = S.Shard.part(src, ps)
              +m = held(src, old)
              +seen = many(old, Sn.Seen.none())
              +on = List.append(&2, List<&2, S.Part>, old, [ps])
              +last = Equal.sym(List<&2, R.Record>, held(src, on), L.Live.next(m, ys), after_last(src, old, ps, []))
              %Equal.sym(List<&2, S.Shard>,
                Laws.put(Sn.Seen.redo(Some{seen}, src, ys), cap, S.Shard.pack(cap, 1, m), ys),
                S.Shard.pack(cap, 1, L.Live.next(m, ys)),
                put_step(Sn.Seen.redo(Some{seen}, src, ys), cap, src, old, ys, {==}, P1.counted_once(m, hm),
                  P1.filled_once(m, hn)))
                : {Laws.packed(rest, cap, src, Sn.Seen.parts(ps, seen), _)
                  == S.Shard.pack(cap, 1, D1.after(Laws.mine(src, rest), L.Live.next(m, ys))) : List<&2, S.Shard>}
              %many_last(old, ps, Sn.Seen.none())
                : {Laws.packed(rest, cap, src, _, S.Shard.pack(cap, 1, L.Live.next(m, ys)))
                  == S.Shard.pack(cap, 1, D1.after(Laws.mine(src, rest), L.Live.next(m, ys))) : List<&2, S.Shard>}
              %after_last(src, old, ps, [])
                : {Laws.packed(rest, cap, src, many(on, Sn.Seen.none()), S.Shard.pack(cap, 1, _))
                  == S.Shard.pack(cap, 1, D1.after(Laws.mine(src, rest), _)) : List<&2, S.Shard>}
              packed_on(rest, cap, src, on,
                (%last : P1.counted_d(_)
                  P1.counted_many(L.Live.next(m, ys), SH.next_counted(m, ys, P1.counted_once(m, hm), cb))),
                (%last : P1.filled_d(_)
                  P1.filled_many(L.Live.next(m, ys), SH.next_filled(m, ys, P1.filled_once(m, hn), fb))), cr, fr)

def Laws.any_log_packs_right(cap, src, log, hc, hf):
  packed_on(log, cap, src, [], Unit{}, Unit{}, hc, hf)

def Laws.an_id_once(src, log):
  SO.after_distinct(Laws.mine(src, log), [], {==})

def Laws.unknown_goes_by_removals(_src, _recs):
  {==}
