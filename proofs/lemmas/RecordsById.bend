# the few records of a tree an id leads to answer for all of them
import Base
import ../../src/record.bend as R
import ../../src/live.bend as L
import ./TextOrder.bend as M1
import ./BoolFacts.bend as M2
import ./CurrentFacts.bend as M3
import ./PackingSteps.bend as M4

# whether two bits are the same
def same(a: Bool, b: Bool) -> Bool:
  match a b:
    case True{} True{}:
      True{}
    case False{} False{}:
      True{}
    case _ _:
      False{}

# whether two numbers have as many of their last bits the same
def meet(deep: Nat, +g: U32, +h: U32) -> Bool:
  match deep:
    case 0n:
      True{}
    case 1n+less:
      Bool.and(same(L.Live.odd(g), L.Live.odd(h)), meet(less, U32.shr(g), U32.shr(h)))

# rec ahead of rest when it is there
def ahead(there: Bool, rec: R.Record, rest: List<&2, R.Record>) -> List<&2, R.Record>:
  match there:
    case True{}:
      rec <> rest
    case False{}:
      rest

# a bit is the same as itself
def same_refl(a: Bool) -> {same(a, a) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# a number has its bits the same as itself
def meet_refl(deep: Nat, +g: U32) -> {meet(deep, g, g) == True{} : Bool}:
  match deep:
    case 0n:
      {==}
    case 1n++less:
      %Equal.sym(Bool, same(L.Live.odd(g), L.Live.odd(g)), True{}, same_refl(L.Live.odd(g)))
        : {Bool.and(_, meet(less, U32.shr(g), U32.shr(g))) == True{} : Bool}
      meet_refl(less, U32.shr(g))

# a record put in a tree is among those of the numbers its own meets, ahead
# of them, and no others have changed
def puts(deep: Nat, g: U32, h: U32, rec: R.Record, tree: L.Tree) -> Data:
  {L.Live.among(deep, h, L.Live.plant(deep, g, rec, tree))
    == ahead(meet(deep, g, h), rec, L.Live.among(deep, h, tree)) : List<&2, R.Record>}

# the records for the bit b and then the number h, after a record was put
# where the bit a and then the number g lead
def among_step(
  a: Bool,
  b: Bool,
  -n: Nat,
  -g: U32,
  -h: U32,
  -r: R.Record,
  -t: L.Tree,
  ih: puts(n, g, h, r, L.Live.part(t, a))
) -> {L.Live.among(n, h,
    L.Live.part(L.Live.join(a, L.Live.plant(n, g, r, L.Live.part(t, a)), L.Live.part(t, Bool.not(a))), b))
  == ahead(Bool.and(same(a, b), meet(n, g, h)), r, L.Live.among(n, h, L.Live.part(t, b)))
  : List<&2, R.Record>}:
  match a b:
    case True{} True{}:
      ih
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      ih

# LEMMA: puts holds of every tree
law among_plant:
  for deep: Nat
  for +g: U32
  for +h: U32
  for +rec: R.Record
  for +tree: L.Tree
  puts(deep, g, h, rec, tree)

def among_plant(deep, g, h, rec, tree):
  match deep:
    case 0n:
      {==}
    case 1n++less:
      among_step(L.Live.odd(g), L.Live.odd(h), less, U32.shr(g), U32.shr(h), rec, tree,
        among_plant(less, U32.shr(g), U32.shr(h), rec, L.Live.part(tree, L.Live.odd(g))))

# whether the number of a record's id meets that of the id
def leads(x: R.Record, id: String) -> Bool:
  meet(L.Live.deep(), L.Live.number(L.Live.id(x)), L.Live.number(id))

# the records near an id, one more record ahead
def near_put(
  +x: R.Record,
  +rest: List<&2, R.Record>,
  +id: String
) -> {L.Live.near(id, L.Live.tree(x <> rest)) == ahead(leads(x, id), x, L.Live.near(id, L.Live.tree(rest)))
  : List<&2, R.Record>}:
  among_plant(L.Live.deep(), L.Live.number(L.Live.id(x)), L.Live.number(id), x, L.Live.tree(rest))

# a record with the id is near it
def leads_same(
  +x: R.Record,
  +id: String,
  e: {String.eq(L.Live.id(x), id) == True{} : Bool}
) -> {leads(x, id) == True{} : Bool}:
  %M1.eq_true(L.Live.id(x), id, e)
    : {meet(L.Live.deep(), L.Live.number(L.Live.id(x)), L.Live.number(_)) == True{} : Bool}
  meet_refl(L.Live.deep(), L.Live.number(L.Live.id(x)))

# the first with the id past a record that is not near it is that of the rest
def pick_step(
  c: Bool,
  m: Bool,
  -x: R.Record,
  -id: String,
  -l: List<&2, R.Record>,
  -r: List<&2, R.Record>,
  ec: {String.eq(L.Live.id(x), id) == c : Bool},
  em: {c == True{} : Bool} -> {m == True{} : Bool},
  ih: {L.Live.pick(id, l) == L.Live.pick(id, r) : Maybe<&2, R.Record>}
) -> {L.Live.pick(id, ahead(m, x, l)) == L.Live.pick.if(c, x, L.Live.pick(id, r)) : Maybe<&2, R.Record>}:
  match c m:
    case True{} True{}:
      %Equal.sym(Bool, String.eq(L.Live.id(x), id), True{}, ec)
        : {L.Live.pick.if(_, x, L.Live.pick(id, l)) == Some{x} : Maybe<&2, R.Record>}
      {==}
    case True{} False{}:
      Empty.absurd({L.Live.pick(id, l) == Some{x} : Maybe<&2, R.Record>}, M2.clash(em({==})))
    case False{} True{}:
      %Equal.sym(Bool, String.eq(L.Live.id(x), id), False{}, ec)
        : {L.Live.pick.if(_, x, L.Live.pick(id, l)) == L.Live.pick(id, r) : Maybe<&2, R.Record>}
      ih
    case False{} False{}:
      ih

# LEMMA: the first record with the id near it is the first of all
law near_pick:
  for +id: String
  for xs: List<&2, R.Record>
  {L.Live.pick(id, L.Live.near(id, L.Live.tree(xs))) == L.Live.pick(id, xs) : Maybe<&2, R.Record>}

def near_pick(id, xs):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %Equal.sym(List<&2, R.Record>, L.Live.near(id, L.Live.tree(x <> rest)),
        ahead(leads(x, id), x, L.Live.near(id, L.Live.tree(rest))), near_put(x, rest, id))
        : {L.Live.pick(id, _) == L.Live.pick(id, x <> rest) : Maybe<&2, R.Record>}
      pick_step(String.eq(L.Live.id(x), id), leads(x, id), x, id, L.Live.near(id, L.Live.tree(rest)), rest, {==},
        e => leads_same(x, id, e), near_pick(id, rest))

# whether a record past one that is not near the id has it is as in the rest
def has_step(
  c: Bool,
  m: Bool,
  -x: R.Record,
  -id: String,
  -l: List<&2, R.Record>,
  -r: List<&2, R.Record>,
  ec: {String.eq(L.Live.id(x), id) == c : Bool},
  em: {c == True{} : Bool} -> {m == True{} : Bool},
  ih: {L.Live.has(id, l) == L.Live.has(id, r) : Bool}
) -> {L.Live.has(id, ahead(m, x, l)) == Bool.or(c, L.Live.has(id, r)) : Bool}:
  match c m:
    case True{} True{}:
      %Equal.sym(Bool, String.eq(L.Live.id(x), id), True{}, ec) : {Bool.or(_, L.Live.has(id, l)) == True{} : Bool}
      {==}
    case True{} False{}:
      Empty.absurd({L.Live.has(id, l) == True{} : Bool}, M2.clash(em({==})))
    case False{} True{}:
      %Equal.sym(Bool, String.eq(L.Live.id(x), id), False{}, ec)
        : {Bool.or(_, L.Live.has(id, l)) == L.Live.has(id, r) : Bool}
      ih
    case False{} False{}:
      ih

# LEMMA: a record near the id has it when one of all has
law near_has:
  for +id: String
  for xs: List<&2, R.Record>
  {L.Live.has(id, L.Live.near(id, L.Live.tree(xs))) == L.Live.has(id, xs) : Bool}

def near_has(id, xs):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %Equal.sym(List<&2, R.Record>, L.Live.near(id, L.Live.tree(x <> rest)),
        ahead(leads(x, id), x, L.Live.near(id, L.Live.tree(rest))), near_put(x, rest, id))
        : {L.Live.has(id, _) == L.Live.has(id, x <> rest) : Bool}
      has_step(String.eq(L.Live.id(x), id), leads(x, id), x, id, L.Live.near(id, L.Live.tree(rest)), rest, {==},
        e => leads_same(x, id, e), near_has(id, rest))

# what a find gives past a record that is not near the id is what it gives in
# the rest
def find_step(
  c: Bool,
  m: Bool,
  +x: R.Record,
  -id: String,
  -l: List<&2, R.Record>,
  -r: List<&2, R.Record>,
  ec: {String.eq(L.Live.id(x), id) == c : Bool},
  em: {c == True{} : Bool} -> {m == True{} : Bool},
  eh: {c == True{} : Bool} -> {L.Live.has(L.Live.id(x), l) == L.Live.has(L.Live.id(x), r) : Bool},
  ih: {L.Live.find(id, l) == L.Live.find(id, r) : Maybe<&2, R.Record>}
) -> {L.Live.find(id, ahead(m, x, l))
  == L.Live.found.at(c, _u => L.Live.has(L.Live.id(x), r), L.Live.gone(x), x, L.Live.find(id, r))
  : Maybe<&2, R.Record>}:
  match c m:
    case True{} True{}:
      %Equal.sym(Bool, String.eq(L.Live.id(x), id), True{}, ec)
        : {L.Live.found.at(_, _u => L.Live.has(L.Live.id(x), l), L.Live.gone(x), x, L.Live.find(id, l))
          == L.Live.found(L.Live.has(L.Live.id(x), r), L.Live.gone(x), x, L.Live.find(id, r)) : Maybe<&2, R.Record>}
      %eh({==})
        : {L.Live.found(L.Live.has(L.Live.id(x), l), L.Live.gone(x), x, L.Live.find(id, l))
          == L.Live.found(_, L.Live.gone(x), x, L.Live.find(id, r)) : Maybe<&2, R.Record>}
      Equal.cong(Maybe<&2, R.Record>, Maybe<&2, R.Record>,
        z => L.Live.found(L.Live.has(L.Live.id(x), l), L.Live.gone(x), x, z), L.Live.find(id, l), L.Live.find(id, r),
        ih)
    case True{} False{}:
      Empty.absurd({L.Live.find(id, l)
        == L.Live.found(L.Live.has(L.Live.id(x), r), L.Live.gone(x), x, L.Live.find(id, r)) : Maybe<&2, R.Record>},
        M2.clash(em({==})))
    case False{} True{}:
      %Equal.sym(Bool, String.eq(L.Live.id(x), id), False{}, ec)
        : {L.Live.found.at(_, _u => L.Live.has(L.Live.id(x), l), L.Live.gone(x), x, L.Live.find(id, l))
          == L.Live.find(id, r) : Maybe<&2, R.Record>}
      ih
    case False{} False{}:
      ih

# whether a later record has the id of one that has the asked id
def has_same(
  +x: R.Record,
  +id: String,
  +rest: List<&2, R.Record>,
  e: {String.eq(L.Live.id(x), id) == True{} : Bool}
) -> {L.Live.has(L.Live.id(x), L.Live.near(id, L.Live.tree(rest))) == L.Live.has(L.Live.id(x), rest) : Bool}:
  %M1.eq_true(L.Live.id(x), id, e)
    : {L.Live.has(L.Live.id(x), L.Live.near(_, L.Live.tree(rest))) == L.Live.has(L.Live.id(x), rest) : Bool}
  near_has(L.Live.id(x), rest)

# LEMMA: what a find gives near the id is what it gives in all
law near_find:
  for +id: String
  for xs: List<&2, R.Record>
  {L.Live.find(id, L.Live.near(id, L.Live.tree(xs))) == L.Live.find(id, xs) : Maybe<&2, R.Record>}

def near_find(id, xs):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %Equal.sym(List<&2, R.Record>, L.Live.near(id, L.Live.tree(x <> rest)),
        ahead(leads(x, id), x, L.Live.near(id, L.Live.tree(rest))), near_put(x, rest, id))
        : {L.Live.find(id, _) == L.Live.find(id, x <> rest) : Maybe<&2, R.Record>}
      find_step(String.eq(L.Live.id(x), id), leads(x, id), x, id, L.Live.near(id, L.Live.tree(rest)), rest, {==},
        e => leads_same(x, id, e), e => has_same(x, id, rest, e), near_find(id, rest))

# --- a batch applied by ids ---

# the records kept by the batch's tree are those kept by the batch
law kept_by:
  for m: List<&2, R.Record>
  for +ys: List<&2, R.Record>
  {L.Live.kept.by(m, L.Live.tree(ys)) == L.Live.kept(m, ys) : List<&2, R.Record>}

def kept_by(m, ys):
  match m:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      +id = L.Live.id(r)
      +few = L.Live.near(id, L.Live.tree(ys))
      %kept_by(rest, ys)
        : {L.Live.kept.one(L.Live.has(id, few), r, L.Live.find(id, few), L.Live.kept.by(rest, L.Live.tree(ys)))
          == L.Live.kept.one(L.Live.has(id, ys), r, L.Live.find(id, ys), _) : List<&2, R.Record>}
      %near_has(id, ys)
        : {L.Live.kept.one(L.Live.has(id, few), r, L.Live.find(id, few), L.Live.kept.by(rest, L.Live.tree(ys)))
          == L.Live.kept.one(_, r, L.Live.find(id, ys), L.Live.kept.by(rest, L.Live.tree(ys))) : List<&2, R.Record>}
      %near_find(id, ys)
        : {L.Live.kept.one(L.Live.has(id, few), r, L.Live.find(id, few), L.Live.kept.by(rest, L.Live.tree(ys)))
          == L.Live.kept.one(L.Live.has(id, few), r, _, L.Live.kept.by(rest, L.Live.tree(ys))) : List<&2, R.Record>}
      {==}

# records by their ids beside the current ones are their tree and Live.of
law now_both:
  for xs: List<&2, R.Record>
  {L.Live.now(xs) == L.Now{L.Live.tree(xs), L.Live.of(xs)} : L.Now}

def now_both(xs):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +id = L.Live.id(x)
      %Equal.sym(L.Now, L.Live.now(rest), L.Now{L.Live.tree(rest), L.Live.of(rest)}, now_both(rest))
        : {L.Live.now.put(x, _) == L.Now{L.Live.tree(x <> rest), L.Live.of(x <> rest)} : L.Now}
      %near_has(id, rest)
        : {L.Now{L.Live.tree(x <> rest),
            L.Live.put(L.Live.has(id, L.Live.near(id, L.Live.tree(rest))), L.Live.gone(x), x, L.Live.of(rest))}
          == L.Now{L.Live.tree(x <> rest), L.Live.put(_, L.Live.gone(x), x, L.Live.of(rest))} : L.Now}
      {==}

# the records of zs whose id none of m has, in order
def outside(m: List<&2, R.Record>, zs: List<&2, R.Record>) -> List<&2, R.Record>:
  match m zs:
    case +m Nil{}:
      []
    case +m Con{+z, rest}:
      L.Live.less.if(L.Live.has(L.Live.id(z), m), z, outside(m, rest))

# outside no records are all
def outside_none(zs: List<&2, R.Record>) -> {outside([], zs) == zs : List<&2, R.Record>}:
  match zs:
    case Nil{}:
      {==}
    case Con{+z, +rest}:
      Equal.cong(List<&2, R.Record>, List<&2, R.Record>, t => Con{z, t}, outside([], rest), rest, outside_none(rest))

# eq_comm once it is known whether a is b (c)
def eq_comm.go(
  c: Bool,
  +a: String,
  +b: String,
  ec: {String.eq(a, b) == c : Bool}
) -> {c == String.eq(b, a) : Bool}:
  match c:
    case True{}:
      %M1.eq_true(a, b, ec) : {True{} == String.eq(_, a) : Bool}
      Equal.sym(Bool, String.eq(a, a), True{}, M4.eq_refl(a))
    case False{}:
      Equal.sym(Bool, String.eq(b, a), False{}, M3.eq_sym_false(b, a, ec))

# a text is another when the other is it
def eq_comm(+a: String, +b: String) -> {String.eq(a, b) == String.eq(b, a) : Bool}:
  eq_comm.go(String.eq(a, b), a, b, {==})

# a record of those without an id is outside the others as it is outside them
# and one with the id
def outside_step(
  c: Bool,
  +z: R.Record,
  -t: List<&2, R.Record>,
  -id: String,
  -m: List<&2, R.Record>,
  -l: List<&2, R.Record>,
  ih: {outside(m, L.Live.less(id, t)) == l : List<&2, R.Record>}
) -> {outside(m, L.Live.less.if(c, z, L.Live.less(id, t)))
  == L.Live.less.if(Bool.or(c, L.Live.has(L.Live.id(z), m)), z, l) : List<&2, R.Record>}:
  match c:
    case True{}:
      ih
    case False{}:
      Equal.cong(List<&2, R.Record>, List<&2, R.Record>, u => L.Live.less.if(L.Live.has(L.Live.id(z), m), z, u),
        outside(m, L.Live.less(id, t)), l, ih)

# the records outside r and m are those without the id of r that are outside m
law outside_put:
  for +r: R.Record
  for +m: List<&2, R.Record>
  for zs: List<&2, R.Record>
  {outside(m, L.Live.less(L.Live.id(r), zs)) == outside(r <> m, zs) : List<&2, R.Record>}

def outside_put(r, m, zs):
  match zs:
    case Nil{}:
      {==}
    case Con{+z, +t}:
      %eq_comm(L.Live.id(z), L.Live.id(r))
        : {outside(m, L.Live.less.if(String.eq(L.Live.id(z), L.Live.id(r)), z, L.Live.less(L.Live.id(r), t)))
          == L.Live.less.if(Bool.or(_, L.Live.has(L.Live.id(z), m)), z, outside(r <> m, t)) : List<&2, R.Record>}
      outside_step(String.eq(L.Live.id(z), L.Live.id(r)), z, t, L.Live.id(r), m, outside(r <> m, t),
        outside_put(r, m, t))

# the records added are those outside
law added_outside:
  for m: List<&2, R.Record>
  for +zs: List<&2, R.Record>
  {outside(m, zs) == L.Live.added(m, zs) : List<&2, R.Record>}

def added_outside(m, zs):
  match m:
    case Nil{}:
      outside_none(zs)
    case Con{+r, +rest}:
      %outside_put(r, rest, zs) : {_ == L.Live.added(rest, L.Live.less(L.Live.id(r), zs)) : List<&2, R.Record>}
      added_outside(rest, L.Live.less(L.Live.id(r), zs))

# the records added by the tree of others are those outside them
law outside_by:
  for +m: List<&2, R.Record>
  for zs: List<&2, R.Record>
  {L.Live.added.by(zs, L.Live.tree(m)) == outside(m, zs) : List<&2, R.Record>}

def outside_by(m, zs):
  match zs:
    case Nil{}:
      {==}
    case Con{+z, +rest}:
      +id = L.Live.id(z)
      %outside_by(m, rest)
        : {L.Live.less.if(L.Live.has(id, L.Live.near(id, L.Live.tree(m))), z, L.Live.added.by(rest, L.Live.tree(m)))
          == L.Live.less.if(L.Live.has(id, m), z, _) : List<&2, R.Record>}
      %near_has(id, m)
        : {L.Live.less.if(L.Live.has(id, L.Live.near(id, L.Live.tree(m))), z, L.Live.added.by(rest, L.Live.tree(m)))
          == L.Live.less.if(_, z, L.Live.added.by(rest, L.Live.tree(m))) : List<&2, R.Record>}
      {==}

# LEMMA: a batch applied by ids is the batch applied
law next_by:
  for +m: List<&2, R.Record>
  for +ys: List<&2, R.Record>
  {L.Live.next.by(m, ys) == L.Live.next(m, ys) : List<&2, R.Record>}

def next_by(m, ys):
  %Equal.sym(L.Now, L.Live.now(ys), L.Now{L.Live.tree(ys), L.Live.of(ys)}, now_both(ys))
    : {L.Live.next.in(m, _) == L.Live.next(m, ys) : List<&2, R.Record>}
  %kept_by(m, ys)
    : {List.append(&2, R.Record, L.Live.kept.by(m, L.Live.tree(ys)), L.Live.added.by(L.Live.of(ys), L.Live.tree(m)))
      == List.append(&2, R.Record, _, L.Live.added(m, L.Live.of(ys))) : List<&2, R.Record>}
  Equal.cong(List<&2, R.Record>, List<&2, R.Record>,
    t => List.append(&2, R.Record, L.Live.kept.by(m, L.Live.tree(ys)), t),
    L.Live.added.by(L.Live.of(ys), L.Live.tree(m)), L.Live.added(m, L.Live.of(ys)),
    Equal.trans(List<&2, R.Record>, L.Live.added.by(L.Live.of(ys), L.Live.tree(m)), outside(m, L.Live.of(ys)),
      L.Live.added(m, L.Live.of(ys)), outside_by(m, L.Live.of(ys)), added_outside(m, L.Live.of(ys))))
