# proofs of laws/RunFilesHoldEverySource.bend
import Base
import ../src/excerpt.bend as E
import ../src/record.bend as R
import ../src/shard.bend as S
import ../src/read.bend as Rd
import ../laws/RunFilesHoldEverySource.bend as Laws
import ../laws/defs/FileNames.bend as D1
import ../laws/defs/ListMembership.bend as D2
import ../laws/defs/Specification.bend as D3
import ./lemmas/BoolFacts.bend as M1
import ./lemmas/NatArithmetic.bend as M2
import ./lemmas/PackingSteps.bend as M3
import ./lemmas/RankCosts.bend as M4
import ./lemmas/TextOrder.bend as M5

# an or is True when its right side is
def or_right(a: Bool, -b: Bool, e: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      e

# an or is True when its left side is
def or_left(a: Bool, -b: Bool, e: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({b == True{} : Bool}, M1.clash(e))

# an excerpt's source, read as its run file is
def source_same(x: E.Ex) -> {E.Excerpt.source(E.Excerpt.rec(x)) == Laws.source(x) : String}:
  match x:
    case E.Ex{R.Record{_id, _ts, _source, _author, _thread, _parent, _rps, _ptr}, _paras}:
      {==}

# an excerpt's run file as the excerpt itself gives it
def filed_as(x: E.Ex) -> String:
  Rd.Read.file(E.Excerpt.source(E.Excerpt.rec(x)))

# it is its source's
def filed_same(+x: E.Ex) -> {Rd.Read.file(Laws.source(x)) == filed_as(x) : String}:
  Equal.cong(String, String, s => Rd.Read.file(s), Laws.source(x), E.Excerpt.source(E.Excerpt.rec(x)),
    Equal.sym(String, E.Excerpt.source(E.Excerpt.rec(x)), Laws.source(x), source_same(x)))

# an excerpt that is y, or one of the rest whose file is written, has its
# file among those written of both
def written.at(
  +x: E.Ex,
  +y: E.Ex,
  +rest: List<&2, E.Ex>,
  h: Or({x == y : E.Ex}, D2.Elem(E.Ex, x, rest)),
  ih: D2.Elem(E.Ex, x, rest) -> {D3.mem(filed_as(x), Rd.Read.files(Rd.Read.filed(rest))) == True{} : Bool}
) -> {Bool.or(String.eq(filed_as(x), filed_as(y)), D3.mem(filed_as(x), Rd.Read.files(Rd.Read.filed(rest))))
  == True{} : Bool}:
  match h:
    case Inl{e}:
      or_left(String.eq(filed_as(x), filed_as(y)), D3.mem(filed_as(x), Rd.Read.files(Rd.Read.filed(rest))),
        %e : {String.eq(filed_as(x), filed_as(_)) == True{} : Bool}
        M3.eq_refl(filed_as(x)))
    case Inr{t}:
      or_right(String.eq(filed_as(x), filed_as(y)), D3.mem(filed_as(x), Rd.Read.files(Rd.Read.filed(rest))), ih(t))

# the file of an excerpt is among those written
law written:
  for +xs: List<&2, E.Ex>
  for +x: E.Ex
  for h: D2.Elem(E.Ex, x, xs)
  {D3.mem(filed_as(x), Rd.Read.files(Rd.Read.filed(xs))) == True{} : Bool}

def written(xs, x, h):
  match xs:
    case Nil{}:
      Empty.absurd({False{} == True{} : Bool}, h)
    case Con{+y, +rest}:
      %Equal.sym(Bool, D3.mem(filed_as(x), S.Shard.insert(Rd.Read.files(Rd.Read.filed(rest)), filed_as(y))),
        Bool.or(String.eq(filed_as(x), filed_as(y)), D3.mem(filed_as(x), Rd.Read.files(Rd.Read.filed(rest)))),
        M5.mem_insert(Rd.Read.files(Rd.Read.filed(rest)), filed_as(x), filed_as(y))) : {_ == True{} : Bool}
      written.at(x, y, rest, h, t => written(rest, x, t))

def Laws.file_written(xs, x, h):
  %Equal.sym(String, Rd.Read.file(Laws.source(x)), filed_as(x), filed_same(x))
    : {D3.mem(_, Rd.Read.files(Rd.Read.filed(xs))) == True{} : Bool}
  written(xs, x, h)

# an excerpt of a file stays there with another put ahead or not
def held.if(
  hit: Bool,
  -x: E.Ex,
  -y: E.Ex,
  -rest: List<&2, E.Ex>,
  h: D2.Elem(E.Ex, x, rest)
) -> D2.Elem(E.Ex, x, Rd.Read.of_source.if(hit, y, rest)):
  match hit:
    case True{}:
      Inr{h}
    case False{}:
      h

# an excerpt that is y, or one of the rest its file holds, is in its file
def held.at(
  +x: E.Ex,
  +y: E.Ex,
  +rest: List<&2, E.Ex>,
  h: Or({x == y : E.Ex}, D2.Elem(E.Ex, x, rest)),
  ih: D2.Elem(E.Ex, x, rest) -> D2.Elem(E.Ex, x, Rd.Read.of_file(filed_as(x), Rd.Read.filed(rest)))
) -> D2.Elem(E.Ex, x, Rd.Read.of_source.if(String.eq(filed_as(y), filed_as(x)), y,
  Rd.Read.of_file(filed_as(x), Rd.Read.filed(rest)))):
  match h:
    case Inl{e}:
      %e : D2.Elem(E.Ex, x, Rd.Read.of_source.if(String.eq(filed_as(_), filed_as(x)), _,
        Rd.Read.of_file(filed_as(x), Rd.Read.filed(rest))))
      %Equal.sym(Bool, String.eq(filed_as(x), filed_as(x)), True{}, M3.eq_refl(filed_as(x)))
        : D2.Elem(E.Ex, x, Rd.Read.of_source.if(_, x, Rd.Read.of_file(filed_as(x), Rd.Read.filed(rest))))
      Inl{{==}}
    case Inr{t}:
      held.if(String.eq(filed_as(y), filed_as(x)), x, y, Rd.Read.of_file(filed_as(x), Rd.Read.filed(rest)), ih(t))

# the file of an excerpt holds it
law held:
  for +xs: List<&2, E.Ex>
  for +x: E.Ex
  for h: D2.Elem(E.Ex, x, xs)
  D2.Elem(E.Ex, x, Rd.Read.of_file(filed_as(x), Rd.Read.filed(xs)))

def held(xs, x, h):
  match xs:
    case Nil{}:
      h
    case Con{+y, +rest}:
      held.at(x, y, rest, h, t => held(rest, x, t))

def Laws.file_holds(xs, x, h):
  %Equal.sym(String, Rd.Read.file(Laws.source(x)), filed_as(x), filed_same(x))
    : D2.Elem(E.Ex, x, Rd.Read.of_file(_, Rd.Read.filed(xs)))
  held(xs, x, h)

# a name put apart when it starts as one of two does starts as neither
def apart_both(
  a: Bool,
  b: Bool,
  +name: String,
  ea: {String.starts_with(name, "INDEX") == a : Bool},
  eb: {String.starts_with(name, "page-") == b : Bool}
) -> Pair({String.starts_with(Rd.Read.apart(Bool.or(a, b), name), "INDEX") == False{} : Bool},
  {String.starts_with(Rd.Read.apart(Bool.or(a, b), name), "page-") == False{} : Bool}):
  match a b:
    case True{} _:
      ({==}, {==})
    case False{} True{}:
      ({==}, {==})
    case False{} False{}:
      (ea, eb)

def Laws.file_apart(src):
  +name = {Rd.Read.brief(src) ++ ".md" : String}
  apart_both(String.starts_with(name, "INDEX"), String.starts_with(name, "page-"), name, {==}, {==})

def Laws.page_starts(_k):
  {==}

def Laws.file_example(_u):
  {==}

# --- no / in a run file's name ---

# a code point with / as _ is no /
def slug_ch(
  b: Bool,
  +c: Char,
  e: {Char.is_eq(c, '/') == b : Bool}
) -> {Bool.not(Char.is_eq(Bool.pick(Char, b, '_', c), '/')) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Bool, Char.is_eq(c, '/'), False{}, e) : {Bool.not(_) == True{} : Bool}
      {==}

# a name with every / as _ has no /
def slug_plain(+src: String) -> {Laws.no_slash(Rd.Read.slug(src)) == True{} : Bool}:
  match src:
    case SNil{}:
      {==}
    case SCon{+c, +rest}:
      %Equal.sym(Bool, Bool.not(Char.is_eq(Bool.pick(Char, Char.is_eq(c, '/'), '_', c), '/')), True{},
        slug_ch(Char.is_eq(c, '/'), c, {==})) : {Bool.and(_, Laws.no_slash(Rd.Read.slug(rest))) == True{} : Bool}
      slug_plain(rest)

# nor has a start of one that has none
def take_plain(
  +str: String,
  n: Nat,
  +e: {Laws.no_slash(str) == True{} : Bool}
) -> {Laws.no_slash(String.take(str, n)) == True{} : Bool}:
  match str n:
    case SNil{} _:
      {==}
    case SCon{_c, _t} 0n:
      {==}
    case SCon{+c, +t} 1n+p:
      %Equal.sym(Bool, Bool.not(Char.is_eq(c, '/')), True{},
        M1.and_l(Bool.not(Char.is_eq(c, '/')), Laws.no_slash(t), e))
        : {Bool.and(_, Laws.no_slash(String.take(t, p))) == True{} : Bool}
      take_plain(t, p, M1.and_r(Bool.not(Char.is_eq(c, '/')), Laws.no_slash(t), e))

# nor have two put together
def app_plain(
  a: String,
  +b: String,
  +ea: {Laws.no_slash(a) == True{} : Bool},
  eb: {Laws.no_slash(b) == True{} : Bool}
) -> {Laws.no_slash(a ++ b) == True{} : Bool}:
  match a:
    case SNil{}:
      eb
    case SCon{+c, +t}:
      %Equal.sym(Bool, Bool.not(Char.is_eq(c, '/')), True{},
        M1.and_l(Bool.not(Char.is_eq(c, '/')), Laws.no_slash(t), ea))
        : {Bool.and(_, Laws.no_slash(t ++ b)) == True{} : Bool}
      app_plain(t, b, M1.and_r(Bool.not(Char.is_eq(c, '/')), Laws.no_slash(t), ea), eb)

# --- its octets ---

# the octets counted are the text's
def octets_same(str: String) -> {R.Record.octets(str) == D1.octets(str) : Nat}:
  match str:
    case SNil{}:
      {==}
    case SCon{+c, +t}:
      Equal.cong(Nat, Nat, n => Nat.add(D1.width(Char.to_u32(c)), n), R.Record.octets(t), D1.octets(t), octets_same(t))

# the octets of two texts put together are both's
def app_octets(a: String, +b: String) -> {D1.octets(a ++ b) == Nat.add(D1.octets(a), D1.octets(b)) : Nat}:
  match a:
    case SNil{}:
      {==}
    case SCon{+c, +t}:
      %Equal.sym(Nat, D1.octets(t ++ b), Nat.add(D1.octets(t), D1.octets(b)), app_octets(t, b))
        : {Nat.add(D1.width(Char.to_u32(c)), _)
          == Nat.add(Nat.add(D1.width(Char.to_u32(c)), D1.octets(t)), D1.octets(b)) : Nat}
      Equal.sym(Nat, Nat.add(Nat.add(D1.width(Char.to_u32(c)), D1.octets(t)), D1.octets(b)),
        Nat.add(D1.width(Char.to_u32(c)), Nat.add(D1.octets(t), D1.octets(b))),
        M2.add_assoc(D1.width(Char.to_u32(c)), D1.octets(t), D1.octets(b)))

# four times n
def fours(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      Nat.add(4n, fours(p))

# a code point has at most four octets
def width_four(
  a: Bool,
  b: Bool,
  c: Bool
) -> {Nat.is_le(Bool.pick(Nat, a, 1n, Bool.pick(Nat, b, 2n, Bool.pick(Nat, c, 3n, 4n))), 4n) == True{} : Bool}:
  match a b c:
    case True{} _ _:
      {==}
    case False{} True{} _:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

# n code points have at most four times n octets
def take_octets(str: String, +n: Nat) -> {Nat.is_le(D1.octets(String.take(str, n)), fours(n)) == True{} : Bool}:
  match str n:
    case SNil{} m:
      M1.zero_le(fours(m))
    case SCon{_c, _t} 0n:
      {==}
    case SCon{+c, +t} 1n+p:
      +u = Char.to_u32(c)
      M4.add_le_add(D1.width(u), 4n, D1.octets(String.take(t, p)), fours(p),
        width_four(U32.is_lt(u, 128), U32.is_lt(u, 2048), U32.is_lt(u, 65536)), take_octets(t, p))

# --- both, of a run file's name ---

# a name without / and with at most so many octets
def Fine(name: String, most: Nat) -> Type:
  Pair({Laws.no_slash(name) == True{} : Bool}, {Nat.is_le(D1.octets(name), most) == True{} : Bool})

# a name kept whole or cut has no / and at most 240 octets
def brief_fine(
  b: Bool,
  +slug: String,
  +plain: {Laws.no_slash(slug) == True{} : Bool},
  eb: {Nat.is_le(R.Record.octets(slug), 240n) == b : Bool}
) -> Fine(Bool.pick(String, b, slug, String.take(slug, 60n)), 240n):
  match b:
    case True{}:
      (plain,
        %octets_same(slug) : {Nat.is_le(_, 240n) == True{} : Bool}
        eb)
    case False{}:
      (take_plain(slug, 60n, plain), take_octets(slug, 60n))

# with .md behind it, 243
def md_fine(+name: String, f: Fine(name, 240n)) -> Fine(name ++ ".md", 243n):
  (plain, few) = f
  (app_plain(name, ".md", plain, {==}),
    %Equal.sym(Nat, D1.octets(name ++ ".md"), Nat.add(D1.octets(name), 3n), app_octets(name, ".md"))
      : {Nat.is_le(_, 243n) == True{} : Bool}
    M4.add_le_add(D1.octets(name), 240n, 3n, 3n, few, {==}))

# with a _ ahead or not, still at most 255
def apart_fine(b: Bool, +name: String, f: Fine(name, 243n)) -> Fine(Rd.Read.apart(b, name), 255n):
  match b:
    case True{}:
      (plain, few) = f
      (plain, M4.le_trans(1n+D1.octets(name), 244n, 255n, few, {==}))
    case False{}:
      (plain, few) = f
      (plain, M4.le_trans(D1.octets(name), 243n, 255n, few, {==}))

def Laws.file_plain(src):
  +slug = Rd.Read.slug(src)
  +name = {Rd.Read.brief(src) ++ ".md" : String}
  apart_fine(Bool.or(String.starts_with(name, "INDEX"), String.starts_with(name, "page-")), name,
    md_fine(Rd.Read.brief(src),
      brief_fine(Nat.is_le(R.Record.octets(slug), 240n), slug, slug_plain(src), {==})))
