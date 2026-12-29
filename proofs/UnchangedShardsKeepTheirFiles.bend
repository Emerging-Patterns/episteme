# proofs of laws/UnchangedShardsKeepTheirFiles.bend
import Base
import ../src/para.bend as P
import ../src/record.bend as R
import ../src/shard.bend as S
import ../src/packed.bend as K
import ../laws/UnchangedShardsKeepTheirFiles.bend as Laws
import ./lemmas/BoolFacts.bend as M1
import ./lemmas/TextOrder.bend as M2
import ./lemmas/PackingSteps.bend as M3

# --- what is found the same is the same ---

# numbers found the same are
def num_true(+a: U32, +b: U32, e: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  M2.u32_eq(a, b, M2.cmp_eq(U32.cmp(a, b), e))

# paragraphs found the same are
def para_true(one: P.Para, two: P.Para, +e: {K.Packed.same.para(one, two) == True{} : Bool}) -> {one == two : P.Para}:
  match one two:
    case P.Para{+a1, +a2, +a3, +a4} P.Para{+b1, +b2, +b3, +b4}:
      +c2 = Bool.and(U32.is_eq(a2, b2), Bool.and(U32.is_eq(a3, b3), String.eq(a4, b4)))
      +c3 = Bool.and(U32.is_eq(a3, b3), String.eq(a4, b4))
      +e2 = M1.and_r(U32.is_eq(a1, b1), c2, e)
      +e3 = M1.and_r(U32.is_eq(a2, b2), c3, e2)
      %num_true(a1, b1, M1.and_l(U32.is_eq(a1, b1), c2, e)) : {P.Para{a1, a2, a3, a4} == P.Para{_, b2, b3, b4} : P.Para}
      %num_true(a2, b2, M1.and_l(U32.is_eq(a2, b2), c3, e2))
        : {P.Para{a1, a2, a3, a4} == P.Para{a1, _, b3, b4} : P.Para}
      %num_true(a3, b3, M1.and_l(U32.is_eq(a3, b3), String.eq(a4, b4), e3))
        : {P.Para{a1, a2, a3, a4} == P.Para{a1, a2, _, b4} : P.Para}
      %M2.eq_true(a4, b4, M1.and_r(U32.is_eq(a3, b3), String.eq(a4, b4), e3))
        : {P.Para{a1, a2, a3, a4} == P.Para{a1, a2, a3, _} : P.Para}
      {==}

# lists of paragraphs found the same are
law paras_true:
  for ones: List<&2, P.Para>
  for twos: List<&2, P.Para>
  for +e: {K.Packed.same.paras(ones, twos) == True{} : Bool}
  {ones == twos : List<&2, P.Para>}

def paras_true(ones, twos, e):
  match ones twos:
    case Nil{} Nil{}:
      {==}
    case Con{+a, +rest} Con{+b, +more}:
      %para_true(a, b, M1.and_l(K.Packed.same.para(a, b), K.Packed.same.paras(rest, more), e))
        : {Con{a, rest} == Con{_, more} : List<&2, P.Para>}
      %paras_true(rest, more, M1.and_r(K.Packed.same.para(a, b), K.Packed.same.paras(rest, more), e))
        : {Con{a, rest} == Con{a, _} : List<&2, P.Para>}
      {==}
    case Nil{} Con{b, more}:
      Empty.absurd({[] == b <> more : List<&2, P.Para>}, M1.clash(e))
    case Con{a, rest} Nil{}:
      Empty.absurd({a <> rest == [] : List<&2, P.Para>}, M1.clash(e))

# records found the same are
def rec_true(
  one: R.Record,
  two: R.Record,
  +e: {K.Packed.same.rec(one, two) == True{} : Bool}
) -> {one == two : R.Record}:
  match one two:
    case R.Record{+a1, +a2, +a3, +a4, +a5, +a6, +a7, +a8} R.Record{+b1, +b2, +b3, +b4, +b5, +b6, +b7, +b8}:
      +c8 = String.eq(a8, b8)
      +c7 = Bool.and(K.Packed.same.paras(a7, b7), c8)
      +c6 = Bool.and(String.eq(a6, b6), c7)
      +c5 = Bool.and(String.eq(a5, b5), c6)
      +c4 = Bool.and(String.eq(a4, b4), c5)
      +c3 = Bool.and(String.eq(a3, b3), c4)
      +c2 = Bool.and(String.eq(a2, b2), c3)
      +e2 = M1.and_r(String.eq(a1, b1), c2, e)
      +e3 = M1.and_r(String.eq(a2, b2), c3, e2)
      +e4 = M1.and_r(String.eq(a3, b3), c4, e3)
      +e5 = M1.and_r(String.eq(a4, b4), c5, e4)
      +e6 = M1.and_r(String.eq(a5, b5), c6, e5)
      +e7 = M1.and_r(String.eq(a6, b6), c7, e6)
      +e8 = M1.and_r(K.Packed.same.paras(a7, b7), c8, e7)
      %M2.eq_true(a1, b1, M1.and_l(String.eq(a1, b1), c2, e))
        : {R.Record{a1, a2, a3, a4, a5, a6, a7, a8} == R.Record{_, b2, b3, b4, b5, b6, b7, b8} : R.Record}
      %M2.eq_true(a2, b2, M1.and_l(String.eq(a2, b2), c3, e2))
        : {R.Record{a1, a2, a3, a4, a5, a6, a7, a8} == R.Record{a1, _, b3, b4, b5, b6, b7, b8} : R.Record}
      %M2.eq_true(a3, b3, M1.and_l(String.eq(a3, b3), c4, e3))
        : {R.Record{a1, a2, a3, a4, a5, a6, a7, a8} == R.Record{a1, a2, _, b4, b5, b6, b7, b8} : R.Record}
      %M2.eq_true(a4, b4, M1.and_l(String.eq(a4, b4), c5, e4))
        : {R.Record{a1, a2, a3, a4, a5, a6, a7, a8} == R.Record{a1, a2, a3, _, b5, b6, b7, b8} : R.Record}
      %M2.eq_true(a5, b5, M1.and_l(String.eq(a5, b5), c6, e5))
        : {R.Record{a1, a2, a3, a4, a5, a6, a7, a8} == R.Record{a1, a2, a3, a4, _, b6, b7, b8} : R.Record}
      %M2.eq_true(a6, b6, M1.and_l(String.eq(a6, b6), c7, e6))
        : {R.Record{a1, a2, a3, a4, a5, a6, a7, a8} == R.Record{a1, a2, a3, a4, a5, _, b7, b8} : R.Record}
      %paras_true(a7, b7, M1.and_l(K.Packed.same.paras(a7, b7), c8, e7))
        : {R.Record{a1, a2, a3, a4, a5, a6, a7, a8} == R.Record{a1, a2, a3, a4, a5, a6, _, b8} : R.Record}
      %M2.eq_true(a8, b8, e8)
        : {R.Record{a1, a2, a3, a4, a5, a6, a7, a8} == R.Record{a1, a2, a3, a4, a5, a6, a7, _} : R.Record}
      {==}

# items found the same are
def item_true(one: S.Item, two: S.Item, +e: {K.Packed.same.item(one, two) == True{} : Bool}) -> {one == two : S.Item}:
  match one two:
    case S.Item{+ar, +af, +au} S.Item{+br, +bf, +bu}:
      +c2 = Bool.and(U32.is_eq(au, bu), K.Packed.same.rec(ar, br))
      +e2 = M1.and_r(U32.is_eq(af, bf), c2, e)
      %num_true(af, bf, M1.and_l(U32.is_eq(af, bf), c2, e)) : {S.Item{ar, af, au} == S.Item{br, _, bu} : S.Item}
      %num_true(au, bu, M1.and_l(U32.is_eq(au, bu), K.Packed.same.rec(ar, br), e2))
        : {S.Item{ar, af, au} == S.Item{br, af, _} : S.Item}
      %rec_true(ar, br, M1.and_r(U32.is_eq(au, bu), K.Packed.same.rec(ar, br), e2))
        : {S.Item{ar, af, au} == S.Item{_, af, au} : S.Item}
      {==}

# lists of items found the same are
law items_true:
  for ones: List<&2, S.Item>
  for twos: List<&2, S.Item>
  for +e: {K.Packed.same.items(ones, twos) == True{} : Bool}
  {ones == twos : List<&2, S.Item>}

def items_true(ones, twos, e):
  match ones twos:
    case Nil{} Nil{}:
      {==}
    case Con{+a, +rest} Con{+b, +more}:
      %item_true(a, b, M1.and_l(K.Packed.same.item(a, b), K.Packed.same.items(rest, more), e))
        : {Con{a, rest} == Con{_, more} : List<&2, S.Item>}
      %items_true(rest, more, M1.and_r(K.Packed.same.item(a, b), K.Packed.same.items(rest, more), e))
        : {Con{a, rest} == Con{a, _} : List<&2, S.Item>}
      {==}
    case Nil{} Con{b, more}:
      Empty.absurd({[] == b <> more : List<&2, S.Item>}, M1.clash(e))
    case Con{a, rest} Nil{}:
      Empty.absurd({a <> rest == [] : List<&2, S.Item>}, M1.clash(e))

# lists of texts found the same are
law texts_true:
  for ones: List<&2, String>
  for twos: List<&2, String>
  for +e: {K.Packed.same.texts(ones, twos) == True{} : Bool}
  {ones == twos : List<&2, String>}

def texts_true(ones, twos, e):
  match ones twos:
    case Nil{} Nil{}:
      {==}
    case Con{+a, +rest} Con{+b, +more}:
      %M2.eq_true(a, b, M1.and_l(String.eq(a, b), K.Packed.same.texts(rest, more), e))
        : {Con{a, rest} == Con{_, more} : List<&2, String>}
      %texts_true(rest, more, M1.and_r(String.eq(a, b), K.Packed.same.texts(rest, more), e))
        : {Con{a, rest} == Con{a, _} : List<&2, String>}
      {==}
    case Nil{} Con{b, more}:
      Empty.absurd({[] == b <> more : List<&2, String>}, M1.clash(e))
    case Con{a, rest} Nil{}:
      Empty.absurd({a <> rest == [] : List<&2, String>}, M1.clash(e))

# shards found the same are
def same_true(one: S.Shard, two: S.Shard, +e: {K.Packed.same(one, two) == True{} : Bool}) -> {one == two : S.Shard}:
  match one two:
    case S.Shard{+an, +ai, +as, +ac, True{}} S.Shard{+bn, +bi, +bs, +bc, True{}}:
      +c3 = Bool.and(K.Packed.same.texts(as, bs), K.Packed.same.items(ai, bi))
      +c2 = Bool.and(U32.is_eq(ac, bc), c3)
      +e2 = M1.and_r(U32.is_eq(an, bn), c2, e)
      +e3 = M1.and_r(U32.is_eq(ac, bc), c3, e2)
      %num_true(an, bn, M1.and_l(U32.is_eq(an, bn), c2, e))
        : {S.Shard{an, ai, as, ac, True{}} == S.Shard{_, bi, bs, bc, True{}} : S.Shard}
      %num_true(ac, bc, M1.and_l(U32.is_eq(ac, bc), c3, e2))
        : {S.Shard{an, ai, as, ac, True{}} == S.Shard{an, bi, bs, _, True{}} : S.Shard}
      %texts_true(as, bs, M1.and_l(K.Packed.same.texts(as, bs), K.Packed.same.items(ai, bi), e3))
        : {S.Shard{an, ai, as, ac, True{}} == S.Shard{an, bi, _, ac, True{}} : S.Shard}
      %items_true(ai, bi, M1.and_r(K.Packed.same.texts(as, bs), K.Packed.same.items(ai, bi), e3))
        : {S.Shard{an, ai, as, ac, True{}} == S.Shard{an, _, as, ac, True{}} : S.Shard}
      {==}
    case S.Shard{an, ai, as, ac, True{}} S.Shard{bn, bi, bs, bc, False{}}:
      Empty.absurd({S.Shard{an, ai, as, ac, True{}} == S.Shard{bn, bi, bs, bc, False{}} : S.Shard}, M1.clash(e))
    case S.Shard{an, ai, as, ac, False{}} S.Shard{bn, bi, bs, bc, bz}:
      Empty.absurd({S.Shard{an, ai, as, ac, False{}} == S.Shard{bn, bi, bs, bc, bz} : S.Shard}, M1.clash(e))

# --- the new pack ---

# a number is itself
def num_refl(x: U32) -> {U32.is_eq(x, x) == True{} : Bool}:
  match x:
    case U32{+w}:
      %Equal.sym(Cmp, Word.cmp(32n, w, w), EQ{}, M3.word_refl(32n, w)) : {Cmp.is_eq(_) == True{} : Bool}
      {==}

# a shard has its number
def num_self(a: S.Shard) -> {K.Packed.is(a, K.Packed.num(a)) == True{} : Bool}:
  match a:
    case S.Shard{+n, _items, _sources, _chars, _frozen}:
      num_refl(n)

# the same shards have the same number
def num_is(+a: S.Shard, b: S.Shard, e: {a == b : S.Shard}) -> {K.Packed.is(a, K.Packed.num(b)) == True{} : Bool}:
  %e : {K.Packed.is(a, K.Packed.num(_)) == True{} : Bool}
  num_self(a)

# a shard linked or saved is the new one
def put_whole(
  c: Bool,
  +old: S.Shard,
  +new: S.Shard,
  -rest: List<&2, S.Shard>,
  -more: List<&2, K.Put>,
  e: {K.Packed.same(old, new) == c : Bool}
) -> {Laws.made(old <> rest, K.Packed.put(c, new) <> more) == new <> Laws.made(rest, more) : List<&2, S.Shard>}:
  match c:
    case True{}:
      +same = same_true(old, new, e)
      %Equal.sym(Bool, K.Packed.is(old, K.Packed.num(new)), True{}, num_is(old, new, same))
        : {Laws.there(_, old, Laws.made(rest, more)) == new <> Laws.made(rest, more) : List<&2, S.Shard>}
      %same : {old <> Laws.made(rest, more) == _ <> Laws.made(rest, more) : List<&2, S.Shard>}
      {==}
    case False{}:
      {==}

def Laws.puts_whole(olds, news):
  match olds news:
    case Nil{} Nil{}:
      {==}
    case Con{_old, _rest} Nil{}:
      {==}
    case Nil{} Con{+new, +more}:
      Equal.cong(List<&2, S.Shard>, List<&2, S.Shard>, t => new <> t, Laws.made([], K.Packed.puts([], more)), more,
        Laws.puts_whole([], more))
    case Con{+old, +rest} Con{+new, +more}:
      %Equal.sym(List<&2, S.Shard>, Laws.made(old <> rest, K.Packed.puts(old <> rest, new <> more)),
        new <> Laws.made(rest, K.Packed.puts(rest, more)),
        put_whole(K.Packed.same(old, new), old, new, rest, K.Packed.puts(rest, more), {==}))
        : {_ == new <> more : List<&2, S.Shard>}
      Equal.cong(List<&2, S.Shard>, List<&2, S.Shard>, t => new <> t, Laws.made(rest, K.Packed.puts(rest, more)), more,
        Laws.puts_whole(rest, more))

# a shard is linked or saved under its number
def put_name(c: Bool, -new: S.Shard) -> {Laws.name(K.Packed.put(c, new)) == K.Packed.num(new) : U32}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.puts_numbered(olds, news):
  match olds news:
    case Nil{} Nil{}:
      {==}
    case Con{_old, _rest} Nil{}:
      {==}
    case Nil{} Con{+new, +more}:
      Equal.cong(List<&2, U32>, List<&2, U32>, t => K.Packed.num(new) <> t, Laws.names(K.Packed.puts([], more)),
        Laws.nums(more), Laws.puts_numbered([], more))
    case Con{+old, +rest} Con{+new, +more}:
      %Equal.sym(U32, Laws.name(K.Packed.put(K.Packed.same(old, new), new)), K.Packed.num(new),
        put_name(K.Packed.same(old, new), new))
        : {_ <> Laws.names(K.Packed.puts(rest, more)) == K.Packed.num(new) <> Laws.nums(more) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, t => K.Packed.num(new) <> t, Laws.names(K.Packed.puts(rest, more)),
        Laws.nums(more), Laws.puts_numbered(rest, more))

def Laws.puts_split(ps):
  match ps:
    case Nil{}:
      {==}
    case Con{K.Link{+num}, +rest}:
      %Equal.sym(Maybe<&2, List<&2, K.Put>>, Laws.woven(rest, K.Packed.links(rest), K.Packed.saves(rest)), Some{rest},
        Laws.puts_split(rest))
        : {Laws.cons(K.Link{num}, _) == Some{K.Link{num} <> rest} : Maybe<&2, List<&2, K.Put>>}
      {==}
    case Con{K.Save{+sh}, +rest}:
      %Equal.sym(Maybe<&2, List<&2, K.Put>>, Laws.woven(rest, K.Packed.links(rest), K.Packed.saves(rest)), Some{rest},
        Laws.puts_split(rest))
        : {Laws.cons(K.Save{sh}, _) == Some{K.Save{sh} <> rest} : Maybe<&2, List<&2, K.Put>>}
      {==}

def Laws.tail_saved(old, num, items, sources, chars):
  match old:
    case S.Shard{_n, _i, _s, _c, True{}}:
      {==}
    case S.Shard{_n, _i, _s, _c, False{}}:
      {==}

# --- side by side ---

# no shards come from nowhere
def puts_none(olds: List<&2, S.Shard>) -> {K.Packed.puts(olds, []) == [] : List<&2, K.Put>}:
  match olds:
    case Nil{}:
      {==}
    case Con{_old, _rest}:
      {==}

# puts cut at a place of both lists are the puts of the lists
def puts_cut(
  num: Nat,
  olds: List<&2, S.Shard>,
  news: List<&2, S.Shard>
) -> {List.append(&2, K.Put,
    K.Packed.puts(List.take(&2, S.Shard, olds, num), List.take(&2, S.Shard, news, num)),
    K.Packed.puts(List.drop(&2, S.Shard, olds, num), List.drop(&2, S.Shard, news, num)))
  == K.Packed.puts(olds, news) : List<&2, K.Put>}:
  match num olds news:
    case 0n Nil{} Nil{}:
      {==}
    case 0n Con{_old, _rest} Nil{}:
      {==}
    case 0n Nil{} Con{_new, _more}:
      {==}
    case 0n Con{_old, _rest} Con{_new, _more}:
      {==}
    case 1n+_p Nil{} Nil{}:
      {==}
    case 1n+p Con{_old, rest} Nil{}:
      puts_none(List.drop(&2, S.Shard, rest, p))
    case 1n++p Nil{} Con{+new, +more}:
      Equal.cong(List<&2, K.Put>, List<&2, K.Put>, t => K.Save{new} <> t,
        List.append(&2, K.Put, K.Packed.puts([], List.take(&2, S.Shard, more, p)),
          K.Packed.puts([], List.drop(&2, S.Shard, more, p))), K.Packed.puts([], more), puts_cut(p, [], more))
    case 1n++p Con{+old, +rest} Con{+new, +more}:
      Equal.cong(List<&2, K.Put>, List<&2, K.Put>, t => K.Packed.put(K.Packed.same(old, new), new) <> t,
        List.append(&2, K.Put, K.Packed.puts(List.take(&2, S.Shard, rest, p), List.take(&2, S.Shard, more, p)),
          K.Packed.puts(List.drop(&2, S.Shard, rest, p), List.drop(&2, S.Shard, more, p))),
        K.Packed.puts(rest, more), puts_cut(p, rest, more))

def Laws.puts_halved(cuts, olds, news):
  match cuts:
    case 0n:
      {==}
    case 1n++less:
      +half = K.Packed.half(List.length(&2, S.Shard, news))
      +o1 = List.take(&2, S.Shard, olds, half)
      +n1 = List.take(&2, S.Shard, news, half)
      +o2 = List.drop(&2, S.Shard, olds, half)
      +n2 = List.drop(&2, S.Shard, news, half)
      %Equal.sym(List<&2, K.Put>, K.Packed.puts.fork(less, o1, n1), K.Packed.puts(o1, n1),
        Laws.puts_halved(less, o1, n1))
        : {List.append(&2, K.Put, _, K.Packed.puts.fork(less, o2, n2)) == K.Packed.puts(olds, news) : List<&2, K.Put>}
      %Equal.sym(List<&2, K.Put>, K.Packed.puts.fork(less, o2, n2), K.Packed.puts(o2, n2),
        Laws.puts_halved(less, o2, n2))
        : {List.append(&2, K.Put, K.Packed.puts(o1, n1), _) == K.Packed.puts(olds, news) : List<&2, K.Put>}
      puts_cut(half, olds, news)
