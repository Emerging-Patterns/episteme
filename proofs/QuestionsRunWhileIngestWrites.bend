# proofs of laws/QuestionsRunWhileIngestWrites.bend
import Base
import ../src/para.bend as P
import ../src/record.bend as R
import ../src/shard.bend as S
import ../src/excerpt.bend as E
import ../src/read.bend as Rd
import ../src/packed.bend as K
import ../laws/QuestionsRunWhileIngestWrites.bend as Laws
import ../laws/ExtendResumesPack.bend as EP
import ../laws/defs/FrozenShards.bend as D1
import ../laws/defs/Specification.bend as D2
import ./ExtendResumesPack.bend as P1
import ./lemmas/AllOfShards.bend as M1
import ./lemmas/BoolFacts.bend as M2
import ./lemmas/CurrentFacts.bend as M3
import ./lemmas/OffsetsHeld.bend as M4
import ./lemmas/PackingFreezes.bend as M5
import ./lemmas/PackingSteps.bend as M6
import ./lemmas/TextOrder.bend as M7
import ./lemmas/PieceParagraphs.bend as M8

# --- numbers ---

# a number is its own
def u32_refl(x: U32) -> {U32.is_eq(x, x) == True{} : Bool}:
  match x:
    case U32{+w}:
      %Equal.sym(Cmp, Word.cmp(32n, w, w), EQ{}, M6.word_refl(32n, w))
        : {Cmp.is_eq(_) == True{} : Bool}
      {==}

# numbers told the same are the same
def u32_same(+a: U32, +b: U32, e: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  M7.u32_eq(a, b, M7.cmp_eq(U32.cmp(a, b), e))

# numbers told apart one way are told apart the other way
def u32_apart.go(
  c: Bool,
  +a: U32,
  +b: U32,
  e: {U32.is_eq(b, a) == c : Bool},
  h: {U32.is_eq(a, b) == False{} : Bool}
) -> {c == False{} : Bool}:
  match c:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, M2.clash(
        Equal.trans(Bool, False{}, U32.is_eq(a, b), True{},
          Equal.sym(Bool, U32.is_eq(a, b), False{}, h),
          %u32_same(b, a, e) : {U32.is_eq(_, b) == True{} : Bool}
          u32_refl(b))))

def u32_apart(+a: U32, +b: U32, h: {U32.is_eq(a, b) == False{} : Bool}) -> {U32.is_eq(b, a) == False{} : Bool}:
  u32_apart.go(U32.is_eq(b, a), a, b, {==}, h)

# a shard is the one of its number
def is_own(sh: S.Shard) -> {K.Packed.is(sh, Laws.num(sh)) == True{} : Bool}:
  match sh:
    case S.Shard{n, _items, _sources, _chars, _frozen}:
      u32_refl(n)

# a shard that has another's number not is not had by it
def is_apart(
  a: S.Shard,
  b: S.Shard,
  h: {K.Packed.is(a, Laws.num(b)) == False{} : Bool}
) -> {K.Packed.is(b, Laws.num(a)) == False{} : Bool}:
  match a b:
    case S.Shard{+n, _i1, _s1, _c1, _f1} S.Shard{+m, _i2, _s2, _c2, _f2}:
      u32_apart(n, m, h)

# --- shards apart ---

# what differs from all of ss differs from each of them
law differs_in:
  for +a: S.Shard
  for ss: List<&2, S.Shard>
  for sh: S.Shard
  for hs: Laws.among(sh, ss)
  for h: {Laws.differs(a, ss) == True{} : Bool}
  {K.Packed.is(a, Laws.num(sh)) == False{} : Bool}

def differs_in(a, ss, sh, hs, h):
  match ss hs:
    case Nil{} hs:
      Empty.absurd({K.Packed.is(a, Laws.num(sh)) == False{} : Bool}, hs)
    case Con{+b, +rest} Inl{e}:
      %Equal.sym(S.Shard, sh, b, e) : {K.Packed.is(a, Laws.num(_)) == False{} : Bool}
      M3.not_t(K.Packed.is(a, Laws.num(b)),
        M2.and_l(Bool.not(K.Packed.is(a, Laws.num(b))), Laws.differs(a, rest), h))
    case Con{+b, +rest} Inr{r}:
      differs_in(a, rest, sh, r, M2.and_r(Bool.not(K.Packed.is(a, Laws.num(b))), Laws.differs(a, rest), h))

# one of xs is one of xs and more
def among_app(
  xs: List<&2, S.Shard>,
  -ys: List<&2, S.Shard>,
  -sh: S.Shard,
  h: Laws.among(sh, xs)
) -> Laws.among(sh, List.append(&2, S.Shard, xs, ys)):
  match xs h:
    case Nil{} h:
      Empty.absurd(Laws.among(sh, ys), h)
    case Con{_x, _rest} Inl{e}:
      Inl{e}
    case Con{_x, rest} Inr{r}:
      Inr{among_app(rest, ys, sh, r)}

# one of ys is one of what ys follow
def among_after(
  xs: List<&2, S.Shard>,
  -ys: List<&2, S.Shard>,
  -sh: S.Shard,
  h: Laws.among(sh, ys)
) -> Laws.among(sh, List.append(&2, S.Shard, xs, ys)):
  match xs:
    case Nil{}:
      h
    case Con{_x, rest}:
      Inr{among_after(rest, ys, sh, h)}

# one of xs, or one of what follows them, one shard further on
def among_split.up(
  -x: S.Shard,
  -xs: List<&2, S.Shard>,
  -ys: List<&2, S.Shard>,
  -sh: S.Shard,
  h: Either<&2, &2, Laws.among(sh, xs), Laws.among(sh, ys)>
) -> Either<&2, &2, Laws.among(sh, x <> xs), Laws.among(sh, ys)>:
  match h:
    case Inl{e}:
      Inl{Inr{e}}
    case Inr{r}:
      Inr{r}

# one of xs, or one of what follows them
def among_split(
  xs: List<&2, S.Shard>,
  -ys: List<&2, S.Shard>,
  -sh: S.Shard,
  h: Laws.among(sh, List.append(&2, S.Shard, xs, ys))
) -> Either<&2, &2, Laws.among(sh, xs), Laws.among(sh, ys)>:
  match xs h:
    case Nil{} h:
      Inr{h}
    case Con{_x, _rest} Inl{e}:
      Inl{Inl{e}}
    case Con{x, +rest} Inr{r}:
      among_split.up(x, rest, ys, sh, among_split(rest, ys, sh, r))

# the last of shards is one of them
def final_in(t: List<&2, S.Shard>, +h: S.Shard) -> Laws.among(D2.final(t, h), h <> t):
  match t:
    case Nil{}:
      Inl{{==}}
    case Con{+h2, +t2}:
      Inr{final_in(t2, h2)}

# what differs from all of xs and more differs from all of xs
def differs_l(
  +a: S.Shard,
  xs: List<&2, S.Shard>,
  +ys: List<&2, S.Shard>,
  h: {Laws.differs(a, List.append(&2, S.Shard, xs, ys)) == True{} : Bool}
) -> {Laws.differs(a, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +b1 = Bool.not(K.Packed.is(a, Laws.num(b)))
      +more = Laws.differs(a, List.append(&2, S.Shard, rest, ys))
      +h2 = {h : {Bool.and(b1, more) == True{} : Bool}}
      %Equal.sym(Bool, b1, True{}, M2.and_l(b1, more, h2))
        : {Bool.and(_, Laws.differs(a, rest)) == True{} : Bool}
      differs_l(a, rest, ys, M2.and_r(b1, more, h2))

# the first of shards apart are apart
def apart_l(
  xs: List<&2, S.Shard>,
  +ys: List<&2, S.Shard>,
  h: {Laws.apart(List.append(&2, S.Shard, xs, ys)) == True{} : Bool}
) -> {Laws.apart(xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +d = Laws.differs(a, List.append(&2, S.Shard, rest, ys))
      +more = Laws.apart(List.append(&2, S.Shard, rest, ys))
      +h2 = {h : {Bool.and(d, more) == True{} : Bool}}
      %Equal.sym(Bool, Laws.differs(a, rest), True{}, differs_l(a, rest, ys, M2.and_l(d, more, h2)))
        : {Bool.and(_, Laws.apart(rest)) == True{} : Bool}
      apart_l(rest, ys, M2.and_r(d, more, h2))

# the last of shards apart are apart
def apart_r(
  xs: List<&2, S.Shard>,
  +ys: List<&2, S.Shard>,
  h: {Laws.apart(List.append(&2, S.Shard, xs, ys)) == True{} : Bool}
) -> {Laws.apart(ys) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+a, +rest}:
      apart_r(rest, ys, M2.and_r(Laws.differs(a, List.append(&2, S.Shard, rest, ys)),
        Laws.apart(List.append(&2, S.Shard, rest, ys)), h))

# one of the first of shards apart has not the number of one of the last
law cross:
  for xs: List<&2, S.Shard>
  for sh: S.Shard
  for hs: Laws.among(sh, xs)
  for +ys: List<&2, S.Shard>
  for z: S.Shard
  for hz: Laws.among(z, ys)
  for h: {Laws.apart(List.append(&2, S.Shard, xs, ys)) == True{} : Bool}
  {K.Packed.is(sh, Laws.num(z)) == False{} : Bool}

def cross(xs, sh, hs, ys, z, hz, h):
  match xs hs:
    case Nil{} hs:
      Empty.absurd({K.Packed.is(sh, Laws.num(z)) == False{} : Bool}, hs)
    case Con{+a, +rest} Inl{e}:
      %Equal.sym(S.Shard, sh, a, e) : {K.Packed.is(_, Laws.num(z)) == False{} : Bool}
      differs_in(a, List.append(&2, S.Shard, rest, ys), z, among_after(rest, ys, z, hz),
        M2.and_l(Laws.differs(a, List.append(&2, S.Shard, rest, ys)),
          Laws.apart(List.append(&2, S.Shard, rest, ys)), h))
    case Con{+a, +rest} Inr{r}:
      cross(rest, sh, r, ys, z, hz,
        M2.and_r(Laws.differs(a, List.append(&2, S.Shard, rest, ys)),
          Laws.apart(List.append(&2, S.Shard, rest, ys)), h))

# --- files ---

# the file of one of the first of shards apart is its own
law file_at:
  for xs: List<&2, S.Shard>
  for +sh: S.Shard
  for hs: Laws.among(sh, xs)
  for +ys: List<&2, S.Shard>
  for h: {Laws.apart(xs) == True{} : Bool}
  {Laws.file(Laws.num(sh), List.append(&2, S.Shard, xs, ys)) == Some{sh} : Maybe<&2, S.Shard>}

def file_at(xs, sh, hs, ys, h):
  match xs hs:
    case Nil{} hs:
      Empty.absurd({Laws.file(Laws.num(sh), ys) == Some{sh} : Maybe<&2, S.Shard>}, hs)
    case Con{+a, +rest} Inl{e}:
      %Equal.sym(S.Shard, sh, a, e)
        : {Laws.file.if(K.Packed.is(a, Laws.num(_)), a,
          Laws.file(Laws.num(_), List.append(&2, S.Shard, rest, ys))) == Some{_} : Maybe<&2, S.Shard>}
      %Equal.sym(Bool, K.Packed.is(a, Laws.num(a)), True{}, is_own(a))
        : {Laws.file.if(_, a, Laws.file(Laws.num(a), List.append(&2, S.Shard, rest, ys))) == Some{a}
          : Maybe<&2, S.Shard>}
      {==}
    case Con{+a, +rest} Inr{+r}:
      +d = Laws.differs(a, rest)
      +h2 = {h : {Bool.and(d, Laws.apart(rest)) == True{} : Bool}}
      %Equal.sym(Bool, K.Packed.is(a, Laws.num(sh)), False{},
        differs_in(a, rest, sh, r, M2.and_l(d, Laws.apart(rest), h2)))
        : {Laws.file.if(_, a, Laws.file(Laws.num(sh), List.append(&2, S.Shard, rest, ys))) == Some{sh}
          : Maybe<&2, S.Shard>}
      file_at(rest, sh, r, ys, M2.and_r(d, Laws.apart(rest), h2))

# the file of a number none of the first has is looked for among the rest
law file_skip:
  for xs: List<&2, S.Shard>
  for +ns: List<&2, S.Shard>
  for +z: S.Shard
  for +hz: Laws.among(z, ns)
  for +ys: List<&2, S.Shard>
  for h: {Laws.apart(List.append(&2, S.Shard, xs, ns)) == True{} : Bool}
  {Laws.file(Laws.num(z), List.append(&2, S.Shard, xs, ys)) == Laws.file(Laws.num(z), ys)
    : Maybe<&2, S.Shard>}

def file_skip(xs, ns, z, hz, ys, h):
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +d = Laws.differs(a, List.append(&2, S.Shard, rest, ns))
      +more = Laws.apart(List.append(&2, S.Shard, rest, ns))
      +h2 = {h : {Bool.and(d, more) == True{} : Bool}}
      %Equal.sym(Bool, K.Packed.is(a, Laws.num(z)), False{},
        differs_in(a, List.append(&2, S.Shard, rest, ns), z, among_after(rest, ns, z, hz), M2.and_l(d, more, h2)))
        : {Laws.file.if(_, a, Laws.file(Laws.num(z), List.append(&2, S.Shard, rest, ys)))
          == Laws.file(Laws.num(z), ys) : Maybe<&2, S.Shard>}
      file_skip(rest, ns, z, hz, ys, M2.and_r(d, more, h2))

# --- what the first shard of a packing opens with ---

# the labels ls open with the labels ks
def starts(ls: List<&2, S.Shard.Label()>, ks: List<&2, S.Shard.Label()>) -> Type:
  Exists(List<&2, S.Shard.Label()>, more =>
    {ls == List.append(&2, S.Shard.Label(), ks, more) : List<&2, S.Shard.Label()>})

# the shards a and, numbered from k, the open one of its and more and then
# those of rest have each a number of their own
def numbered_apart(
  a: List<&2, S.Shard>,
  its: List<&2, S.Item>,
  more: List<&2, S.Item>,
  sz: Nat,
  rest: List<&2, S.Open>,
  k: U32
) -> Data:
  {Laws.apart(List.append(&2, S.Shard, a, S.Shard.number(S.Open{List.append(&2, S.Item, its, more), sz} <> rest, k)))
    == True{} : Bool}

# the lines of the items its and then those of more
def lines_of(its: List<&2, S.Item>, more: List<&2, S.Item>) -> List<&2, S.Shard.Line()>:
  List.append(&2, S.Shard.Line(), S.Shard.lines(its), S.Shard.lines(more))

# the items its and a whole record after them
def and_whole(its: List<&2, S.Item>, rec: R.Record) -> List<&2, S.Item>:
  List.append(&2, S.Item, its, [S.Shard.whole(rec)])

# the open shard the packing goes on from opens the first shard it gives
def opens(got: List<&2, S.Open>, its: List<&2, S.Item>) -> Type:
  Exists(List<&2, S.Item>, more => Exists(Nat, sz => Exists(List<&2, S.Open>, rest =>
    {got == S.Open{List.append(&2, S.Item, its, more), sz} <> rest : List<&2, S.Open>})))

# shards of which some follow open with nothing
def opens_nil(got: List<&2, S.Open>, h: {S.Shard.more(got) == True{} : Bool}) -> opens(got, []):
  match got:
    case Nil{}:
      Empty.absurd(opens([], []), M2.clash(h))
    case Con{S.Open{its, sz}, rest}:
      (its, (sz, (rest, {==})))

# what opens with its and w opens with its
def opens_less(
  +got: List<&2, S.Open>,
  +its: List<&2, S.Item>,
  +w: S.Item,
  h: opens(got, List.append(&2, S.Item, its, [w]))
) -> opens(got, its):
  match h:
    case (+more, (+sz, (+rest, e))):
      (w <> more, (sz, (rest,
        %M6.lapp_assoc(S.Item, its, [w], more) : {got == S.Open{_, sz} <> rest : List<&2, S.Open>}
        e)))

# a shard opens with what it holds
def opens_own(+its: List<&2, S.Item>, +sz: Nat, +rest: List<&2, S.Open>) -> opens(S.Open{its, sz} <> rest, its):
  ([], (sz, (rest,
    %Equal.sym(List<&2, S.Item>, List.append(&2, S.Item, its, []), its, M4.lapp_nil(S.Item, its))
      : {S.Open{its, sz} <> rest == S.Open{_, sz} <> rest : List<&2, S.Open>}
    {==})))

# a record that does not fit starts a shard after the open one, which is
# then the first
def opens_shut(
  +it: S.Item,
  +its: List<&2, S.Item>,
  +sz: Nat,
  t: S.Step,
  k: S.Open -> List<&2, S.Open>
) -> opens(S.Shard.then(S.Shard.after(S.Shard.shut(it <> its, sz), t), k), it <> its):
  match t:
    case S.Step{+out, +next}:
      opens_own(it <> its, sz, List.append(&2, S.Open, out, k(next)))

# packing on from an open shard that holds something opens with it, whether
# the next record fits or not
def opens_step(
  fits: Bool,
  +it: S.Item,
  +its: List<&2, S.Item>,
  +sz: Nat,
  +cap: Nat,
  +rec: R.Record,
  +rsize: Nat,
  +rest: List<&2, R.Record>,
  ih: opens(S.Shard.run(rest, cap, S.Open{and_whole(it <> its, rec), Nat.add(sz, rsize)}), and_whole(it <> its, rec))
) -> opens(S.Shard.then(S.Shard.step.if(fits, cap, it <> its, sz, rec, rsize),
  next => S.Shard.run(rest, cap, next)), it <> its):
  match fits:
    case True{}:
      opens_less(S.Shard.run(rest, cap, S.Open{List.append(&2, S.Item, it <> its, [S.Shard.whole(rec)]),
        Nat.add(sz, rsize)}), it <> its, S.Shard.whole(rec), ih)
    case False{}:
      opens_shut(it, its, sz, S.Shard.lay.if(Nat.is_le(rsize, cap), cap, rec, rsize),
        next => S.Shard.run(rest, cap, next))

# packing on from an open shard that holds something opens with it
law run_opens:
  for ys: List<&2, R.Record>
  for +cap: Nat
  for +it: S.Item
  for +its: List<&2, S.Item>
  for +sz: Nat
  opens(S.Shard.run(ys, cap, S.Open{it <> its, sz}), it <> its)

def run_opens(ys, cap, it, its, sz):
  match ys:
    case Nil{}:
      opens_own(it <> its, sz, [])
    case Con{+rec, +rest}:
      +c = R.Record.size(rec)
      opens_step(Nat.is_le(Nat.add(sz, c), cap), it, its, sz, cap, rec, c, rest,
        run_opens(rest, cap, it, List.append(&2, S.Item, its, [S.Shard.whole(rec)]), Nat.add(sz, c)))

# packing on from any open shard opens with what it holds
def run_first(
  +ys: List<&2, R.Record>,
  +cap: Nat,
  its: List<&2, S.Item>,
  +sz: Nat
) -> opens(S.Shard.run(ys, cap, S.Open{its, sz}), its):
  match its:
    case Nil{}:
      opens_nil(S.Shard.run(ys, cap, S.Open{[], sz}), M6.run_more(ys, cap, S.Open{[], sz}))
    case Con{+it, +rest}:
      run_opens(ys, cap, it, rest, sz)

# --- labels ---

# the lines of items and of more are the lines of both
law lines_app:
  for its: List<&2, S.Item>
  for +more: List<&2, S.Item>
  {S.Shard.lines(List.append(&2, S.Item, its, more))
    == List.append(&2, S.Shard.Line(), S.Shard.lines(its), S.Shard.lines(more))
    : List<&2, S.Shard.Line()>}

def lines_app(its, more):
  match its:
    case Nil{}:
      {==}
    case Con{S.Item{+rec, +from, +upto}, +rest}:
      +own = S.Shard.pairs(rec, S.Shard.item.paras(S.Item{rec, from, upto}))
      %Equal.sym(List<&2, S.Shard.Line()>, S.Shard.lines(List.append(&2, S.Item, rest, more)),
        List.append(&2, S.Shard.Line(), S.Shard.lines(rest), S.Shard.lines(more)), lines_app(rest, more))
        : {List.append(&2, S.Shard.Line(), own, _)
          == List.append(&2, S.Shard.Line(), List.append(&2, S.Shard.Line(), own, S.Shard.lines(rest)),
            S.Shard.lines(more)) : List<&2, S.Shard.Line()>}
      Equal.sym(List<&2, S.Shard.Line()>,
        List.append(&2, S.Shard.Line(), List.append(&2, S.Shard.Line(), own, S.Shard.lines(rest)),
          S.Shard.lines(more)),
        List.append(&2, S.Shard.Line(), own,
          List.append(&2, S.Shard.Line(), S.Shard.lines(rest), S.Shard.lines(more))),
        M6.lapp_assoc(S.Shard.Line(), own, S.Shard.lines(rest), S.Shard.lines(more)))

# the labels of lines open those of the lines and more, one line back
def labels_open.up(
  +l: S.Shard.Label(),
  -rest: List<&2, S.Shard.Line()>,
  -ms: List<&2, S.Shard.Line()>,
  -idx: U32,
  h: starts(S.Shard.labels.go(List.append(&2, S.Shard.Line(), rest, ms), idx), S.Shard.labels.go(rest, idx))
) -> Exists(List<&2, S.Shard.Label()>, more =>
  {l <> S.Shard.labels.go(List.append(&2, S.Shard.Line(), rest, ms), idx)
    == List.append(&2, S.Shard.Label(), l <> S.Shard.labels.go(rest, idx), more) : List<&2, S.Shard.Label()>}):
  match h:
    case (+more, e):
      (more, Equal.cong(List<&2, S.Shard.Label()>, List<&2, S.Shard.Label()>, x => l <> x,
        S.Shard.labels.go(List.append(&2, S.Shard.Line(), rest, ms), idx),
        List.append(&2, S.Shard.Label(), S.Shard.labels.go(rest, idx), more), e))

# the labels of lines open those of the lines and more
def labels_open(
  ls: List<&2, S.Shard.Line()>,
  +ms: List<&2, S.Shard.Line()>,
  +idx: U32
) -> Exists(List<&2, S.Shard.Label()>, more =>
  {S.Shard.labels.go(List.append(&2, S.Shard.Line(), ls, ms), idx)
    == List.append(&2, S.Shard.Label(), S.Shard.labels.go(ls, idx), more) : List<&2, S.Shard.Label()>}):
  match ls:
    case Nil{}:
      (S.Shard.labels.go(ms, idx), {==})
    case Con{(R.Record{+id, _ts, _src, _au, _th, _pa, _ps, _ptr}, P.Para{+n, _s, _e, _t}), +rest}:
      labels_open.up((S.Shard.label(idx), (id, n)), rest, ms, U32.inc(idx), labels_open(rest, ms, U32.inc(idx)))

# --- the shards a question finds ---

# the shard a question began with is found by its number, its labels first
def stays(
  +a: List<&2, S.Shard>,
  +t: S.Shard,
  +new: List<&2, S.Shard>,
  j: Nat,
  done: Bool,
  +sh: S.Shard
) -> Type:
  Exists(S.Shard, at => Exists(List<&2, S.Shard.Label()>, more =>
    Pair({Laws.found(Laws.during(a, t, new, j, done), Laws.num(sh)) == Some{at} : Maybe<&2, S.Shard>},
      {S.Shard.labels(at) == List.append(&2, S.Shard.Label(), S.Shard.labels(sh), more)
        : List<&2, S.Shard.Label()>})))

# a shard's labels are its first labels
def labels_own(
  sh: S.Shard
) -> {S.Shard.labels(sh) == List.append(&2, S.Shard.Label(), S.Shard.labels(sh), []) : List<&2, S.Shard.Label()>}:
  Equal.sym(List<&2, S.Shard.Label()>, List.append(&2, S.Shard.Label(), S.Shard.labels(sh), []),
    S.Shard.labels(sh), M4.lapp_nil(S.Shard.Label(), S.Shard.labels(sh)))

# a frozen shard is found in its file, whatever files follow, when the tail
# has another number
def stays_file(
  +a: List<&2, S.Shard>,
  +sh: S.Shard,
  +hs: Laws.among(sh, a),
  +ys: List<&2, S.Shard>,
  +tail: S.Shard,
  ha: {Laws.apart(a) == True{} : Bool},
  ht: {K.Packed.is(tail, Laws.num(sh)) == False{} : Bool}
) -> {Laws.found(Laws.Files{List.append(&2, S.Shard, a, ys), tail}, Laws.num(sh)) == Some{sh} : Maybe<&2, S.Shard>}:
  %Equal.sym(Bool, K.Packed.is(tail, Laws.num(sh)), False{}, ht)
    : {Laws.file.if(_, tail, Laws.file(Laws.num(sh), List.append(&2, S.Shard, a, ys))) == Some{sh}
      : Maybe<&2, S.Shard>}
  file_at(a, sh, hs, ys, ha)

# a frozen shard stays, the new shards being h and t
def stays_frozen(
  +a: List<&2, S.Shard>,
  +tail: S.Shard,
  +h: S.Shard,
  +t: List<&2, S.Shard>,
  j: Nat,
  done: Bool,
  +sh: S.Shard,
  +hs: Laws.among(sh, a),
  +hn: {Laws.num(h) == Laws.num(tail) : U32},
  +ha: {Laws.apart(List.append(&2, S.Shard, a, h <> t)) == True{} : Bool}
) -> stays(a, tail, h <> t, j, done, sh):
  match done:
    case False{}:
      (sh, ([], (stays_file(a, sh, hs, List.take(&2, S.Shard, D1.frozen(h <> t), j), tail,
          apart_l(a, h <> t, ha),
          is_apart(sh, tail,
            (%hn : {K.Packed.is(sh, _) == False{} : Bool}
            cross(a, sh, hs, h <> t, h, Inl{{==}}, ha)))),
        labels_own(sh))))
    case True{}:
      (sh, ([], (stays_file(a, sh, hs, D1.frozen(h <> t), D2.final(t, h),
          apart_l(a, h <> t, ha),
          is_apart(sh, D2.final(t, h), cross(a, sh, hs, h <> t, D2.final(t, h), final_in(t, h), ha))),
        labels_own(sh))))

# the shard packing went on from, found when all is written: its labels
# open those of the first shard h it gave, the tail when nothing froze, else
# frozen
def tail_found(
  +a: List<&2, S.Shard>,
  +k: U32,
  +its: List<&2, S.Item>,
  +sz: Nat,
  +rest: List<&2, S.Open>,
  +ha: {Laws.apart(List.append(&2, S.Shard, a, S.Shard.number(S.Open{its, sz} <> rest, k))) == True{} : Bool}
) -> {Laws.found(Laws.Files{List.append(&2, S.Shard, a, D1.frozen(S.Shard.number(S.Open{its, sz} <> rest, k))),
    D2.final(S.Shard.number(rest, U32.inc(k)), S.Shard.make(k, S.Open{its, sz}, S.Shard.more(rest)))}, k)
  == Some{S.Shard.make(k, S.Open{its, sz}, S.Shard.more(rest))} : Maybe<&2, S.Shard>}:
  match rest:
    case Nil{}:
      %Equal.sym(Bool, U32.is_eq(k, k), True{}, u32_refl(k))
        : {Laws.file.if(_, S.Shard.make(k, S.Open{its, sz}, False{}),
          Laws.file(k, List.append(&2, S.Shard, a, []))) == Some{S.Shard.make(k, S.Open{its, sz}, False{})}
          : Maybe<&2, S.Shard>}
      {==}
    case Con{+g, +gs}:
      +h = S.Shard.make(k, S.Open{its, sz}, True{})
      +t = S.Shard.number(g <> gs, U32.inc(k))
      +last = D2.final(t, h)
      +hb = apart_r(a, h <> t, ha)
      %Equal.sym(Bool, K.Packed.is(last, k), False{},
        is_apart(h, last, differs_in(h, t, last,
          final_in(S.Shard.number(gs, U32.inc(U32.inc(k))), S.Shard.make(U32.inc(k), g, S.Shard.more(gs))),
          M2.and_l(Laws.differs(h, t), Laws.apart(t), hb))))
        : {Laws.file.if(_, last, Laws.file(k, List.append(&2, S.Shard, a, h <> D1.frozen(t)))) == Some{h}
          : Maybe<&2, S.Shard>}
      %Equal.sym(Maybe<&2, S.Shard>, Laws.file(k, List.append(&2, S.Shard, a, h <> D1.frozen(t))),
        Laws.file(k, h <> D1.frozen(t)),
        file_skip(a, h <> t, h, Inl{{==}}, h <> D1.frozen(t), ha))
        : {_ == Some{h} : Maybe<&2, S.Shard>}
      %Equal.sym(Bool, U32.is_eq(k, k), True{}, u32_refl(k))
        : {Laws.file.if(_, h, Laws.file(k, D1.frozen(t))) == Some{h} : Maybe<&2, S.Shard>}
      {==}

# the tail stays once all is written: what is found has its labels first
def stays_grown(
  +a: List<&2, S.Shard>,
  +k: U32,
  +its: List<&2, S.Item>,
  +srcs: List<&2, String>,
  +chars: U32,
  +fz: Bool,
  +more: List<&2, S.Item>,
  +sz: Nat,
  +rest: List<&2, S.Open>,
  j: Nat,
  hl: starts(S.Shard.labels.go(lines_of(its, more), 1), S.Shard.labels.go(S.Shard.lines(its), 1)),
  ha: numbered_apart(a, its, more, sz, rest, k)
) -> stays(a, S.Shard{k, its, srcs, chars, fz},
  S.Shard.number(S.Open{List.append(&2, S.Item, its, more), sz} <> rest, k), j, True{},
  S.Shard{k, its, srcs, chars, fz}):
  match hl:
    case (+ls, el):
      +all = List.append(&2, S.Item, its, more)
      (S.Shard.make(k, S.Open{all, sz}, S.Shard.more(rest)), (ls, (
        tail_found(a, k, all, sz, rest, ha),
        (%Equal.sym(List<&2, S.Shard.Line()>, S.Shard.lines(all),
          List.append(&2, S.Shard.Line(), S.Shard.lines(its), S.Shard.lines(more)), lines_app(its, more))
          : {S.Shard.labels.go(_, 1)
            == List.append(&2, S.Shard.Label(), S.Shard.labels.go(S.Shard.lines(its), 1), ls)
            : List<&2, S.Shard.Label()>}
        el))))

# the tail stays, its items opening those of the first shard of the packing
# that went on from it
def stays_tail(
  +a: List<&2, S.Shard>,
  +k: U32,
  +its: List<&2, S.Item>,
  +srcs: List<&2, String>,
  +chars: U32,
  +fz: Bool,
  +more: List<&2, S.Item>,
  +sz: Nat,
  +rest: List<&2, S.Open>,
  j: Nat,
  done: Bool,
  ha: numbered_apart(a, its, more, sz, rest, k)
) -> stays(a, S.Shard{k, its, srcs, chars, fz},
  S.Shard.number(S.Open{List.append(&2, S.Item, its, more), sz} <> rest, k), j, done,
  S.Shard{k, its, srcs, chars, fz}):
  match done:
    case False{}:
      +t = {S.Shard{k, its, srcs, chars, fz} : S.Shard}
      +new = S.Shard.number(S.Open{List.append(&2, S.Item, its, more), sz} <> rest, k)
      (t, ([], (
        (%Equal.sym(Bool, U32.is_eq(k, k), True{}, u32_refl(k))
          : {Laws.file.if(_, t, Laws.file(k, List.append(&2, S.Shard, a,
            List.take(&2, S.Shard, D1.frozen(new), j)))) == Some{t} : Maybe<&2, S.Shard>}
        {==}),
        labels_own(t))))
    case True{}:
      stays_grown(a, k, its, srcs, chars, fz, more, sz, rest, j,
        labels_open(S.Shard.lines(its), S.Shard.lines(more), 1), ha)

# every shard stays, whichever of the old shards it is
def stays_either(
  +a: List<&2, S.Shard>,
  +k: U32,
  +its: List<&2, S.Item>,
  +srcs: List<&2, String>,
  +chars: U32,
  +fz: Bool,
  +more: List<&2, S.Item>,
  +sz: Nat,
  +rest: List<&2, S.Open>,
  j: Nat,
  done: Bool,
  +sh: S.Shard,
  hs: Either<&2, &2, Laws.among(sh, a), Laws.among(sh, [S.Shard{k, its, srcs, chars, fz}])>,
  ha: numbered_apart(a, its, more, sz, rest, k)
) -> stays(a, S.Shard{k, its, srcs, chars, fz},
  S.Shard.number(S.Open{List.append(&2, S.Item, its, more), sz} <> rest, k), j, done, sh):
  match hs:
    case Inl{h}:
      stays_frozen(a, S.Shard{k, its, srcs, chars, fz},
        S.Shard.make(k, S.Open{List.append(&2, S.Item, its, more), sz}, S.Shard.more(rest)),
        S.Shard.number(rest, U32.inc(k)), j, done, sh, h, {==}, ha)
    case Inr{Inl{e}}:
      %Equal.sym(S.Shard, sh, S.Shard{k, its, srcs, chars, fz}, e)
        : stays(a, S.Shard{k, its, srcs, chars, fz},
          S.Shard.number(S.Open{List.append(&2, S.Item, its, more), sz} <> rest, k), j, done, _)
      stays_tail(a, k, its, srcs, chars, fz, more, sz, rest, j, done, ha)
    case Inr{Inr{no}}:
      Empty.absurd(stays(a, S.Shard{k, its, srcs, chars, fz},
        S.Shard.number(S.Open{List.append(&2, S.Item, its, more), sz} <> rest, k), j, done, sh), no)

# every shard stays while the shards got are written, which open with the
# tail's items
def stays_got(
  +a: List<&2, S.Shard>,
  +k: U32,
  +its: List<&2, S.Item>,
  +srcs: List<&2, String>,
  +chars: U32,
  +fz: Bool,
  +got: List<&2, S.Open>,
  j: Nat,
  done: Bool,
  +sh: S.Shard,
  hs: Either<&2, &2, Laws.among(sh, a), Laws.among(sh, [S.Shard{k, its, srcs, chars, fz}])>,
  ho: opens(got, its),
  ha: {Laws.apart(List.append(&2, S.Shard, a, S.Shard.number(got, k))) == True{} : Bool}
) -> stays(a, S.Shard{k, its, srcs, chars, fz}, S.Shard.number(got, k), j, done, sh):
  match ho:
    case (+more, (+sz, (+rest, eq))):
      +e = {eq : {got == S.Open{List.append(&2, S.Item, its, more), sz} <> rest : List<&2, S.Open>}}
      %Equal.sym(List<&2, S.Open>, got, S.Open{List.append(&2, S.Item, its, more), sz} <> rest, e)
        : stays(a, S.Shard{k, its, srcs, chars, fz}, S.Shard.number(_, k), j, done, sh)
      stays_either(a, k, its, srcs, chars, fz, more, sz, rest, j, done, sh, hs,
        (%e : {Laws.apart(List.append(&2, S.Shard, a, S.Shard.number(_, k))) == True{} : Bool}
        ha))

# every shard stays while records ys are packed after the tail
def stays_extend(
  +cap: U32,
  +ys: List<&2, R.Record>,
  +a: List<&2, S.Shard>,
  t: S.Shard,
  j: Nat,
  done: Bool,
  +sh: S.Shard,
  hs: Either<&2, &2, Laws.among(sh, a), Laws.among(sh, [t])>,
  ha: {Laws.apart(List.append(&2, S.Shard, a, S.Shard.extend(cap, t, ys))) == True{} : Bool}
) -> stays(a, t, S.Shard.extend(cap, t, ys), j, done, sh):
  match t:
    case S.Shard{+k, +its, +srcs, +chars, +fz}:
      stays_got(a, k, its, srcs, chars, fz,
        S.Shard.run(ys, U32.to_nat(cap), S.Open{its, S.Shard.size(its)}), j, done, sh, hs,
        run_first(ys, U32.to_nat(cap), its, S.Shard.size(its)), ha)

# --- packing's shards ---

# packing gives its frozen shards, then its tail
law pack_parts:
  for +cap: U32
  for +xs: List<&2, R.Record>
  {S.Shard.pack(cap, 1, xs) == List.append(&2, S.Shard, D1.frozen(S.Shard.pack(cap, 1, xs)),
    [D2.final(S.Shard.pack(cap, 1, xs), Laws.none())]) : List<&2, S.Shard>}

def pack_parts(cap, xs):
  +c = U32.to_nat(cap)
  +st = {S.Open{[], 0n} : S.Open}
  +es = M6.packed(xs, c, st)
  +f = M5.opened(xs, c, st)
  %Equal.sym(List<&2, S.Open>, S.Shard.run(xs, c, st), List.append(&2, S.Open, es, [f]), M5.run_eq(xs, c, st))
    : {S.Shard.number(_, 1) == List.append(&2, S.Shard, D1.frozen(S.Shard.number(_, 1)),
      [D2.final(S.Shard.number(_, 1), Laws.none())]) : List<&2, S.Shard>}
  %Equal.sym(List<&2, S.Shard>, D1.frozen(S.Shard.number(List.append(&2, S.Open, es, [f]), 1)),
    M5.froze(es, 1), M5.num_fin(es, f, 1))
    : {S.Shard.number(List.append(&2, S.Open, es, [f]), 1) == List.append(&2, S.Shard, _,
      [D2.final(S.Shard.number(List.append(&2, S.Open, es, [f]), 1), Laws.none())]) : List<&2, S.Shard>}
  %Equal.sym(S.Shard, D2.final(S.Shard.number(List.append(&2, S.Open, es, [f]), 1), Laws.none()),
    S.Shard.make(M1.after(es, 1), f, False{}), P1.final_number(es, f, 1, Laws.none()))
    : {S.Shard.number(List.append(&2, S.Open, es, [f]), 1) == List.append(&2, S.Shard, M5.froze(es, 1),
      [_]) : List<&2, S.Shard>}
  M5.num_app(es, [f], 1, {==})

# laws/QuestionsRunWhileIngestWrites.bend: a shard is found by its number at every step of a put
def Laws.labels_stay(cap, xs, ys, j, done, sh, hs, ha):
  +a = D1.frozen(S.Shard.pack(cap, 1, xs))
  +t = D2.final(S.Shard.pack(cap, 1, xs), Laws.none())
  stays_extend(cap, ys, a, t, j, done, sh,
    among_split(a, [t], sh, (%pack_parts(cap, xs) : Laws.among(sh, _) hs)), ha)

# --- the sizes ---

# the sizes of frozen shards and more are theirs and the sizes of more
law frozen_app:
  for ss: List<&2, S.Shard>
  for +more: List<&2, S.Shard>
  {K.Packed.frozen(List.append(&2, S.Shard, D1.frozen(ss), more))
    == List.append(&2, K.Sz, K.Packed.frozen(ss), K.Packed.frozen(more)) : List<&2, K.Sz>}

def frozen_app(ss, more):
  match ss:
    case Nil{}:
      {==}
    case Con{S.Shard{+n, +its, +srcs, +chars, True{}}, +rest}:
      Equal.cong(List<&2, K.Sz>, List<&2, K.Sz>,
        x => K.Packed.size(S.Shard{n, its, srcs, chars, True{}}) <> x,
        K.Packed.frozen(List.append(&2, S.Shard, D1.frozen(rest), more)),
        List.append(&2, K.Sz, K.Packed.frozen(rest), K.Packed.frozen(more)), frozen_app(rest, more))
    case Con{S.Shard{+n, +its, +srcs, +chars, False{}}, +rest}:
      frozen_app(rest, more)

# the tail's size among frozen shards and more is that among more
law open_app:
  for ss: List<&2, S.Shard>
  for +more: List<&2, S.Shard>
  {K.Packed.open(List.append(&2, S.Shard, D1.frozen(ss), more)) == K.Packed.open(more) : K.Sz}

def open_app(ss, more):
  match ss:
    case Nil{}:
      {==}
    case Con{S.Shard{+n, +its, +srcs, +chars, True{}}, +rest}:
      open_app(rest, more)
    case Con{S.Shard{+n, +its, +srcs, +chars, False{}}, +rest}:
      open_app(rest, more)

# laws/QuestionsRunWhileIngestWrites.bend: the sizes kept and those of a batch are the whole's
def Laws.set_extends(cap, _before, covered, swap, xs, ys, hc):
  +old = S.Shard.pack(cap, 1, xs)
  +ext = S.Shard.extend(cap, D2.final(old, Laws.none()), ys)
  %Equal.sym(List<&2, S.Shard>, S.Shard.pack(cap, 1, List.append(&2, R.Record, xs, ys)),
    List.append(&2, S.Shard, D1.frozen(old), ext), EP.extend_pack(cap, 1, xs, ys, hc))
    : {K.Held{covered, swap, List.append(&2, K.Sz, K.Packed.frozen(old), K.Packed.frozen(ext)), K.Packed.open(ext)}
      == K.Held{covered, swap, K.Packed.frozen(_), K.Packed.open(_)} : K.Held}
  %Equal.sym(List<&2, K.Sz>, K.Packed.frozen(List.append(&2, S.Shard, D1.frozen(old), ext)),
    List.append(&2, K.Sz, K.Packed.frozen(old), K.Packed.frozen(ext)), frozen_app(old, ext))
    : {K.Held{covered, swap, List.append(&2, K.Sz, K.Packed.frozen(old), K.Packed.frozen(ext)), K.Packed.open(ext)}
      == K.Held{covered, swap, _, K.Packed.open(List.append(&2, S.Shard, D1.frozen(old), ext))} : K.Held}
  %Equal.sym(K.Sz, K.Packed.open(List.append(&2, S.Shard, D1.frozen(old), ext)), K.Packed.open(ext),
    open_app(old, ext))
    : {K.Held{covered, swap, List.append(&2, K.Sz, K.Packed.frozen(old), K.Packed.frozen(ext)), K.Packed.open(ext)}
      == K.Held{covered, swap, List.append(&2, K.Sz, K.Packed.frozen(old), K.Packed.frozen(ext)), _} : K.Held}
  {==}

# laws/QuestionsRunWhileIngestWrites.bend: the frozen sizes stay ahead of a batch's
def Laws.sizes_stay(st, _covered, ss):
  match st:
    case K.Held{_c, _swap, frozen, _tail}:
      (K.Packed.frozen(ss), {==})

# --- a source packed again ---

# a number equals itself
law num_same:
  for +a: U32
  {U32.is_eq(a, a) == True{} : Bool}

def num_same(a):
  match a:
    case U32{+w}:
      %Equal.sym(Cmp, Word.cmp(32n, w, w), EQ{}, M6.word_refl(32n, w))
        : {Cmp.is_eq(_) == True{} : Bool}
      {==}

# the swap a set names is the one it names after any steps
law swap_after:
  for steps: List<&2, Laws.Step>
  for +st: K.Held
  {K.Packed.swap(Some{Laws.after(steps, st)}) == K.Packed.swap(Some{st}) : U32}

def swap_after(steps, st):
  match steps st:
    case Nil{} _:
      {==}
    case Con{Laws.Packs{covered, ss}, rest} K.Held{_c, +swap, frozen, _t}:
      swap_after(rest, K.Packed.set(covered, swap, frozen, ss))
    case Con{Laws.Mends{covered, szs, sh}, rest} K.Held{_c, +swap, _f, _t}:
      swap_after(rest, K.Packed.set(covered, swap, szs, [sh]))

# laws/QuestionsRunWhileIngestWrites.bend: a source packed on is the same one
def Laws.packed_on_same(steps, st):
  %Equal.sym(U32, K.Packed.swap(Some{Laws.after(steps, st)}), K.Packed.swap(Some{st}), swap_after(steps, st))
    : {U32.is_eq(_, K.Packed.swap(Some{st})) == True{} : Bool}
  num_same(K.Packed.swap(Some{st}))

# laws/QuestionsRunWhileIngestWrites.bend: one packed again is another
def Laws.swap_seen(steps, covered, ss, swap, h):
  +st = K.Packed.again(covered, ss)
  %Equal.sym(U32, K.Packed.swap(Some{Laws.after(steps, st)}), covered, swap_after(steps, st))
    : {U32.is_eq(_, swap) == False{} : Bool}
  h

# laws/QuestionsRunWhileIngestWrites.bend: a directory that names no set is another
def Laws.unnamed_seen(_swap, h):
  h

# --- one look after the last shard was read ---

# the type of what is there, for what is
def some_only(got: Maybe<&2, S.Shard>) -> Data:
  match got:
    case None{}:
      Unit
    case Some{_sh}:
      Empty

# nothing is no shard
def none_some(-sh: S.Shard, e: {None{} == Some{sh} : Maybe<&2, S.Shard>}) -> Empty:
  %e : some_only(_)
  Unit{}

# the set after two lists of turns is that after the second from that after
# the first
def turned_app(
  before: List<&2, Laws.Turn>,
  -later: List<&2, Laws.Turn>,
  st: K.Held
) -> {Laws.turned(List.append(&2, Laws.Turn, before, later), st)
  == Laws.turned(later, Laws.turned(before, st)) : K.Held}:
  match before:
    case Nil{}:
      {==}
    case Con{Laws.Goes{step}, rest}:
      turned_app(rest, later, Laws.after([step], st))
    case Con{Laws.Again{covered, ss}, rest}:
      turned_app(rest, later, K.Packed.again(covered, ss))

# no turn of the second of two lists has the batch when none of both has it
def others_later(
  before: List<&2, Laws.Turn>,
  +later: List<&2, Laws.Turn>,
  +swap: U32,
  h: {Laws.others(List.append(&2, Laws.Turn, before, later), swap) == True{} : Bool}
) -> {Laws.others(later, swap) == True{} : Bool}:
  match before:
    case Nil{}:
      h
    case Con{Laws.Goes{_step}, rest}:
      others_later(rest, later, swap, h)
    case Con{Laws.Again{+covered, _ss}, +rest}:
      others_later(rest, later, swap, M2.and_r(Bool.not(U32.is_eq(covered, swap)),
        Laws.others(List.append(&2, Laws.Turn, rest, later), swap), h))

# a set that names another swap names another after any turns none of which
# has that swap
def stays_other(
  turns: List<&2, Laws.Turn>,
  +st: K.Held,
  +swap: U32,
  +hn: {Laws.others(turns, swap) == True{} : Bool},
  h: {K.Packed.still(Some{st}, swap) == False{} : Bool}
) -> {K.Packed.still(Some{Laws.turned(turns, st)}, swap) == False{} : Bool}:
  match turns:
    case Nil{}:
      h
    case Con{Laws.Goes{+step}, rest}:
      stays_other(rest, Laws.after([step], st), swap, hn,
        %Equal.sym(U32, K.Packed.swap(Some{Laws.after([step], st)}), K.Packed.swap(Some{st}), swap_after([step], st))
          : {U32.is_eq(_, swap) == False{} : Bool}
        h)
    case Con{Laws.Again{+covered, +ss}, +rest}:
      stays_other(rest, K.Packed.again(covered, ss), swap,
        M2.and_r(Bool.not(U32.is_eq(covered, swap)), Laws.others(rest, swap), hn),
        M3.not_t(U32.is_eq(covered, swap), M2.and_l(Bool.not(U32.is_eq(covered, swap)), Laws.others(rest, swap), hn)))

# kept_read, by whether the set after the turns before names the swap
def kept_read.go(
  c: Bool,
  +mid: K.Held,
  +later: List<&2, Laws.Turn>,
  +swap: U32,
  got: Maybe<&2, S.Shard>,
  -sh: S.Shard,
  hn: {Laws.others(later, swap) == True{} : Bool},
  hk: {K.Packed.kept(got, swap, Some{Laws.turned(later, mid)}) == Some{sh} : Maybe<&2, S.Shard>},
  e: {K.Packed.still(Some{mid}, swap) == c : Bool}
) -> {c == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, none_some(sh,
        %stays_other(later, mid, swap, hn, e)
          : {Bool.pick(Maybe<&2, S.Shard>, _, got, None{}) == Some{sh} : Maybe<&2, S.Shard>}
        hk))

# laws/QuestionsRunWhileIngestWrites.bend: a shard kept by the last look was
# read of the source the question began with
def Laws.kept_read(before, later, st, got, sh, hn, hk):
  +swap = K.Packed.swap(Some{st})
  +mid = Laws.turned(before, st)
  kept_read.go(K.Packed.still(Some{mid}, swap), mid, later, swap, got, sh, others_later(before, later, swap, hn),
    %turned_app(before, later, st) : {K.Packed.kept(got, swap, Some{_}) == Some{sh} : Maybe<&2, S.Shard>}
    hk, {==})

# laws/QuestionsRunWhileIngestWrites.bend: a shard of a source packed on is kept
def Laws.kept_on(steps, st, got):
  %Equal.sym(Bool, K.Packed.still(Some{Laws.after(steps, st)}, K.Packed.swap(Some{st})), True{},
    Laws.packed_on_same(steps, st))
    : {Bool.pick(Maybe<&2, S.Shard>, _, got, None{}) == got : Maybe<&2, S.Shard>}
  {==}

# --- shards that went ---

# laws/QuestionsRunWhileIngestWrites.bend: a read of a shard that is gone failed
def Laws.gone_failed(gone, rd, h):
  match rd:
    case Rd.Read{+shard, +inst, +labels, +ranks, +ok, +why, +pn, +pm, +cn, +ms}:
      %Equal.sym(Bool, Rd.Read.has(shard, gone), True{}, h)
        : {Rd.Read.ok(Rd.Read.gone.if(_, Rd.Read{shard, inst, labels, ranks, ok, why, pn, pm, cn, ms}))
          == False{} : Bool}
      {==}

# laws/QuestionsRunWhileIngestWrites.bend: any other read is as it was
def Laws.gone_others(gone, rd, h):
  %Equal.sym(Bool, Rd.Read.has(Rd.Read.shard(rd), gone), False{}, h)
    : {Rd.Read.gone.if(_, rd) == rd : Rd.Read}
  {==}

# laws/QuestionsRunWhileIngestWrites.bend: a run with a shard gone exits 1
def Laws.gone_code(gone, rd, rest, h):
  %Equal.sym(Bool, Rd.Read.ok(Rd.Read.gone.one(gone, rd)), False{}, Laws.gone_failed(gone, rd, h))
    : {Rd.Read.code.if(_, _u => Rd.Read.code(Rd.Read.gone(rest, gone))) == 1 : U32}
  {==}

# --- the log's batches left ---

# laws/QuestionsRunWhileIngestWrites.bend: with a batch packed a read goes on
def Laws.ready_packed(chars, mark, left, h):
  +why = String.concat(["nothing is packed into ", U32.show(chars), "-character shards yet, and the log holds ",
    U32.show(left), Bool.pick(String, U32.is_eq(left, 1), " batch", " batches"), "; run episteme ingest"])
  %Equal.sym(Bool, U32.is_eq(mark, 0), False{}, h)
    : {Bool.pick(Result<&2, &2, String, U32>, Bool.and(_, Bool.not(U32.is_eq(left, 0))), Fail{why}, Done{left})
      == Done{left} : Result<&2, &2, String, U32>}
  {==}

# laws/QuestionsRunWhileIngestWrites.bend: an empty store is read
def Laws.ready_empty(chars):
  {==}

# laws/QuestionsRunWhileIngestWrites.bend: a log of which nothing is packed is refused
def Laws.ready_unpacked(chars, left, h):
  +why = String.concat(["nothing is packed into ", U32.show(chars), "-character shards yet, and the log holds ",
    U32.show(left), Bool.pick(String, U32.is_eq(left, 1), " batch", " batches"), "; run episteme ingest"])
  (why,
    %Equal.sym(Bool, U32.is_eq(left, 0), False{}, h)
      : {Bool.pick(Result<&2, &2, String, U32>, Bool.not(_), Fail{why}, Done{left}) == Fail{why}
        : Result<&2, &2, String, U32>}
    {==})

# texts joined, the second not empty, are not empty
def cat_some(
  a: String,
  -b: String,
  -rest: List<&2, String>,
  hb: {String.is_empty(String.concat(b <> rest)) == False{} : Bool}
) -> {String.is_empty(String.concat(a <> b <> rest)) == False{} : Bool}:
  match a:
    case SNil{}:
      hb
    case SCon{_c, _t}:
      {==}

# the line of one batch or of more is not empty
def left_some(
  one: Bool,
  +left: U32
) -> {String.is_empty(Bool.pick(String, one, "1 log batch is not packed yet, and what it holds may be missing here: an ingest is packing it, or run episteme ingest", String.concat([U32.show(left), " log batches are not packed yet, and what they hold may be missing here: ", "an ingest is packing them, or run episteme ingest"]))) == False{} : Bool}:
  match one:
    case True{}:
      {==}
    case False{}:
      cat_some(U32.show(left), " log batches are not packed yet, and what they hold may be missing here: ",
        ["an ingest is packing them, or run episteme ingest"], {==})

# laws/QuestionsRunWhileIngestWrites.bend: with batches left the line is not empty
def Laws.left_said(left, h):
  +rest = Bool.pick(String, U32.is_eq(left, 1),
    "1 log batch is not packed yet, and what it holds may be missing here: an ingest is packing it, or run episteme ingest",
    String.concat([U32.show(left),
      " log batches are not packed yet, and what they hold may be missing here: ",
      "an ingest is packing them, or run episteme ingest"]))
  %Equal.sym(Bool, U32.is_eq(left, 0), False{}, h)
    : {String.is_empty(Bool.pick(String, _, "", rest)) == False{} : Bool}
  left_some(U32.is_eq(left, 1), left)

# laws/QuestionsRunWhileIngestWrites.bend: with none left there is no line
def Laws.left_none(u):
  {==}

# laws/QuestionsRunWhileIngestWrites.bend: the lines of one batch and of three
def Laws.left_example(u):
  {==}

# laws/QuestionsRunWhileIngestWrites.bend: a sizes file reads back as its set
def Laws.sizes_example(u):
  {==}

# laws/QuestionsRunWhileIngestWrites.bend: a sizes file of before it held a set
def Laws.old_sizes_example(u):
  {==}

# --- labels of what came later ---

# one more label a reader ranked, kept or dropped with its rank
def seen_ranked.step(
  late: Bool,
  label: String,
  rank: U32,
  rest: List<&2, Laws.Named>
) -> {Rd.Read.without.put(late, label, [rank], (Laws.labels(rest), Laws.ranks(rest)))
    == (Laws.labels(Laws.early.if(late, Laws.Named{label, rank}, rest)),
      Laws.ranks(Laws.early.if(late, Laws.Named{label, rank}, rest))) : List<&2, String> & List<&2, U32>}:
  match late:
    case False{}:
      {==}
    case True{}:
      {==}

# laws/QuestionsRunWhileIngestWrites.bend: the labels of what came later are dropped with their ranks
def Laws.seen_ranked(late, ps):
  match ps:
    case Nil{}:
      {==}
    case Con{+nm, +rest}:
      match nm:
        case Laws.Named{+label, +rank}:
          %Equal.sym(List<&2, String> & List<&2, U32>, Rd.Read.without.go(Laws.labels(rest), Laws.ranks(rest), late),
            (Laws.labels(Laws.early(rest, late)), Laws.ranks(Laws.early(rest, late))), Laws.seen_ranked(late, rest))
            : {Rd.Read.without.put(E.Excerpt.known(label, late), label, [rank], _)
              == (Laws.labels(Laws.early(Laws.Named{label, rank} <> rest, late)),
                Laws.ranks(Laws.early(Laws.Named{label, rank} <> rest, late))) : List<&2, String> & List<&2, U32>}
          seen_ranked.step(E.Excerpt.known(label, late), label, rank, Laws.early(rest, late))

# one more label of a reader that gave no ranks, kept or dropped
def seen_unranked.step(
  late: Bool,
  label: String,
  rank: U32,
  rest: List<&2, Laws.Named>
) -> {Rd.Read.without.put(late, label, [], (Laws.labels(rest), []))
    == (Laws.labels(Laws.early.if(late, Laws.Named{label, rank}, rest)), []) : List<&2, String> & List<&2, U32>}:
  match late:
    case False{}:
      {==}
    case True{}:
      {==}

# laws/QuestionsRunWhileIngestWrites.bend: and those of a reader that gave no ranks
def Laws.seen_unranked(late, ps):
  match ps:
    case Nil{}:
      {==}
    case Con{+nm, +rest}:
      match nm:
        case Laws.Named{+label, +rank}:
          %Equal.sym(List<&2, String> & List<&2, U32>, Rd.Read.without.go(Laws.labels(rest), [], late),
            (Laws.labels(Laws.early(rest, late)), []), Laws.seen_unranked(late, rest))
            : {Rd.Read.without.put(E.Excerpt.known(label, late), label, [], _)
              == (Laws.labels(Laws.early(Laws.Named{label, rank} <> rest, late)), [])
              : List<&2, String> & List<&2, U32>}
          seen_unranked.step(E.Excerpt.known(label, late), label, rank, Laws.early(rest, late))

# laws/QuestionsRunWhileIngestWrites.bend: an example
def Laws.seen_example(u):
  {==}

# --- the code's reading ---

# the tail when hit, and else what is in the file, both ways
def found_code.if(
  hit: Bool,
  +numbered: List<&2, S.Shard>,
  tail: S.Shard,
  +n: U32,
  text: String,
  h: {S.Shard.of_json(text) == Laws.file(n, numbered) : Maybe<&2, S.Shard>}
) -> {K.Packed.found.if(hit, tail, text) == Laws.file.if(hit, tail, Laws.file(n, numbered)) : Maybe<&2, S.Shard>}:
  match hit:
    case True{}:
      {==}
    case False{}:
      h

# laws/QuestionsRunWhileIngestWrites.bend: the code finds the shard the law
# says is found
def Laws.found_code(numbered, tail, n, text, h):
  found_code.if(K.Packed.is(tail, n), numbered, tail, n, text, h)

# --- how many labels a shard has ---

# as many labels as lines
def labels_len(
  ls: List<&2, S.Shard.Line()>,
  +idx: U32
) -> {List.length(&2, S.Shard.Label(), S.Shard.labels.go(ls, idx)) == List.length(&2, S.Shard.Line(), ls) : Nat}:
  match ls:
    case Nil{}:
      {==}
    case Con{(R.Record{_i, _t, _s, _a, _h, _p, _b, _r}, P.Para{_n, _f, _e, _x}), +rest}:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, S.Shard.Label(), S.Shard.labels.go(rest, U32.inc(idx))),
        List.length(&2, S.Shard.Line(), rest), labels_len(rest, U32.inc(idx)))

# as many lines as paragraphs
def pairs_len(
  -rec: R.Record,
  ps: List<&2, P.Para>
) -> {List.length(&2, S.Shard.Line(), S.Shard.pairs(rec, ps)) == List.length(&2, P.Para, ps) : Nat}:
  match ps:
    case Nil{}:
      {==}
    case Con{_pa, +rest}:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, S.Shard.Line(), S.Shard.pairs(rec, rest)),
        List.length(&2, P.Para, rest), pairs_len(rec, rest))

# the lines of items are as many as their paragraphs
def lines_len(
  its: List<&2, S.Item>
) -> {List.length(&2, S.Shard.Line(), S.Shard.lines(its)) == K.Packed.paras(its) : Nat}:
  match its:
    case Nil{}:
      {==}
    case Con{S.Item{+rec, +from, +upto}, +rest}:
      +ps = S.Shard.item.paras(S.Item{rec, from, upto})
      %Equal.sym(Nat, List.length(&2, S.Shard.Line(), List.append(&2, S.Shard.Line(), S.Shard.pairs(rec, ps),
        S.Shard.lines(rest))), Nat.add(List.length(&2, S.Shard.Line(), S.Shard.pairs(rec, ps)),
        List.length(&2, S.Shard.Line(), S.Shard.lines(rest))),
        M8.llen_app(S.Shard.Line(), S.Shard.pairs(rec, ps), S.Shard.lines(rest)))
        : {_ == Nat.add(List.length(&2, P.Para, ps), K.Packed.paras(rest)) : Nat}
      %pairs_len(rec, ps)
        : {Nat.add(List.length(&2, S.Shard.Line(), S.Shard.pairs(rec, ps)),
            List.length(&2, S.Shard.Line(), S.Shard.lines(rest))) == Nat.add(_, K.Packed.paras(rest)) : Nat}
      Equal.cong(Nat, Nat, x => Nat.add(List.length(&2, S.Shard.Line(), S.Shard.pairs(rec, ps)), x),
        List.length(&2, S.Shard.Line(), S.Shard.lines(rest)), K.Packed.paras(rest), lines_len(rest))

# laws/QuestionsRunWhileIngestWrites.bend: a shard's size says how many labels it has
def Laws.size_labels(sh):
  match sh:
    case S.Shard{_n, +items, _sources, _chars, _frozen}:
      Equal.cong(Nat, U32, x => U32.from_nat(x), K.Packed.paras(items),
        List.length(&2, S.Shard.Label(), S.Shard.labels.go(S.Shard.lines(items), 1)),
        Equal.sym(Nat, List.length(&2, S.Shard.Label(), S.Shard.labels.go(S.Shard.lines(items), 1)),
          K.Packed.paras(items), Equal.trans(Nat,
            List.length(&2, S.Shard.Label(), S.Shard.labels.go(S.Shard.lines(items), 1)),
            List.length(&2, S.Shard.Line(), S.Shard.lines(items)), K.Packed.paras(items),
            labels_len(S.Shard.lines(items), 1), lines_len(items))))
