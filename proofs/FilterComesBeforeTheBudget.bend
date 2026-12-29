# proofs of laws/FilterComesBeforeTheBudget.bend
import Base
import ../src/para.bend as P
import ../src/record.bend as R
import ../src/shard.bend as S
import ../src/filter.bend as F
import ../src/excerpt.bend as E
import ../src/read.bend as Rd
import ../src/rank.bend as Rk
import ../src/answer.bend as An
import ../laws/FilterComesBeforeTheBudget.bend as Laws
import ../laws/EachShardHasItsFirstRead.bend as L1
import ../laws/defs/AnsweredParagraphs.bend as D3
import ../laws/defs/ListMembership.bend as D2
import ../laws/defs/Specification.bend as D1
import ./lemmas/AllOfShards.bend as M1
import ./lemmas/BoolFacts.bend as M2
import ./lemmas/CoverAndLabels.bend as M4
import ./lemmas/OffsetsHeld.bend as M5
import ./lemmas/PackingSteps.bend as M6
import ./lemmas/TakeAndAppend.bend as M3
import ./MergeOrdersByTime.bend as P1
import ./EachShardHasItsFirstRead.bend as P4
import ./QuestionsRunWhileIngestWrites.bend as P2
import ./ResolveKeepsNamedParagraphs.bend as P3
import ../laws/ResolveKeepsNamedParagraphs.bend as L3

# --- the records that fit ---

# the code's test of a time is the specification's
def timely_eq(since: Maybe<&2, String>, +ts: String) -> {F.Filter.timely(since, ts) == D3.in_time(since, ts) : Bool}:
  match since:
    case None{}:
      {==}
    case Some{+at}:
      M1.ge_not_lt(ts, at)

# for either answer of the first test, the code's lazy any is the
# specification's or
def any_or(b: Bool, -p: Bool, -q: Bool, e: {p == q : Bool}) -> {List.any.if(_u => p, b) == Bool.or(b, q) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      e

# the code's test of a named author is the specification's
def named_eq(who: List<&2, String>, +author: String) -> {F.Filter.named(who, author) == D3.one_of(who, author) : Bool}:
  match who:
    case Nil{}:
      {==}
    case Con{+name, +rest}:
      any_or(String.eq(author, name), F.Filter.named(rest, author), D3.one_of(rest, author), named_eq(rest, author))

# the code's test of an author is the specification's
def spoken_eq(
  who: List<&2, String>,
  +author: String
) -> {F.Filter.spoken(who, author) == D3.by_one(who, author) : Bool}:
  match who:
    case Nil{}:
      {==}
    case Con{+name, +rest}:
      named_eq(name <> rest, author)

def Laws.fits_is_fits(since, who, rec):
  match rec:
    case R.Record{_id, +ts, _source, +author, _thread, _parent, _paras, _ptr}:
      %timely_eq(since, ts) : {Bool.and(F.Filter.timely(since, ts), F.Filter.spoken(who, author))
        == Bool.and(_, D3.by_one(who, author)) : Bool}
      %spoken_eq(who, author) : {Bool.and(F.Filter.timely(since, ts), F.Filter.spoken(who, author))
        == Bool.and(F.Filter.timely(since, ts), _) : Bool}
      {==}

def Laws.answer_of_the_fitting(_hits, _rs, _since, _who, _names, _budget, _per):
  {==}

def Laws.best_that_fits_example(_u):
  {==}

def Laws.left_out_is_said(_more):
  {==}

def Laws.none_left_out(_u):
  {==}

def Laws.no_since_as_before(_names, _question, _who, _depth):
  {==}

def Laws.since_is_said_last(_names, _question, _who, _depth, _at):
  {==}

def Laws.notice_example(_u):
  {==}

# --- with neither since nor authors ---

# a number less itself is none
def less_itself(n: Nat) -> {Nat.sub(n, n) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      less_itself(p)

def Laws.unfiltered_as_named(hits, rs, names, budget, per):
  %Equal.sym(Nat, Nat.sub(An.Answer.count(rs), An.Answer.count(rs)), 0n, less_itself(An.Answer.count(rs)))
    : {An.Answer.over(hits, rs, names, budget, per, An.Answer.left(_))
      == An.Answer.over(hits, rs, names, budget, per, "") : An.Got}
  {==}

# --- labels none of which is left out ---

# True when no label of ls is among out
def clean(ls: List<&2, String>, +out: List<&2, S.Shard.Label()>) -> Bool:
  match ls:
    case Nil{}:
      True{}
    case Con{l, rest}:
      Bool.and(Bool.not(E.Excerpt.known(l, out)), clean(rest, out))

# what is not so is so not
def not_so(-b: Bool, e: {b == False{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  Equal.cong(Bool, Bool, x => Bool.not(x), b, False{}, e)

# what is so not is not so
def so_not(b: Bool, e: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, M2.clash(e))

# the labels of labels beside their ranks
def firsts(kept: List<&2, String> & List<&2, U32>) -> List<&2, String>:
  match kept:
    case (ls, _rks):
      ls

# a label put ahead of clean ones unless it is among out leaves them clean
def put_clean(
  b: Bool,
  +l: String,
  -rank: List<&2, U32>,
  kept: List<&2, String> & List<&2, U32>,
  +out: List<&2, S.Shard.Label()>,
  eb: {E.Excerpt.known(l, out) == b : Bool},
  ek: {clean(firsts(kept), out) == True{} : Bool}
) -> {clean(firsts(Rd.Read.without.put(b, l, rank, kept)), out) == True{} : Bool}:
  match b:
    case True{}:
      ek
    case False{}:
      match kept:
        case (ls, _rks):
          M3.and_tt(Bool.not(E.Excerpt.known(l, out)), clean(ls, out),
            not_so(E.Excerpt.known(l, out), eb), ek)

# the labels kept are clean
law go_clean:
  for ls: List<&2, String>
  for rks: List<&2, U32>
  for +out: List<&2, S.Shard.Label()>
  {clean(firsts(Rd.Read.without.go(ls, rks, out)), out) == True{} : Bool}

def go_clean(ls, rks, out):
  match ls rks:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_rk, _more}:
      {==}
    case Con{+l, +rest} Nil{}:
      put_clean(E.Excerpt.known(l, out), l, [], Rd.Read.without.go(rest, [], out), out, {==}, go_clean(rest, [], out))
    case Con{+l, +rest} Con{+rk, +more}:
      put_clean(E.Excerpt.known(l, out), l, [rk], Rd.Read.without.go(rest, more, out), out, {==},
        go_clean(rest, more, out))

# True when no read of rs names a label left out of its shard
def clean_reads(rs: List<&2, Rd.Read>, +outs: List<&2, Rd.Out>) -> Bool:
  match rs:
    case Nil{}:
      True{}
    case Con{+rd, rest}:
      Bool.and(clean(Rk.Rank.named(rd), Rd.Read.out(Rd.Read.shard(rd), outs)), clean_reads(rest, outs))

# a read with clean labels for its own is clean
def with_clean(
  rd: Rd.Read,
  kept: List<&2, String> & List<&2, U32>,
  -outs: List<&2, Rd.Out>,
  h: {clean(firsts(kept), Rd.Read.out(Rd.Read.shard(rd), outs)) == True{} : Bool}
) -> {clean(Rk.Rank.named(Rd.Read.without.with(rd, kept)),
    Rd.Read.out(Rd.Read.shard(Rd.Read.without.with(rd, kept)), outs)) == True{} : Bool}:
  match rd:
    case Rd.Read{_shard, _inst, _labels, _ranks, _ok, _why, _pn, _pm, _cn, _ms}:
      match kept:
        case (_ls, _rks):
          h

# the reads without what is left out are clean
law without_clean:
  for rs: List<&2, Rd.Read>
  for +outs: List<&2, Rd.Out>
  {clean_reads(Rd.Read.without(rs, outs), outs) == True{} : Bool}

def without_clean(rs, outs):
  match rs:
    case Nil{}:
      {==}
    case Con{rd, +rest}:
      match rd:
        case Rd.Read{+shard, +inst, +labels, +ranks, +ok, +why, +pn, +pm, +cn, +ms}:
          +one = {Rd.Read{shard, inst, labels, ranks, ok, why, pn, pm, cn, ms} : Rd.Read}
          +new = Rd.Read.without.with(one, Rd.Read.without.go(labels, ranks, Rd.Read.out(shard, outs)))
          M3.and_tt(clean(Rk.Rank.named(new), Rd.Read.out(Rd.Read.shard(new), outs)),
            clean_reads(Rd.Read.without(rest, outs), outs),
            with_clean(one, Rd.Read.without.go(labels, ranks, Rd.Read.out(shard, outs)), outs,
              go_clean(labels, ranks, Rd.Read.out(shard, outs))),
            without_clean(rest, outs))

# --- the budget and the pages keep clean reads clean ---

# a clean label kept or not ahead of clean ones
def keep_clean(
  b: Bool,
  +l: String,
  -rk: U32,
  more: List<&2, String> & List<&2, U32>,
  +out: List<&2, S.Shard.Label()>,
  el: {Bool.not(E.Excerpt.known(l, out)) == True{} : Bool},
  em: {clean(firsts(more), out) == True{} : Bool}
) -> {clean(firsts(Rk.Rank.keep.if(b, l, rk, more)), out) == True{} : Bool}:
  match b:
    case False{}:
      em
    case True{}:
      match more:
        case (ls, _rks):
          M3.and_tt(Bool.not(E.Excerpt.known(l, out)), clean(ls, out), el, em)

# the printed ones of clean labels are clean
law printed_clean:
  for ls: List<&2, String>
  for +rks: List<&2, U32>
  for +items: List<&2, Rk.Item>
  for +budget: U32
  for +per: U32
  for +out: List<&2, S.Shard.Label()>
  for h: {clean(ls, out) == True{} : Bool}
  {clean(firsts(Rk.Rank.keep(ls, rks, items, budget, per)), out) == True{} : Bool}

def printed_clean(ls, rks, items, budget, per, out, h):
  match ls:
    case Nil{}:
      {==}
    case Con{+l, +rest}:
      +hh = h
      keep_clean(Rk.Rank.printed(items, budget, per, U32.to_nat(Rk.Rank.head(rks))), l, Rk.Rank.head(rks),
        Rk.Rank.keep(rest, Rk.Rank.tail(rks), items, budget, per), out,
        M2.and_l(Bool.not(E.Excerpt.known(l, out)), clean(rest, out), hh),
        printed_clean(rest, Rk.Rank.tail(rks), items, budget, per, out,
          M2.and_r(Bool.not(E.Excerpt.known(l, out)), clean(rest, out), hh)))

# those of clean labels on a page are clean
law paged_clean:
  for ls: List<&2, String>
  for +rks: List<&2, U32>
  for +items: List<&2, Rk.Item>
  for +k: Nat
  for +budget: U32
  for +per: U32
  for +out: List<&2, S.Shard.Label()>
  for h: {clean(ls, out) == True{} : Bool}
  {clean(firsts(Rk.Rank.page.keep(ls, rks, items, k, budget, per)), out) == True{} : Bool}

def paged_clean(ls, rks, items, k, budget, per, out, h):
  match ls:
    case Nil{}:
      {==}
    case Con{+l, +rest}:
      +hh = h
      keep_clean(Rk.Rank.on(items, k, budget, per, U32.to_nat(Rk.Rank.head(rks))), l, Rk.Rank.head(rks),
        Rk.Rank.page.keep(rest, Rk.Rank.tail(rks), items, k, budget, per), out,
        M2.and_l(Bool.not(E.Excerpt.known(l, out)), clean(rest, out), hh),
        paged_clean(rest, Rk.Rank.tail(rks), items, k, budget, per, out,
          M2.and_r(Bool.not(E.Excerpt.known(l, out)), clean(rest, out), hh)))

# a read narrowed to clean labels is clean
def put_read_clean(
  rd: Rd.Read,
  kept: List<&2, String> & List<&2, U32>,
  -outs: List<&2, Rd.Out>,
  h: {clean(firsts(kept), Rd.Read.out(Rd.Read.shard(rd), outs)) == True{} : Bool}
) -> {clean(Rk.Rank.named(Rk.Rank.narrow.put(rd, kept)),
    Rd.Read.out(Rd.Read.shard(Rk.Rank.narrow.put(rd, kept)), outs)) == True{} : Bool}:
  match rd:
    case Rd.Read{_shard, _inst, _labels, _ranks, _ok, _why, _pn, _pm, _cn, _ms}:
      match kept:
        case (_ls, _rks):
          h

# clean reads narrowed to their printed labels are clean
law narrow_clean:
  for rs: List<&2, Rd.Read>
  for +items: List<&2, Rk.Item>
  for +budget: U32
  for +per: U32
  for +outs: List<&2, Rd.Out>
  for h: {clean_reads(rs, outs) == True{} : Bool}
  {clean_reads(Rk.Rank.narrow(rs, items, budget, per), outs) == True{} : Bool}

def narrow_clean(rs, items, budget, per, outs, h):
  match rs:
    case Nil{}:
      {==}
    case Con{+rd, +rest}:
      +hh = h
      +own = Rd.Read.out(Rd.Read.shard(rd), outs)
      +new = Rk.Rank.narrow.one(rd, items, budget, per)
      M3.and_tt(clean(Rk.Rank.named(new), Rd.Read.out(Rd.Read.shard(new), outs)),
        clean_reads(Rk.Rank.narrow(rest, items, budget, per), outs),
        put_read_clean(rd, Rk.Rank.keep(Rk.Rank.named(rd), Rk.Rank.ranks(rd), items, budget, per), outs,
          printed_clean(Rk.Rank.named(rd), Rk.Rank.ranks(rd), items, budget, per, own,
            M2.and_l(clean(Rk.Rank.named(rd), own), clean_reads(rest, outs), hh))),
        narrow_clean(rest, items, budget, per, outs,
          M2.and_r(clean(Rk.Rank.named(rd), own), clean_reads(rest, outs), hh)))

# clean reads narrowed to their labels on a page are clean
law page_clean:
  for rs: List<&2, Rd.Read>
  for +items: List<&2, Rk.Item>
  for +k: Nat
  for +budget: U32
  for +per: U32
  for +outs: List<&2, Rd.Out>
  for h: {clean_reads(rs, outs) == True{} : Bool}
  {clean_reads(Rk.Rank.page(rs, items, k, budget, per), outs) == True{} : Bool}

def page_clean(rs, items, k, budget, per, outs, h):
  match rs:
    case Nil{}:
      {==}
    case Con{+rd, +rest}:
      +hh = h
      +own = Rd.Read.out(Rd.Read.shard(rd), outs)
      +new = Rk.Rank.page.one(rd, items, k, budget, per)
      M3.and_tt(clean(Rk.Rank.named(new), Rd.Read.out(Rd.Read.shard(new), outs)),
        clean_reads(Rk.Rank.page(rest, items, k, budget, per), outs),
        put_read_clean(rd, Rk.Rank.page.keep(Rk.Rank.named(rd), Rk.Rank.ranks(rd), items, k, budget, per), outs,
          paged_clean(Rk.Rank.named(rd), Rk.Rank.ranks(rd), items, k, budget, per, own,
            M2.and_l(clean(Rk.Rank.named(rd), own), clean_reads(rest, outs), hh))),
        page_clean(rest, items, k, budget, per, outs,
          M2.and_r(clean(Rk.Rank.named(rd), own), clean_reads(rest, outs), hh)))

# --- what a shard's read leaves is clean of what is left out of it ---

# a label among either of two lists, by whether it is the first of the one
def apart_known.at(
  b: Bool,
  -x: Bool,
  -p: Bool,
  -q: Bool,
  e: {x == Bool.or(p, q) : Bool}
) -> {List.any.if(_u => x, b) == Bool.or(List.any.if(_u => p, b), q) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      e

# a label is among two lists one after the other when it is among either
def apart_known(
  +l: String,
  a: List<&2, S.Shard.Label()>,
  +b: List<&2, S.Shard.Label()>
) -> {E.Excerpt.known(l, List.append(&2, S.Shard.Label(), a, b))
    == Bool.or(E.Excerpt.known(l, a), E.Excerpt.known(l, b)) : Bool}:
  match a:
    case Nil{}:
      {==}
    case Con{lab, +rest}:
      match lab:
        case (+t, _at):
          apart_known.at(String.eq(l, t), E.Excerpt.known(l, List.append(&2, S.Shard.Label(), rest, b)),
            E.Excerpt.known(l, rest), E.Excerpt.known(l, b), apart_known(l, rest, b))

# the first of two is not so when not either is
def not_left(a: Bool, -b: Bool, h: {Bool.not(Bool.or(a, b)) == True{} : Bool}) -> {Bool.not(a) == True{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      h

# nor is the second
def not_right(a: Bool, -b: Bool, h: {Bool.not(Bool.or(a, b)) == True{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  match a:
    case False{}:
      h
    case True{}:
      Empty.absurd({Bool.not(b) == True{} : Bool}, M2.clash(h))

# labels clean of two lists one after the other are clean of the first
law clean_left:
  for ls: List<&2, String>
  for +a: List<&2, S.Shard.Label()>
  for +b: List<&2, S.Shard.Label()>
  for h: {clean(ls, List.append(&2, S.Shard.Label(), a, b)) == True{} : Bool}
  {clean(ls, a) == True{} : Bool}

def clean_left(ls, a, b, h):
  match ls:
    case Nil{}:
      {==}
    case Con{+l, +rest}:
      +hh = h
      +ab = List.append(&2, S.Shard.Label(), a, b)
      M3.and_tt(Bool.not(E.Excerpt.known(l, a)), clean(rest, a),
        not_left(E.Excerpt.known(l, a), E.Excerpt.known(l, b),
          %apart_known(l, a, b) : {Bool.not(_) == True{} : Bool}
          M2.and_l(Bool.not(E.Excerpt.known(l, ab)), clean(rest, ab), hh)),
        clean_left(rest, a, b, M2.and_r(Bool.not(E.Excerpt.known(l, ab)), clean(rest, ab), hh)))

# and of the second
law clean_right:
  for ls: List<&2, String>
  for +a: List<&2, S.Shard.Label()>
  for +b: List<&2, S.Shard.Label()>
  for h: {clean(ls, List.append(&2, S.Shard.Label(), a, b)) == True{} : Bool}
  {clean(ls, b) == True{} : Bool}

def clean_right(ls, a, b, h):
  match ls:
    case Nil{}:
      {==}
    case Con{+l, +rest}:
      +hh = h
      +ab = List.append(&2, S.Shard.Label(), a, b)
      M3.and_tt(Bool.not(E.Excerpt.known(l, b)), clean(rest, b),
        not_right(E.Excerpt.known(l, a), E.Excerpt.known(l, b),
          %apart_known(l, a, b) : {Bool.not(_) == True{} : Bool}
          M2.and_l(Bool.not(E.Excerpt.known(l, ab)), clean(rest, ab), hh)),
        clean_right(rest, a, b, M2.and_r(Bool.not(E.Excerpt.known(l, ab)), clean(rest, ab), hh)))

# all labels are clean of none
def clean_of_none(ls: List<&2, String>) -> {clean(ls, []) == True{} : Bool}:
  match ls:
    case Nil{}:
      {==}
    case Con{_l, rest}:
      clean_of_none(rest)

# what is clean of what is left out of a shard's number, the shard's own
# labels o ahead of the others', is clean of o
def own_clean(
  o: List<&2, S.Shard.Label()>,
  +n: U32,
  +rest: List<&2, Rd.Out>,
  ls: List<&2, String>,
  h: {clean(ls, Rd.Read.out(n, Rd.Read.out.put(o, n, rest))) == True{} : Bool}
) -> {clean(ls, o) == True{} : Bool}:
  match o:
    case Nil{}:
      clean_of_none(ls)
    case Con{+one, +more}:
      clean_left(ls, one <> more, Rd.Read.out(n, rest),
        %P2.u32_refl(n) : {clean(ls, List.append(&2, S.Shard.Label(), Rd.Read.out.if(_, one <> more),
          Rd.Read.out(n, rest))) == True{} : Bool}
        h)

# and of what is left out under a number by the shards after it
def later_clean(
  o: List<&2, S.Shard.Label()>,
  +n: U32,
  +num: U32,
  +rest: List<&2, Rd.Out>,
  ls: List<&2, String>,
  h: {clean(ls, Rd.Read.out(num, Rd.Read.out.put(o, n, rest))) == True{} : Bool}
) -> {clean(ls, Rd.Read.out(num, rest)) == True{} : Bool}:
  match o:
    case Nil{}:
      h
    case Con{+one, +more}:
      clean_right(ls, Rd.Read.out.if(U32.is_eq(n, num), one <> more), Rd.Read.out(num, rest), h)

# labels clean of what is left out under the number of a shard of the run
# are clean of the labels the question does not ask for there
law shard_clean:
  for hits: List<&2, S.Shard>
  for +sh: S.Shard
  for hs: D2.Elem(S.Shard, sh, hits)
  for +since: Maybe<&2, String>
  for +who: List<&2, String>
  for +ls: List<&2, String>
  for h: {clean(ls, Rd.Read.out(Rd.Read.n(sh), An.Answer.outs(hits, since, who))) == True{} : Bool}
  {clean(ls, F.Filter.others(sh, since, who)) == True{} : Bool}

def shard_clean(hits, sh, hs, since, who, ls, h):
  match hits:
    case Nil{}:
      Empty.absurd({clean(ls, F.Filter.others(sh, since, who)) == True{} : Bool}, hs)
    case Con{+one, +rest}:
      match hs:
        case Inl{+e}:
          own_clean(F.Filter.others(sh, since, who), Rd.Read.n(sh), An.Answer.outs(rest, since, who), ls,
            %Equal.sym(S.Shard, sh, one, e) : {clean(ls, Rd.Read.out(Rd.Read.n(sh),
              Rd.Read.out.put(F.Filter.others(_, since, who), Rd.Read.n(_), An.Answer.outs(rest, since, who))))
              == True{} : Bool}
            h)
        case Inr{later}:
          shard_clean(rest, sh, later, since, who, ls,
            later_clean(F.Filter.others(one, since, who), Rd.Read.n(one), Rd.Read.n(sh),
              An.Answer.outs(rest, since, who), ls, h))

# the labels resolved on a shard are those of a clean read
def found_clean.at(
  b: Bool,
  +rd: Rd.Read,
  +num: U32,
  +rest: List<&2, Rd.Read>,
  +outs: List<&2, Rd.Out>,
  eb: {U32.is_eq(Rd.Read.shard(rd), num) == b : Bool},
  own: {clean(Rk.Rank.named(rd), Rd.Read.out(Rd.Read.shard(rd), outs)) == True{} : Bool},
  later: {clean(Rd.Read.labels(Rd.Read.find(num, rest)), Rd.Read.out(num, outs)) == True{} : Bool}
) -> {clean(Rd.Read.labels(Rd.Read.find.if(b, rd, _u => Rd.Read.find(num, rest))), Rd.Read.out(num, outs))
    == True{} : Bool}:
  match b:
    case False{}:
      later
    case True{}:
      match rd:
        case Rd.Read{+shard, _inst, labels, _ranks, ok, _why, _pn, _pm, _cn, _ms}:
          match ok:
            case False{}:
              {==}
            case True{}:
              %P2.u32_same(shard, num, eb) : {clean(labels, Rd.Read.out(_, outs)) == True{} : Bool}
              own

# the labels resolved on a shard of clean reads are clean of what is left
# out under its number
law found_clean:
  for rs: List<&2, Rd.Read>
  for +num: U32
  for +outs: List<&2, Rd.Out>
  for h: {clean_reads(rs, outs) == True{} : Bool}
  {clean(Rd.Read.labels(Rd.Read.find(num, rs)), Rd.Read.out(num, outs)) == True{} : Bool}

def found_clean(rs, num, outs, h):
  match rs:
    case Nil{}:
      {==}
    case Con{rd, +rest}:
      match rd:
        case Rd.Read{+shard, +inst, +labels, +ranks, +ok, +why, +pn, +pm, +cn, +ms}:
          +hh = h
          +own = clean(labels, Rd.Read.out(shard, outs))
          found_clean.at(U32.is_eq(shard, num), Rd.Read{shard, inst, labels, ranks, ok, why, pn, pm, cn, ms},
            num, rest, outs, {==}, M2.and_l(own, clean_reads(rest, outs), hh),
            found_clean(rest, num, outs, M2.and_r(own, clean_reads(rest, outs), hh)))

# --- the paragraphs of clean labels are of records that fit ---

# True when the record of each line fits
def all_lines(ps: List<&2, S.Shard.Line()>, +since: Maybe<&2, String>, +who: List<&2, String>) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{line, rest}:
      match line:
        case (rec, _pa):
          Bool.and(D3.fits(since, who, rec), all_lines(rest, since, who))

# neither of an any is so when it is not
def any_first(b: Bool, -x: Bool, h: {Bool.not(List.any.if(_u => x, b)) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, M2.clash(h))

# a label left out is none of the clean ones
law clean_head:
  for ls: List<&2, String>
  for +t: String
  for +i: String
  for +n: U32
  for +out: List<&2, S.Shard.Label()>
  for h: {clean(ls, (t, (i, n)) <> out) == True{} : Bool}
  {D1.mem(t, ls) == False{} : Bool}

def clean_head(ls, t, i, n, out, h):
  match ls:
    case Nil{}:
      {==}
    case Con{+l, +rest}:
      +hh = h
      +own = E.Excerpt.known(l, (t, (i, n)) <> out)
      +more = clean(rest, (t, (i, n)) <> out)
      %Equal.sym(Bool, String.eq(t, l), False{},
        Equal.trans(Bool, String.eq(t, l), String.eq(l, t), False{}, P1.eq_sym(t, l),
          any_first(String.eq(l, t), E.Excerpt.known(l, out), M2.and_l(Bool.not(own), more, hh))))
        : {Bool.or(_, D1.mem(t, rest)) == False{} : Bool}
      clean_head(rest, t, i, n, out, M2.and_r(Bool.not(own), more, hh))

# a line whose record fits, named or not, ahead of lines that fit
def line_fits(
  hit: Bool,
  +rec: R.Record,
  -pa: P.Para,
  -more: List<&2, S.Shard.Line()>,
  +since: Maybe<&2, String>,
  +who: List<&2, String>,
  ef: {D3.fits(since, who, rec) == True{} : Bool},
  em: {all_lines(more, since, who) == True{} : Bool}
) -> {all_lines(D1.named.if(hit, (rec, pa), more), since, who) == True{} : Bool}:
  match hit:
    case False{}:
      em
    case True{}:
      M3.and_tt(D3.fits(since, who, rec), all_lines(more, since, who), ef, em)

# labels clean of those of the lines, from p<idx> on, that do not fit
def rest_clean(
  ps: List<&2, S.Shard.Line()>,
  idx: U32,
  ls: List<&2, String>,
  since: Maybe<&2, String>,
  who: List<&2, String>
) -> Type:
  {clean(ls, F.Filter.others.go(ps, idx, since, who)) == True{} : Bool}

# the lines, from p<idx> on, that ls names fit
def named_fit(
  ps: List<&2, S.Shard.Line()>,
  idx: U32,
  ls: List<&2, String>,
  +since: Maybe<&2, String>,
  +who: List<&2, String>
) -> Type:
  {all_lines(D1.named(ps, idx, ls), since, who) == True{} : Bool}

# the label of one line, ahead of those of the lines after it that do not
# fit, unless it fits
def one_out(
  fit: Bool,
  rec: R.Record,
  pa: P.Para,
  rest: List<&2, S.Shard.Line()>,
  +idx: U32,
  since: Maybe<&2, String>,
  who: List<&2, String>
) -> List<&2, S.Shard.Label()>:
  F.Filter.others.put(fit, (S.Shard.label(idx), (E.Excerpt.id(rec), E.Excerpt.n(pa))),
    F.Filter.others.go(rest, U32.inc(idx), since, who))

# the lines named by labels clean of those of the lines that do not fit, a
# line ahead of the rest, by whether it fits
def named_fits.at(
  fit: Bool,
  +rec: R.Record,
  +pa: P.Para,
  +rest: List<&2, S.Shard.Line()>,
  +idx: U32,
  +ls: List<&2, String>,
  +since: Maybe<&2, String>,
  +who: List<&2, String>,
  ef: {D3.fits(since, who, rec) == fit : Bool},
  h: {clean(ls, one_out(fit, rec, pa, rest, idx, since, who)) == True{} : Bool},
  ih: rest_clean(rest, U32.inc(idx), ls, since, who) -> named_fit(rest, U32.inc(idx), ls, since, who)
) -> {all_lines(D1.named((rec, pa) <> rest, idx, ls), since, who) == True{} : Bool}:
  match fit:
    case True{}:
      line_fits(D1.mem(String.append("p", U32.show(idx)), ls), rec, pa, D1.named(rest, U32.inc(idx), ls),
        since, who, ef, ih(h))
    case False{}:
      +hh = h
      +more = F.Filter.others.go(rest, U32.inc(idx), since, who)
      %Equal.sym(Bool, D1.mem(S.Shard.label(idx), ls), False{},
        clean_head(ls, S.Shard.label(idx), E.Excerpt.id(rec), E.Excerpt.n(pa), more, hh))
        : {all_lines(D1.named.if(_, (rec, pa), D1.named(rest, U32.inc(idx), ls)), since, who) == True{} : Bool}
      ih(clean_right(ls, [(S.Shard.label(idx), (E.Excerpt.id(rec), E.Excerpt.n(pa)))], more, hh))

# the lines named by labels clean of those of the lines that do not fit all
# fit
law named_fits:
  for ps: List<&2, S.Shard.Line()>
  for +idx: U32
  for +ls: List<&2, String>
  for +since: Maybe<&2, String>
  for +who: List<&2, String>
  for h: {clean(ls, F.Filter.others.go(ps, idx, since, who)) == True{} : Bool}
  {all_lines(D1.named(ps, idx, ls), since, who) == True{} : Bool}

def named_fits(ps, idx, ls, since, who, h):
  match ps:
    case Nil{}:
      {==}
    case Con{line, +rest}:
      match line:
        case (+rec, +pa):
          named_fits.at(F.Filter.fits(since, who, rec), rec, pa, rest, idx, ls, since, who,
            Equal.sym(Bool, F.Filter.fits(since, who, rec), D3.fits(since, who, rec),
              Laws.fits_is_fits(since, who, rec)),
            h, x => named_fits(rest, U32.inc(idx), ls, since, who, x))

# --- and so are the excerpts resolved from them ---

# the lines after others fit when all do
law lines_right:
  for a: List<&2, S.Shard.Line()>
  for +b: List<&2, S.Shard.Line()>
  for +since: Maybe<&2, String>
  for +who: List<&2, String>
  for h: {all_lines(List.append(&2, S.Shard.Line(), a, b), since, who) == True{} : Bool}
  {all_lines(b, since, who) == True{} : Bool}

def lines_right(a, b, since, who, h):
  match a:
    case Nil{}:
      h
    case Con{line, +rest}:
      match line:
        case (rec, _pa):
          lines_right(rest, b, since, who,
            M2.and_r(D3.fits(since, who, rec), all_lines(List.append(&2, S.Shard.Line(), rest, b), since, who), h))

# excerpts that each hold a paragraph fit when their lines do
law filled_fit:
  for xs: List<&2, E.Ex>
  for +since: Maybe<&2, String>
  for +who: List<&2, String>
  for hf: {L3.filled(xs) == True{} : Bool}
  for hl: {all_lines(D1.lines(xs), since, who) == True{} : Bool}
  {D3.all_fit(xs, since, who) == True{} : Bool}

def filled_fit(xs, since, who, hf, hl):
  match xs:
    case Nil{}:
      {==}
    case Con{x, +rest}:
      match x:
        case E.Ex{+rec, ps}:
          match ps:
            case Nil{}:
              Empty.absurd({D3.all_fit(E.Ex{rec, []} <> rest, since, who) == True{} : Bool}, M2.clash(hf))
            case Con{+p, +more}:
              +ll = hl
              +tail = List.append(&2, S.Shard.Line(), D1.pairs(rec, more), D1.lines(rest))
              M3.and_tt(D3.fits(since, who, rec), D3.all_fit(rest, since, who),
                M2.and_l(D3.fits(since, who, rec), all_lines(tail, since, who), ll),
                filled_fit(rest, since, who, hf,
                  lines_right(D1.pairs(rec, more), D1.lines(rest), since, who,
                    M2.and_r(D3.fits(since, who, rec), all_lines(tail, since, who), ll))))

# the excerpts of clean labels of a shard fit
def resolved_fit(
  +sh: S.Shard,
  +ls: List<&2, String>,
  +since: Maybe<&2, String>,
  +who: List<&2, String>,
  h: {clean(ls, F.Filter.others(sh, since, who)) == True{} : Bool}
) -> {D3.all_fit(D3.resolved(E.Excerpt.resolve(sh, ls)), since, who) == True{} : Bool}:
  match sh:
    case S.Shard{+n, +items, +sources, +chars, +frozen}:
      filled_fit(E.Excerpt.items(items, 1, ls), since, who, P3.items_filled(items, 1, ls),
        %Equal.sym(List<&2, S.Shard.Line()>, D1.lines(E.Excerpt.items(items, 1, ls)),
          D1.named(D1.items.cover(items), 1, ls), P3.items_lines(items, 1, ls))
          : {all_lines(_, since, who) == True{} : Bool}
        named_fits(D1.items.cover(items), 1, ls, since, who,
          %M4.lines_same(items) : {clean(ls, F.Filter.others.go(_, 1, since, who)) == True{} : Bool}
          h))

# --- merging excerpts keeps their records ---

# the excerpts of two lists that fit, one after the other, fit
law fit_app:
  for xs: List<&2, E.Ex>
  for +ys: List<&2, E.Ex>
  for +since: Maybe<&2, String>
  for +who: List<&2, String>
  for hx: {D3.all_fit(xs, since, who) == True{} : Bool}
  for hy: {D3.all_fit(ys, since, who) == True{} : Bool}
  {D3.all_fit(List.append(&2, E.Ex, xs, ys), since, who) == True{} : Bool}

def fit_app(xs, ys, since, who, hx, hy):
  match xs:
    case Nil{}:
      hy
    case Con{+x, +rest}:
      +hh = hx
      +own = D3.fits(since, who, D1.ex.rec(x))
      M3.and_tt(own, D3.all_fit(List.append(&2, E.Ex, rest, ys), since, who),
        M2.and_l(own, D3.all_fit(rest, since, who), hh),
        fit_app(rest, ys, since, who, M2.and_r(own, D3.all_fit(rest, since, who), hh), hy))

# an excerpt slotted before or after another
def slot_fit.at(
  b: Bool,
  +x: E.Ex,
  +y: E.Ex,
  +rest: List<&2, E.Ex>,
  +since: Maybe<&2, String>,
  +who: List<&2, String>,
  hx: {D3.fits(since, who, D1.ex.rec(x)) == True{} : Bool},
  hs: {D3.all_fit(y <> rest, since, who) == True{} : Bool},
  ih: {D3.all_fit(E.Excerpt.slot(x, rest), since, who) == True{} : Bool}
) -> {D3.all_fit(E.Excerpt.slot.if(b, x, y, rest, _u => E.Excerpt.slot(x, rest)), since, who) == True{} : Bool}:
  match b:
    case True{}:
      M3.and_tt(D3.fits(since, who, D1.ex.rec(x)), D3.all_fit(y <> rest, since, who), hx, hs)
    case False{}:
      M3.and_tt(D3.fits(since, who, D1.ex.rec(y)), D3.all_fit(E.Excerpt.slot(x, rest), since, who),
        M2.and_l(D3.fits(since, who, D1.ex.rec(y)), D3.all_fit(rest, since, who), hs), ih)

# an excerpt that fits slotted among ones that fit
law slot_fit:
  for +x: E.Ex
  for ys: List<&2, E.Ex>
  for +since: Maybe<&2, String>
  for +who: List<&2, String>
  for +hx: {D3.fits(since, who, D1.ex.rec(x)) == True{} : Bool}
  for hs: {D3.all_fit(ys, since, who) == True{} : Bool}
  {D3.all_fit(E.Excerpt.slot(x, ys), since, who) == True{} : Bool}

def slot_fit(x, ys, since, who, hx, hs):
  match ys:
    case Nil{}:
      M3.and_tt(D3.fits(since, who, D1.ex.rec(x)), True{}, hx, {==})
    case Con{+y, +rest}:
      +hh = hs
      slot_fit.at(String.is_le(E.Excerpt.ts(E.Excerpt.rec(x)), E.Excerpt.ts(E.Excerpt.rec(y))), x, y, rest,
        since, who, hx, hh,
        slot_fit(x, rest, since, who, hx,
          M2.and_r(D3.fits(since, who, D1.ex.rec(y)), D3.all_fit(rest, since, who), hh)))

# excerpts that fit, sorted, fit
law sort_fit:
  for xs: List<&2, E.Ex>
  for +since: Maybe<&2, String>
  for +who: List<&2, String>
  for h: {D3.all_fit(xs, since, who) == True{} : Bool}
  {D3.all_fit(E.Excerpt.sort(xs), since, who) == True{} : Bool}

def sort_fit(xs, since, who, h):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +hh = h
      slot_fit(x, E.Excerpt.sort(rest), since, who,
        M2.and_l(D3.fits(since, who, D1.ex.rec(x)), D3.all_fit(rest, since, who), hh),
        sort_fit(rest, since, who, M2.and_r(D3.fits(since, who, D1.ex.rec(x)), D3.all_fit(rest, since, who), hh)))

# one of each record id, by whether it was seen
def firsts_fit.at(
  b: Bool,
  +x: E.Ex,
  +more: List<&2, E.Ex>,
  +since: Maybe<&2, String>,
  +who: List<&2, String>,
  hx: {D3.fits(since, who, D1.ex.rec(x)) == True{} : Bool},
  hm: {D3.all_fit(more, since, who) == True{} : Bool}
) -> {D3.all_fit(E.Excerpt.firsts.if(b, x, more), since, who) == True{} : Bool}:
  match b:
    case True{}:
      hm
    case False{}:
      M3.and_tt(D3.fits(since, who, D1.ex.rec(x)), D3.all_fit(more, since, who), hx, hm)

# the firsts of excerpts that fit, fit
law firsts_fit:
  for xs: List<&2, E.Ex>
  for +seen: List<&2, String>
  for +since: Maybe<&2, String>
  for +who: List<&2, String>
  for h: {D3.all_fit(xs, since, who) == True{} : Bool}
  {D3.all_fit(E.Excerpt.firsts(xs, seen), since, who) == True{} : Bool}

def firsts_fit(xs, seen, since, who, h):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +hh = h
      +id = E.Excerpt.id(E.Excerpt.rec(x))
      firsts_fit.at(E.Excerpt.named(id, seen), x, E.Excerpt.firsts(rest, id <> seen), since, who,
        M2.and_l(D3.fits(since, who, D1.ex.rec(x)), D3.all_fit(rest, since, who), hh),
        firsts_fit(rest, id <> seen, since, who,
          M2.and_r(D3.fits(since, who, D1.ex.rec(x)), D3.all_fit(rest, since, who), hh)))

# excerpts keep their records when their paragraphs are gathered
law join_fit:
  for fs: List<&2, E.Ex>
  for +xs: List<&2, E.Ex>
  for +since: Maybe<&2, String>
  for +who: List<&2, String>
  for h: {D3.all_fit(fs, since, who) == True{} : Bool}
  {D3.all_fit(E.Excerpt.join(fs, xs), since, who) == True{} : Bool}

def join_fit(fs, xs, since, who, h):
  match fs:
    case Nil{}:
      {==}
    case Con{f, +rest}:
      match f:
        case E.Ex{+rec, _ps}:
          +hh = h
          M3.and_tt(D3.fits(since, who, rec), D3.all_fit(E.Excerpt.join(rest, xs), since, who),
            M2.and_l(D3.fits(since, who, rec), D3.all_fit(rest, since, who), hh),
            join_fit(rest, xs, since, who,
              M2.and_r(D3.fits(since, who, rec), D3.all_fit(rest, since, who), hh)))

# True when the excerpts of each run fit
def runs_fit(rs: List<&2, E.Excerpt.Run()>, +since: Maybe<&2, String>, +who: List<&2, String>) -> Bool:
  match rs:
    case Nil{}:
      True{}
    case Con{first, more}:
      match first:
        case (_time, run):
          Bool.and(D3.all_fit(run, since, who), runs_fit(more, since, who))

# an excerpt that fits, put ahead of the first run or in one of its own
def group_fit.at(
  b: Bool,
  +x: E.Ex,
  +time: String,
  +run: List<&2, E.Ex>,
  +more: List<&2, E.Excerpt.Run()>,
  +since: Maybe<&2, String>,
  +who: List<&2, String>,
  +hx: {D3.fits(since, who, D1.ex.rec(x)) == True{} : Bool},
  +h: {Bool.and(D3.all_fit(run, since, who), runs_fit(more, since, who)) == True{} : Bool}
) -> {runs_fit(E.Excerpt.group.if(b, x, time, run, more), since, who) == True{} : Bool}:
  match b:
    case True{}:
      M3.and_tt(D3.all_fit(x <> run, since, who), runs_fit(more, since, who),
        M3.and_tt(D3.fits(since, who, D1.ex.rec(x)), D3.all_fit(run, since, who), hx,
          M2.and_l(D3.all_fit(run, since, who), runs_fit(more, since, who), h)),
        M2.and_r(D3.all_fit(run, since, who), runs_fit(more, since, who), h))
    case False{}:
      M3.and_tt(D3.all_fit([x], since, who), runs_fit((time, run) <> more, since, who),
        M3.and_tt(D3.fits(since, who, D1.ex.rec(x)), True{}, hx, {==}), h)

# an excerpt that fits, put ahead of runs that fit
def group_add_fit(
  +x: E.Ex,
  rs: List<&2, E.Excerpt.Run()>,
  +since: Maybe<&2, String>,
  +who: List<&2, String>,
  +hx: {D3.fits(since, who, D1.ex.rec(x)) == True{} : Bool},
  h: {runs_fit(rs, since, who) == True{} : Bool}
) -> {runs_fit(E.Excerpt.group.add(x, rs), since, who) == True{} : Bool}:
  match rs:
    case Nil{}:
      M3.and_tt(D3.all_fit([x], since, who), True{},
        M3.and_tt(D3.fits(since, who, D1.ex.rec(x)), True{}, hx, {==}), {==})
    case Con{first, +more}:
      match first:
        case (+time, +run):
          group_fit.at(String.eq(E.Excerpt.ts(E.Excerpt.rec(x)), time), x, time, run, more, since, who, hx, h)

# excerpts that fit, cut into runs, fit
law group_fit:
  for xs: List<&2, E.Ex>
  for +since: Maybe<&2, String>
  for +who: List<&2, String>
  for h: {D3.all_fit(xs, since, who) == True{} : Bool}
  {runs_fit(E.Excerpt.group(xs), since, who) == True{} : Bool}

def group_fit(xs, since, who, h):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +hh = h
      group_add_fit(x, E.Excerpt.group(rest), since, who,
        M2.and_l(D3.fits(since, who, D1.ex.rec(x)), D3.all_fit(rest, since, who), hh),
        group_fit(rest, since, who,
          M2.and_r(D3.fits(since, who, D1.ex.rec(x)), D3.all_fit(rest, since, who), hh)))

# runs that fit, joined, fit
law joined_fit:
  for rs: List<&2, E.Excerpt.Run()>
  for +since: Maybe<&2, String>
  for +who: List<&2, String>
  for h: {runs_fit(rs, since, who) == True{} : Bool}
  {D3.all_fit(E.Excerpt.joined(rs), since, who) == True{} : Bool}

def joined_fit(rs, since, who, h):
  match rs:
    case Nil{}:
      {==}
    case Con{first, +more}:
      match first:
        case (_time, +run):
          +hh = h
          fit_app(E.Excerpt.run(run), E.Excerpt.joined(more), since, who,
            join_fit(E.Excerpt.firsts(run, []), run, since, who,
              firsts_fit(run, [], since, who, M2.and_l(D3.all_fit(run, since, who), runs_fit(more, since, who), hh))),
            joined_fit(more, since, who, M2.and_r(D3.all_fit(run, since, who), runs_fit(more, since, who), hh)))

# excerpts that fit, merged, fit
def merge_fit(
  +xss: List<&2, List<&2, E.Ex>>,
  +since: Maybe<&2, String>,
  +who: List<&2, String>,
  h: {D3.all_fit(List.concat(&2, E.Ex, xss), since, who) == True{} : Bool}
) -> {D3.all_fit(E.Excerpt.merge(xss), since, who) == True{} : Bool}:
  joined_fit(E.Excerpt.group(E.Excerpt.sort(List.concat(&2, E.Ex, xss))), since, who,
    group_fit(E.Excerpt.sort(List.concat(&2, E.Ex, xss)), since, who,
      sort_fit(List.concat(&2, E.Ex, xss), since, who, h)))

# --- the answer of clean reads fits ---

# the lists of excerpts of a count beside them
def lists(got: List<&2, List<&2, E.Ex>> & U32) -> List<&2, List<&2, E.Ex>>:
  match got:
    case (xss, _k):
      xss

# a shard's excerpts that fit ahead of the others'
def add_fit(
  got: List<&2, E.Ex> & U32,
  more: List<&2, List<&2, E.Ex>> & U32,
  +since: Maybe<&2, String>,
  +who: List<&2, String>,
  hg: {D3.all_fit(D3.resolved(got), since, who) == True{} : Bool},
  hm: {D3.all_fit(List.concat(&2, E.Ex, lists(more)), since, who) == True{} : Bool}
) -> {D3.all_fit(List.concat(&2, E.Ex, lists(Rd.Read.excerpts.add(got, more))), since, who) == True{} : Bool}:
  match got:
    case (+xs, _k):
      match more:
        case (+yss, _n):
          fit_app(xs, List.concat(&2, E.Ex, yss), since, who, hg, hm)

# the excerpts of shards of the run, each beside its read, of clean reads,
# fit
law beside_fit:
  for ss: List<&2, S.Shard>
  for +hits: List<&2, S.Shard>
  for ha: M1.All(S.Shard, x => D2.Elem(S.Shard, x, hits), ss)
  for +rs: List<&2, Rd.Read>
  for +since: Maybe<&2, String>
  for +who: List<&2, String>
  for +h: {clean_reads(rs, An.Answer.outs(hits, since, who)) == True{} : Bool}
  {D3.all_fit(List.concat(&2, E.Ex, lists(Rd.Read.excerpts.of(L1.looked_up(ss, rs)))), since, who) == True{} : Bool}

def beside_fit(ss, hits, ha, rs, since, who, h):
  match ss:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      match ha:
        case (hs, more):
          +ls = Rd.Read.labels(Rd.Read.find(Rd.Read.n(s), rs))
          add_fit(E.Excerpt.resolve(s, ls), Rd.Read.excerpts.of(L1.looked_up(rest, rs)), since, who,
            resolved_fit(s, ls, since, who,
              shard_clean(hits, s, hs, since, who, ls,
                found_clean(rs, Rd.Read.n(s), An.Answer.outs(hits, since, who), h))),
            beside_fit(rest, hits, more, rs, since, who, h))

# the excerpts of shards of the run, of clean reads, fit
def excerpts_fit(
  +ss: List<&2, S.Shard>,
  +hits: List<&2, S.Shard>,
  ha: M1.All(S.Shard, x => D2.Elem(S.Shard, x, hits), ss),
  +rs: List<&2, Rd.Read>,
  +since: Maybe<&2, String>,
  +who: List<&2, String>,
  h: {clean_reads(rs, An.Answer.outs(hits, since, who)) == True{} : Bool}
) -> {D3.all_fit(List.concat(&2, E.Ex, lists(Rd.Read.excerpts(ss, rs))), since, who) == True{} : Bool}:
  %Equal.sym(List<&2, Rd.Read.Beside()>, Rd.Read.beside(ss, rs), L1.looked_up(ss, rs), P4.go_looked_up(ss, rs, 0))
    : {D3.all_fit(List.concat(&2, E.Ex, lists(Rd.Read.excerpts.of(_))), since, who) == True{} : Bool}
  beside_fit(ss, hits, ha, rs, since, who, h)

# each of xs is one of them and x
def all_more(
  -x: S.Shard,
  -ys: List<&2, S.Shard>,
  xs: List<&2, S.Shard>,
  h: M1.All(S.Shard, y => D2.Elem(S.Shard, y, ys), xs)
) -> M1.All(S.Shard, y => D2.Elem(S.Shard, y, x <> ys), xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{_y, rest}:
      match h:
        case (hy, more):
          (Inr{hy}, all_more(x, ys, rest, more))

# each of xs is one of them
def all_own(xs: List<&2, S.Shard>) -> M1.All(S.Shard, y => D2.Elem(S.Shard, y, xs), xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (Inl{{==}}, all_more(x, rest, rest, all_own(rest)))

# lists of excerpts that fit, merged, fit
def merged_fit(
  got: List<&2, List<&2, E.Ex>> & U32,
  +since: Maybe<&2, String>,
  +who: List<&2, String>,
  h: {D3.all_fit(List.concat(&2, E.Ex, lists(got)), since, who) == True{} : Bool}
) -> {D3.all_fit(An.Answer.merged(got), since, who) == True{} : Bool}:
  match got:
    case (+xss, _k):
      merge_fit(xss, since, who, h)

# the excerpts of clean reads, merged, fit
def reads_fit(
  +hits: List<&2, S.Shard>,
  +rs: List<&2, Rd.Read>,
  +since: Maybe<&2, String>,
  +who: List<&2, String>,
  h: {clean_reads(rs, An.Answer.outs(hits, since, who)) == True{} : Bool}
) -> {D3.all_fit(An.Answer.merged(Rd.Read.excerpts(hits, rs)), since, who) == True{} : Bool}:
  merged_fit(Rd.Read.excerpts(hits, rs), since, who, excerpts_fit(hits, hits, all_own(hits), rs, since, who, h))

# a page's excerpts that fit ahead of the later pages', when labels are left
def page_fit.at(
  b: Bool,
  +hits: List<&2, S.Shard>,
  +page: List<&2, Rd.Read>,
  +later: List<&2, List<&2, Rd.Read>>,
  +since: Maybe<&2, String>,
  +who: List<&2, String>,
  hp: {D3.all_fit(An.Answer.merged(Rd.Read.excerpts(hits, page)), since, who) == True{} : Bool},
  hl: {D3.all_fit(List.concat(&2, E.Ex, An.Answer.pages(later, hits)), since, who) == True{} : Bool}
) -> {D3.all_fit(List.concat(&2, E.Ex, An.Answer.pages(Rk.Rank.rest.if(b, _u => page, _u => later), hits)),
    since, who) == True{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      fit_app(An.Answer.merged(Rd.Read.excerpts(hits, page)), List.concat(&2, E.Ex, An.Answer.pages(later, hits)),
        since, who, hp, hl)

# the excerpts of the pages of clean reads fit
law pages_fit:
  for fuel: Nat
  for +hits: List<&2, S.Shard>
  for +rs: List<&2, Rd.Read>
  for +items: List<&2, Rk.Item>
  for +j: Nat
  for +budget: U32
  for +per: U32
  for +since: Maybe<&2, String>
  for +who: List<&2, String>
  for +h: {clean_reads(rs, An.Answer.outs(hits, since, who)) == True{} : Bool}
  {D3.all_fit(List.concat(&2, E.Ex, An.Answer.pages(Rk.Rank.rest.go(fuel, rs, items, j, budget, per), hits)),
    since, who) == True{} : Bool}

def pages_fit(fuel, hits, rs, items, j, budget, per, since, who, h):
  match fuel:
    case 0n:
      {==}
    case 1n+f:
      +g = f
      +page = Rk.Rank.page(rs, items, 1n+j, budget, per)
      page_fit.at(Rk.Rank.past(items, j, budget, per), hits, page,
        Rk.Rank.rest.go(g, rs, items, 1n+j, budget, per), since, who,
        reads_fit(hits, page, since, who,
          page_clean(rs, items, 1n+j, budget, per, An.Answer.outs(hits, since, who), h)),
        pages_fit(g, hits, rs, items, 1n+j, budget, per, since, who, h))

# an answer of excerpts that fit
def got_fit(
  +xs: List<&2, E.Ex>,
  full: List<&2, List<&2, E.Ex>> & U32,
  near: List<&2, Rd.Read>,
  names: List<&2, Rd.Name>,
  whole: Bool,
  +pages: List<&2, List<&2, E.Ex>>,
  left: String,
  +since: Maybe<&2, String>,
  +who: List<&2, String>,
  hx: {D3.all_fit(xs, since, who) == True{} : Bool},
  hf: {D3.all_fit(An.Answer.merged(full), since, who) == True{} : Bool},
  hp: {D3.all_fit(List.concat(&2, E.Ex, pages), since, who) == True{} : Bool}
) -> {D3.all_fit(D3.delivered(An.Answer.got(xs, full, near, names, whole, pages, left)), since, who) == True{} : Bool}:
  match full:
    case (+every, _k):
      fit_app(xs, List.append(&2, E.Ex, E.Excerpt.merge(every), List.concat(&2, E.Ex, pages)), since, who, hx,
        fit_app(E.Excerpt.merge(every), List.concat(&2, E.Ex, pages), since, who, hf, hp))

# the answer of clean reads fits
def over_fit(
  +hits: List<&2, S.Shard>,
  +rs: List<&2, Rd.Read>,
  names: List<&2, Rd.Name>,
  +budget: U32,
  +per: U32,
  left: String,
  +since: Maybe<&2, String>,
  +who: List<&2, String>,
  +h: {clean_reads(rs, An.Answer.outs(hits, since, who)) == True{} : Bool}
) -> {D3.all_fit(D3.delivered(An.Answer.over(hits, rs, names, budget, per, left)), since, who) == True{} : Bool}:
  +items = Rk.Rank.items(hits, rs)
  +near = Rk.Rank.narrow(rs, items, budget, per)
  got_fit(An.Answer.merged(Rd.Read.excerpts(hits, near)), Rd.Read.excerpts(hits, rs), near, names,
    Rk.Rank.whole(items, budget, per),
    An.Answer.pages(Rk.Rank.rest(rs, items, 99n, budget, per), hits), left, since, who,
    reads_fit(hits, near, since, who, narrow_clean(rs, items, budget, per, An.Answer.outs(hits, since, who), h)),
    reads_fit(hits, rs, since, who, h),
    pages_fit(99n, hits, rs, items, 1n, budget, per, since, who, h))

# every excerpt fits a question with neither since nor authors
def any_fits(xs: List<&2, E.Ex>) -> {D3.all_fit(xs, None{}, []) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, rest}:
      match x:
        case E.Ex{rec, _ps}:
          match rec:
            case R.Record{_id, _ts, _source, _author, _thread, _parent, _paras, _ptr}:
              any_fits(rest)

def Laws.none_else_delivered(hits, rs, since, who, names, budget, per):
  match since who:
    case None{} Nil{}:
      any_fits(D3.delivered(An.Answer.of(hits, rs, None{}, [], names, budget, per)))
    case None{} Con{+name, +rest}:
      +on = An.Answer.only(rs, hits, None{}, name <> rest)
      over_fit(hits, on, names, budget, per, An.Answer.left(Nat.sub(An.Answer.count(rs), An.Answer.count(on))),
        None{}, name <> rest, without_clean(rs, An.Answer.outs(hits, None{}, name <> rest)))
    case Some{+at} +who:
      +on = An.Answer.only(rs, hits, Some{at}, who)
      over_fit(hits, on, names, budget, per, An.Answer.left(Nat.sub(An.Answer.count(rs), An.Answer.count(on))),
        Some{at}, who, without_clean(rs, An.Answer.outs(hits, Some{at}, who)))

# --- what a read so left names ---

# True when a label is named and not left out
def rid(hit: Bool, out: Bool) -> Bool:
  Bool.and(hit, Bool.not(out))

# nothing is had of what is left out
def none_rid(y: Bool) -> {rid(y, True{}) == False{} : Bool}:
  match y:
    case False{}:
      {==}
    case True{}:
      {==}

# whether a label is among those kept when one is left out, by whether it is
# that one
def mem_put.out(
  c: Bool,
  +t: String,
  +l: String,
  +x: Bool,
  +y: Bool,
  +out: List<&2, S.Shard.Label()>,
  +ec: {String.eq(t, l) == c : Bool},
  eb: {E.Excerpt.known(l, out) == True{} : Bool},
  ek: {x == rid(y, E.Excerpt.known(t, out)) : Bool}
) -> {x == rid(Bool.or(c, y), E.Excerpt.known(t, out)) : Bool}:
  match c:
    case False{}:
      ek
    case True{}:
      +same = Equal.trans(Bool, E.Excerpt.known(t, out), E.Excerpt.known(l, out), True{},
        Equal.cong(String, Bool, z => E.Excerpt.known(z, out), t, l, P1.eq_same(t, l, ec)), eb)
      %Equal.sym(Bool, E.Excerpt.known(t, out), True{}, same) : {x == Bool.not(_) : Bool}
      Equal.trans(Bool, x, rid(y, True{}), False{},
        (%same : {x == rid(y, _) : Bool}; ek), none_rid(y))

# whether a label is among those kept when one is kept, by whether it is
# that one
def mem_put.in(
  c: Bool,
  +t: String,
  +l: String,
  -x: Bool,
  -y: Bool,
  +out: List<&2, S.Shard.Label()>,
  ec: {String.eq(t, l) == c : Bool},
  eb: {E.Excerpt.known(l, out) == False{} : Bool},
  ek: {x == rid(y, E.Excerpt.known(t, out)) : Bool}
) -> {Bool.or(c, x) == rid(Bool.or(c, y), E.Excerpt.known(t, out)) : Bool}:
  match c:
    case False{}:
      ek
    case True{}:
      %Equal.sym(Bool, E.Excerpt.known(t, out), False{},
        Equal.trans(Bool, E.Excerpt.known(t, out), E.Excerpt.known(l, out), False{},
          Equal.cong(String, Bool, z => E.Excerpt.known(z, out), t, l, P1.eq_same(t, l, ec)), eb))
        : {True{} == Bool.not(_) : Bool}
      {==}

# whether a label is among those kept, one put ahead of them
def mem_put(
  b: Bool,
  +t: String,
  +l: String,
  -rank: List<&2, U32>,
  kept: List<&2, String> & List<&2, U32>,
  +ls: List<&2, String>,
  +out: List<&2, S.Shard.Label()>,
  eb: {E.Excerpt.known(l, out) == b : Bool},
  ek: {D1.mem(t, firsts(kept)) == rid(D1.mem(t, ls), E.Excerpt.known(t, out)) : Bool}
) -> {D1.mem(t, firsts(Rd.Read.without.put(b, l, rank, kept)))
    == rid(D1.mem(t, l <> ls), E.Excerpt.known(t, out)) : Bool}:
  match b:
    case True{}:
      mem_put.out(String.eq(t, l), t, l, D1.mem(t, firsts(kept)), D1.mem(t, ls), out, {==}, eb, ek)
    case False{}:
      match kept:
        case (+ks, _rks):
          mem_put.in(String.eq(t, l), t, l, D1.mem(t, ks), D1.mem(t, ls), out, {==}, eb, ek)

# a label is among those kept when it was named and is not left out
law mem_kept:
  for ls: List<&2, String>
  for rks: List<&2, U32>
  for +t: String
  for +out: List<&2, S.Shard.Label()>
  {D1.mem(t, firsts(Rd.Read.without.go(ls, rks, out))) == rid(D1.mem(t, ls), E.Excerpt.known(t, out)) : Bool}

def mem_kept(ls, rks, t, out):
  match ls rks:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_rk, _more}:
      {==}
    case Con{+l, +rest} Nil{}:
      mem_put(E.Excerpt.known(l, out), t, l, [], Rd.Read.without.go(rest, [], out), rest, out, {==},
        mem_kept(rest, [], t, out))
    case Con{+l, +rest} Con{+rk, +more}:
      mem_put(E.Excerpt.known(l, out), t, l, [rk], Rd.Read.without.go(rest, more, out), rest, out, {==},
        mem_kept(rest, more, t, out))

# the lines ps, labelled from p<idx> on, that ls names and out does not
# leave out
def picked(
  ps: List<&2, S.Shard.Line()>,
  +idx: U32,
  +ls: List<&2, String>,
  +out: List<&2, S.Shard.Label()>
) -> List<&2, S.Shard.Line()>:
  match ps:
    case Nil{}:
      []
    case Con{line, rest}:
      D1.named.if(rid(D1.mem(S.Shard.label(idx), ls), E.Excerpt.known(S.Shard.label(idx), out)), line,
        picked(rest, U32.inc(idx), ls, out))

# the lines that the kept labels name
law named_kept:
  for ps: List<&2, S.Shard.Line()>
  for +idx: U32
  for +ls: List<&2, String>
  for +rks: List<&2, U32>
  for +out: List<&2, S.Shard.Label()>
  {D1.named(ps, idx, firsts(Rd.Read.without.go(ls, rks, out))) == picked(ps, idx, ls, out) : List<&2, S.Shard.Line()>}

def named_kept(ps, idx, ls, rks, out):
  match ps:
    case Nil{}:
      {==}
    case Con{+line, +rest}:
      +kept = firsts(Rd.Read.without.go(ls, rks, out))
      %mem_kept(ls, rks, S.Shard.label(idx), out)
        : {D1.named.if(D1.mem(S.Shard.label(idx), kept), line, D1.named(rest, U32.inc(idx), kept))
          == D1.named.if(_, line, picked(rest, U32.inc(idx), ls, out)) : List<&2, S.Shard.Line()>}
      %named_kept(rest, U32.inc(idx), ls, rks, out)
        : {D1.named.if(D1.mem(S.Shard.label(idx), kept), line, D1.named(rest, U32.inc(idx), kept))
          == D1.named.if(D1.mem(S.Shard.label(idx), kept), line, _) : List<&2, S.Shard.Line()>}
      {==}

# neither of two is so when their or is not: the first
def or_not_l(a: Bool, -b: Bool, e: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      e

# and the second
def or_not_r(a: Bool, -b: Bool, e: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case False{}:
      e
    case True{}:
      Empty.absurd({b == False{} : Bool}, M2.clash(Equal.sym(Bool, True{}, False{}, e)))

# leaving out one more label, that of none of the lines, changes nothing
law picked_apart:
  for ps: List<&2, S.Shard.Line()>
  for +idx: U32
  for +ls: List<&2, String>
  for +t: String
  for +i: String
  for +n: U32
  for +out: List<&2, S.Shard.Label()>
  for h: {D1.labelled(t, S.Shard.labels.go(ps, idx)) == False{} : Bool}
  {picked(ps, idx, ls, (t, (i, n)) <> out) == picked(ps, idx, ls, out) : List<&2, S.Shard.Line()>}

def picked_apart(ps, idx, ls, t, i, n, out, h):
  match ps:
    case Nil{}:
      {==}
    case Con{(R.Record{+id, +ts, +src, +au, +th, +pt, +rps, +ptr}, P.Para{+k, +from, +to, +text}), +rest}:
      +hh = h
      +line = {(R.Record{id, ts, src, au, th, pt, rps, ptr}, P.Para{k, from, to, text}) : S.Shard.Line()}
      +lab = S.Shard.label(idx)
      +later = D1.labelled(t, S.Shard.labels.go(rest, U32.inc(idx)))
      %Equal.sym(Bool, String.eq(lab, t), False{},
        Equal.trans(Bool, String.eq(lab, t), String.eq(t, lab), False{}, P1.eq_sym(lab, t),
          or_not_l(String.eq(t, lab), later, hh)))
        : {D1.named.if(rid(D1.mem(lab, ls), List.any.if(_u => E.Excerpt.known(lab, out), _)), line,
            picked(rest, U32.inc(idx), ls, (t, (i, n)) <> out))
          == D1.named.if(rid(D1.mem(lab, ls), E.Excerpt.known(lab, out)), line, picked(rest, U32.inc(idx), ls, out))
          : List<&2, S.Shard.Line()>}
      %picked_apart(rest, U32.inc(idx), ls, t, i, n, out, or_not_r(String.eq(t, lab), later, hh))
        : {D1.named.if(rid(D1.mem(lab, ls), E.Excerpt.known(lab, out)), line,
            picked(rest, U32.inc(idx), ls, (t, (i, n)) <> out))
          == D1.named.if(rid(D1.mem(lab, ls), E.Excerpt.known(lab, out)), line, _)
          : List<&2, S.Shard.Line()>}
      {==}

# a label that is of none of the lines after one is not left out with them
def others_apart.at(
  fit: Bool,
  +t: String,
  +l: String,
  +i: String,
  +n: U32,
  +rest: List<&2, S.Shard.Label()>,
  el: {String.eq(t, l) == False{} : Bool},
  er: {E.Excerpt.known(t, rest) == False{} : Bool}
) -> {E.Excerpt.known(t, F.Filter.others.put(fit, (l, (i, n)), rest)) == False{} : Bool}:
  match fit:
    case True{}:
      er
    case False{}:
      %Equal.sym(Bool, String.eq(t, l), False{}, el)
        : {List.any.if(_u => E.Excerpt.known(t, rest), _) == False{} : Bool}
      er

# a label that is of none of the lines is not among those left out
law others_apart:
  for ps: List<&2, S.Shard.Line()>
  for +idx: U32
  for +t: String
  for +since: Maybe<&2, String>
  for +who: List<&2, String>
  for h: {D1.labelled(t, S.Shard.labels.go(ps, idx)) == False{} : Bool}
  {E.Excerpt.known(t, F.Filter.others.go(ps, idx, since, who)) == False{} : Bool}

def others_apart(ps, idx, t, since, who, h):
  match ps:
    case Nil{}:
      {==}
    case Con{(R.Record{+id, +ts, +src, +au, +th, +pt, +rps, +ptr}, P.Para{+k, +from, +to, +text}), +rest}:
      +hh = h
      +rec = {R.Record{id, ts, src, au, th, pt, rps, ptr} : R.Record}
      +later = D1.labelled(t, S.Shard.labels.go(rest, U32.inc(idx)))
      others_apart.at(F.Filter.fits(since, who, rec), t, S.Shard.label(idx), id, k,
        F.Filter.others.go(rest, U32.inc(idx), since, who),
        or_not_l(String.eq(t, S.Shard.label(idx)), later, hh),
        others_apart(rest, U32.inc(idx), t, since, who, or_not_r(String.eq(t, S.Shard.label(idx)), later, hh)))

# a line that fits is kept when it was named
def keep_line(
  hit: Bool,
  +rec: R.Record,
  +pa: P.Para,
  -more: List<&2, S.Shard.Line()>,
  +since: Maybe<&2, String>,
  +who: List<&2, String>,
  ef: {D3.fits(since, who, rec) == True{} : Bool}
) -> {D1.named.if(rid(hit, False{}), (rec, pa), D3.fitting(more, since, who))
    == D3.fitting(D1.named.if(hit, (rec, pa), more), since, who) : List<&2, S.Shard.Line()>}:
  match hit:
    case False{}:
      {==}
    case True{}:
      %Equal.sym(Bool, D3.fits(since, who, rec), True{}, ef)
        : {(rec, pa) <> D3.fitting(more, since, who)
          == D3.fitting.if(_, (rec, pa), D3.fitting(more, since, who)) : List<&2, S.Shard.Line()>}
      {==}

# a line that does not fit is not, named or not
def drop_line(
  hit: Bool,
  +rec: R.Record,
  +pa: P.Para,
  -more: List<&2, S.Shard.Line()>,
  +since: Maybe<&2, String>,
  +who: List<&2, String>,
  ef: {D3.fits(since, who, rec) == False{} : Bool}
) -> {D1.named.if(rid(hit, True{}), (rec, pa), D3.fitting(more, since, who))
    == D3.fitting(D1.named.if(hit, (rec, pa), more), since, who) : List<&2, S.Shard.Line()>}:
  match hit:
    case False{}:
      {==}
    case True{}:
      %Equal.sym(Bool, D3.fits(since, who, rec), False{}, ef)
        : {D3.fitting(more, since, who)
          == D3.fitting.if(_, (rec, pa), D3.fitting(more, since, who)) : List<&2, S.Shard.Line()>}
      {==}

# the lines, from p<idx> on, picked past those that do not fit are the
# fitting ones named
def picks_fit(
  +ps: List<&2, S.Shard.Line()>,
  +idx: U32,
  +ls: List<&2, String>,
  +since: Maybe<&2, String>,
  +who: List<&2, String>
) -> Type:
  {picked(ps, idx, ls, F.Filter.others.go(ps, idx, since, who)) == D3.fitting(D1.named(ps, idx, ls), since, who)
    : List<&2, S.Shard.Line()>}

# the lines picked past those that do not fit are the fitting ones named, a
# line ahead of the rest, by whether it fits
def picked_fit.at(
  fit: Bool,
  +rec: R.Record,
  +pa: P.Para,
  +i: String,
  +n: U32,
  +rest: List<&2, S.Shard.Line()>,
  +idx: U32,
  +ls: List<&2, String>,
  +since: Maybe<&2, String>,
  +who: List<&2, String>,
  +ef: {D3.fits(since, who, rec) == fit : Bool},
  +apart: {D1.labelled(S.Shard.label(idx), S.Shard.labels.go(rest, U32.inc(idx))) == False{} : Bool},
  ih: picks_fit(rest, U32.inc(idx), ls, since, who)
) -> {picked((rec, pa) <> rest, idx, ls,
      F.Filter.others.put(fit, (S.Shard.label(idx), (i, n)), F.Filter.others.go(rest, U32.inc(idx), since, who)))
    == D3.fitting(D1.named((rec, pa) <> rest, idx, ls), since, who) : List<&2, S.Shard.Line()>}:
  match fit:
    case True{}:
      +out = F.Filter.others.go(rest, U32.inc(idx), since, who)
      +hit = D1.mem(S.Shard.label(idx), ls)
      %Equal.sym(Bool, E.Excerpt.known(S.Shard.label(idx), out), False{},
        others_apart(rest, U32.inc(idx), S.Shard.label(idx), since, who, apart))
        : {D1.named.if(rid(hit, _), (rec, pa), picked(rest, U32.inc(idx), ls, out))
          == D3.fitting(D1.named.if(hit, (rec, pa), D1.named(rest, U32.inc(idx), ls)), since, who)
          : List<&2, S.Shard.Line()>}
      %Equal.sym(List<&2, S.Shard.Line()>, picked(rest, U32.inc(idx), ls, out),
        D3.fitting(D1.named(rest, U32.inc(idx), ls), since, who), ih)
        : {D1.named.if(rid(hit, False{}), (rec, pa), _)
          == D3.fitting(D1.named.if(hit, (rec, pa), D1.named(rest, U32.inc(idx), ls)), since, who)
          : List<&2, S.Shard.Line()>}
      keep_line(hit, rec, pa, D1.named(rest, U32.inc(idx), ls), since, who, ef)
    case False{}:
      +out = F.Filter.others.go(rest, U32.inc(idx), since, who)
      +hit = D1.mem(S.Shard.label(idx), ls)
      %Equal.sym(Bool, String.eq(S.Shard.label(idx), S.Shard.label(idx)), True{}, M6.eq_refl(S.Shard.label(idx)))
        : {D1.named.if(rid(hit, List.any.if(_u => E.Excerpt.known(S.Shard.label(idx), out), _)), (rec, pa),
            picked(rest, U32.inc(idx), ls, (S.Shard.label(idx), (i, n)) <> out))
          == D3.fitting(D1.named.if(hit, (rec, pa), D1.named(rest, U32.inc(idx), ls)), since, who)
          : List<&2, S.Shard.Line()>}
      %Equal.sym(List<&2, S.Shard.Line()>, picked(rest, U32.inc(idx), ls, (S.Shard.label(idx), (i, n)) <> out),
        picked(rest, U32.inc(idx), ls, out), picked_apart(rest, U32.inc(idx), ls, S.Shard.label(idx), i, n, out, apart))
        : {D1.named.if(rid(hit, True{}), (rec, pa), _)
          == D3.fitting(D1.named.if(hit, (rec, pa), D1.named(rest, U32.inc(idx), ls)), since, who)
          : List<&2, S.Shard.Line()>}
      %Equal.sym(List<&2, S.Shard.Line()>, picked(rest, U32.inc(idx), ls, out),
        D3.fitting(D1.named(rest, U32.inc(idx), ls), since, who), ih)
        : {D1.named.if(rid(hit, True{}), (rec, pa), _)
          == D3.fitting(D1.named.if(hit, (rec, pa), D1.named(rest, U32.inc(idx), ls)), since, who)
          : List<&2, S.Shard.Line()>}
      drop_line(hit, rec, pa, D1.named(rest, U32.inc(idx), ls), since, who, ef)

# the lines picked past those that do not fit are the fitting ones named
law picked_fit:
  for ps: List<&2, S.Shard.Line()>
  for +idx: U32
  for +ls: List<&2, String>
  for +since: Maybe<&2, String>
  for +who: List<&2, String>
  for own: {D3.own_labels(S.Shard.labels.go(ps, idx)) == True{} : Bool}
  {picked(ps, idx, ls, F.Filter.others.go(ps, idx, since, who))
    == D3.fitting(D1.named(ps, idx, ls), since, who) : List<&2, S.Shard.Line()>}

def picked_fit(ps, idx, ls, since, who, own):
  match ps:
    case Nil{}:
      {==}
    case Con{(R.Record{+id, +ts, +src, +au, +th, +pt, +rps, +ptr}, P.Para{+k, +from, +to, +text}), +rest}:
      +hh = own
      +rec = {R.Record{id, ts, src, au, th, pt, rps, ptr} : R.Record}
      +later = S.Shard.labels.go(rest, U32.inc(idx))
      +lab = S.Shard.label(idx)
      picked_fit.at(F.Filter.fits(since, who, rec), rec, P.Para{k, from, to, text}, id, k, rest, idx, ls, since, who,
        Equal.sym(Bool, F.Filter.fits(since, who, rec), D3.fits(since, who, rec), Laws.fits_is_fits(since, who, rec)),
        so_not(D1.labelled(lab, later), M2.and_l(Bool.not(D1.labelled(lab, later)), D3.own_labels(later), hh)),
        picked_fit(rest, U32.inc(idx), ls, since, who,
          M2.and_r(Bool.not(D1.labelled(lab, later)), D3.own_labels(later), hh)))

# --- the reads of a run without what is left out of each shard ---

# the first labels a read keeps of those it had, by whether it came back
def named_read(
  ok: Bool,
  +ps: List<&2, S.Shard.Line()>,
  +labels: List<&2, String>,
  +ranks: List<&2, U32>,
  +out: List<&2, S.Shard.Label()>
) -> {D1.named(ps, 1, Bool.pick(List<&2, String>, ok, firsts(Rd.Read.without.go(labels, ranks, out)), []))
    == picked(ps, 1, Bool.pick(List<&2, String>, ok, labels, []), out) : List<&2, S.Shard.Line()>}:
  match ok:
    case False{}:
      named_kept(ps, 1, [], [], out)
    case True{}:
      named_kept(ps, 1, labels, ranks, out)

# what is resolved of a found read, or of what is found after it
def found_labels(
  b: Bool,
  -rd: Rd.Read,
  -later: Maybe<&2, Rd.Read>
) -> {Rd.Read.labels(Rd.Read.find.if(b, rd, _u => later))
    == Bool.pick(List<&2, String>, b, Rd.Read.labels(Some{rd}), Rd.Read.labels(later)) : List<&2, String>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# what is resolved on a shard of a read with kept labels and those after it
def with_labels(
  +shard: U32,
  -inst: String,
  -labels: List<&2, String>,
  -ranks: List<&2, U32>,
  -ok: Bool,
  -why: String,
  -pn: U32,
  -pm: U32,
  -cn: U32,
  -ms: U32,
  kept: List<&2, String> & List<&2, U32>,
  +num: U32,
  -later: List<&2, Rd.Read>
) -> {Rd.Read.labels(Rd.Read.find(num, Rd.Read.without.with(
      Rd.Read{shard, inst, labels, ranks, ok, why, pn, pm, cn, ms}, kept) <> later))
    == Bool.pick(List<&2, String>, U32.is_eq(shard, num), Bool.pick(List<&2, String>, ok, firsts(kept), []),
      Rd.Read.labels(Rd.Read.find(num, later))) : List<&2, String>}:
  match kept:
    case (ls, rks):
      found_labels(U32.is_eq(shard, num), Rd.Read{shard, inst, ls, rks, ok, why, pn, pm, cn, ms},
        Rd.Read.find(num, later))

# the lines named by the first read of a shard or by a later one, by whether
# the first is of that shard
def reads_left.at(
  b: Bool,
  +ps: List<&2, S.Shard.Line()>,
  +shard: U32,
  +num: U32,
  +labels: List<&2, String>,
  +ranks: List<&2, U32>,
  +ok: Bool,
  +outs: List<&2, Rd.Out>,
  -left: List<&2, String>,
  -had: List<&2, String>,
  eb: {U32.is_eq(shard, num) == b : Bool},
  ih: {D1.named(ps, 1, left) == picked(ps, 1, had, Rd.Read.out(num, outs)) : List<&2, S.Shard.Line()>}
) -> {D1.named(ps, 1, Bool.pick(List<&2, String>, b, Bool.pick(List<&2, String>, ok,
        firsts(Rd.Read.without.go(labels, ranks, Rd.Read.out(shard, outs))), []), left))
    == picked(ps, 1, Bool.pick(List<&2, String>, b, Bool.pick(List<&2, String>, ok, labels, []), had),
      Rd.Read.out(num, outs)) : List<&2, S.Shard.Line()>}:
  match b:
    case False{}:
      ih
    case True{}:
      %P2.u32_same(shard, num, eb)
        : {D1.named(ps, 1, Bool.pick(List<&2, String>, ok,
            firsts(Rd.Read.without.go(labels, ranks, Rd.Read.out(shard, outs))), []))
          == picked(ps, 1, Bool.pick(List<&2, String>, ok, labels, []), Rd.Read.out(_, outs))
          : List<&2, S.Shard.Line()>}
      named_read(ok, ps, labels, ranks, Rd.Read.out(shard, outs))

# what the reads name of a shard without what is left out of each is what
# they named but for what is left out of that one
law reads_left:
  for rs: List<&2, Rd.Read>
  for +num: U32
  for +outs: List<&2, Rd.Out>
  for +ps: List<&2, S.Shard.Line()>
  {D1.named(ps, 1, Rd.Read.labels(Rd.Read.find(num, Rd.Read.without(rs, outs))))
    == picked(ps, 1, Rd.Read.labels(Rd.Read.find(num, rs)), Rd.Read.out(num, outs)) : List<&2, S.Shard.Line()>}

def reads_left(rs, num, outs, ps):
  match rs:
    case Nil{}:
      named_kept(ps, 1, [], [], Rd.Read.out(num, outs))
    case Con{Rd.Read{+shard, +inst, +labels, +ranks, +ok, +why, +pn, +pm, +cn, +ms}, +rest}:
      +left = Rd.Read.labels(Rd.Read.find(num, Rd.Read.without(rest, outs)))
      +had = Rd.Read.labels(Rd.Read.find(num, rest))
      +one = {Rd.Read{shard, inst, labels, ranks, ok, why, pn, pm, cn, ms} : Rd.Read}
      %Equal.sym(List<&2, String>,
        Rd.Read.labels(Rd.Read.find(num, Rd.Read.without(one <> rest, outs))),
        Bool.pick(List<&2, String>, U32.is_eq(shard, num), Bool.pick(List<&2, String>, ok,
          firsts(Rd.Read.without.go(labels, ranks, Rd.Read.out(shard, outs))), []), left),
        with_labels(shard, inst, labels, ranks, ok, why, pn, pm, cn, ms,
          Rd.Read.without.go(labels, ranks, Rd.Read.out(shard, outs)), num, Rd.Read.without(rest, outs)))
        : {D1.named(ps, 1, _) == picked(ps, 1, Rd.Read.labels(Rd.Read.find(num, one <> rest)), Rd.Read.out(num, outs))
          : List<&2, S.Shard.Line()>}
      %Equal.sym(List<&2, String>, Rd.Read.labels(Rd.Read.find(num, one <> rest)),
        Bool.pick(List<&2, String>, U32.is_eq(shard, num), Bool.pick(List<&2, String>, ok, labels, []), had),
        found_labels(U32.is_eq(shard, num), one, Rd.Read.find(num, rest)))
        : {D1.named(ps, 1, Bool.pick(List<&2, String>, U32.is_eq(shard, num), Bool.pick(List<&2, String>, ok,
            firsts(Rd.Read.without.go(labels, ranks, Rd.Read.out(shard, outs))), []), left))
          == picked(ps, 1, _, Rd.Read.out(num, outs)) : List<&2, S.Shard.Line()>}
      reads_left.at(U32.is_eq(shard, num), ps, shard, num, labels, ranks, ok, outs, left, had, {==},
        reads_left(rest, num, outs, ps))

# --- what is left out of a shard is its own ---

# no labels, whether they are the shard's or not
def none_if(b: Bool) -> {Rd.Read.out.if(b, []) == [] : List<&2, S.Shard.Label()>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# what is left out under a number with one more shard's labels ahead
def out_put(
  o: List<&2, S.Shard.Label()>,
  +n: U32,
  +num: U32,
  +rest: List<&2, Rd.Out>
) -> {Rd.Read.out(num, Rd.Read.out.put(o, n, rest))
    == List.append(&2, S.Shard.Label(), Rd.Read.out.if(U32.is_eq(n, num), o), Rd.Read.out(num, rest))
    : List<&2, S.Shard.Label()>}:
  match o:
    case Nil{}:
      %Equal.sym(List<&2, S.Shard.Label()>, Rd.Read.out.if(U32.is_eq(n, num), []), [], none_if(U32.is_eq(n, num)))
        : {Rd.Read.out(num, rest) == List.append(&2, S.Shard.Label(), _, Rd.Read.out(num, rest))
          : List<&2, S.Shard.Label()>}
      {==}
    case Con{_one, _more}:
      {==}

# nothing is left out under a number no shard has
law out_none:
  for hits: List<&2, S.Shard>
  for +num: U32
  for +since: Maybe<&2, String>
  for +who: List<&2, String>
  for h: {D3.numbered(num, hits) == False{} : Bool}
  {Rd.Read.out(num, An.Answer.outs(hits, since, who)) == [] : List<&2, S.Shard.Label()>}

def out_none(hits, num, since, who, h):
  match hits:
    case Nil{}:
      {==}
    case Con{+one, +rest}:
      +hh = h
      +o = F.Filter.others(one, since, who)
      +later = An.Answer.outs(rest, since, who)
      %Equal.sym(List<&2, S.Shard.Label()>, Rd.Read.out(num, Rd.Read.out.put(o, Rd.Read.n(one), later)),
        List.append(&2, S.Shard.Label(), Rd.Read.out.if(U32.is_eq(Rd.Read.n(one), num), o), Rd.Read.out(num, later)),
        out_put(o, Rd.Read.n(one), num, later)) : {_ == [] : List<&2, S.Shard.Label()>}
      %Equal.sym(Bool, U32.is_eq(Rd.Read.n(one), num), False{},
        or_not_l(U32.is_eq(Rd.Read.n(one), num), D3.numbered(num, rest), hh))
        : {List.append(&2, S.Shard.Label(), Rd.Read.out.if(_, o), Rd.Read.out(num, later)) == []
          : List<&2, S.Shard.Label()>}
      out_none(rest, num, since, who, or_not_r(U32.is_eq(Rd.Read.n(one), num), D3.numbered(num, rest), hh))

# or true is true
def or_true(b: Bool) -> {Bool.or(b, True{}) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# a shard among others, and that its number is one of theirs
def counted(sh: S.Shard, hits: List<&2, S.Shard>) -> Type:
  Pair(D2.Elem(S.Shard, sh, hits), {D3.numbered(Rd.Read.n(sh), hits) == True{} : Bool})

# with one more shard ahead
def counted_later(
  +one: S.Shard,
  +sh: S.Shard,
  +rest: List<&2, S.Shard>,
  h: counted(sh, rest)
) -> counted(sh, one <> rest):
  match h:
    case (hs, e):
      (Inr{hs}, %Equal.sym(Bool, D3.numbered(Rd.Read.n(sh), rest), True{}, e)
        : {Bool.or(U32.is_eq(Rd.Read.n(one), Rd.Read.n(sh)), _) == True{} : Bool}
        or_true(U32.is_eq(Rd.Read.n(one), Rd.Read.n(sh))))

# a shard among others is one of their numbers
law numbered_elem:
  for hits: List<&2, S.Shard>
  for +sh: S.Shard
  for hs: D2.Elem(S.Shard, sh, hits)
  counted(sh, hits)

def numbered_elem(hits, sh, hs):
  match hits:
    case Nil{}:
      Empty.absurd(counted(sh, []), hs)
    case Con{+one, +rest}:
      match hs:
        case Inl{+e}:
          (Inl{e}, %e : {Bool.or(U32.is_eq(Rd.Read.n(_), Rd.Read.n(sh)), D3.numbered(Rd.Read.n(sh), rest))
              == True{} : Bool}
            %Equal.sym(Bool, U32.is_eq(Rd.Read.n(sh), Rd.Read.n(sh)), True{}, P2.u32_refl(Rd.Read.n(sh)))
              : {Bool.or(_, D3.numbered(Rd.Read.n(sh), rest)) == True{} : Bool}
            {==})
        case Inr{later}:
          counted_later(one, sh, rest, numbered_elem(rest, sh, later))

# a shard after one of another number: its number is not that one's
def other_number.at(
  b: Bool,
  +one: S.Shard,
  +sh: S.Shard,
  +rest: List<&2, S.Shard>,
  eb: {U32.is_eq(Rd.Read.n(one), Rd.Read.n(sh)) == b : Bool},
  +hn: {D3.numbered(Rd.Read.n(one), rest) == False{} : Bool},
  hs: {D3.numbered(Rd.Read.n(sh), rest) == True{} : Bool}
) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, M2.clash(Equal.trans(Bool, False{},
        D3.numbered(Rd.Read.n(one), rest), True{}, Equal.sym(Bool, D3.numbered(Rd.Read.n(one), rest), False{}, hn),
        %Equal.sym(U32, Rd.Read.n(one), Rd.Read.n(sh), P2.u32_same(Rd.Read.n(one), Rd.Read.n(sh), eb))
          : {D3.numbered(_, rest) == True{} : Bool}
        hs)))

# what is left out under a shard's number by the shards rest is its own
def own_out(
  +sh: S.Shard,
  rest: List<&2, S.Shard>,
  +since: Maybe<&2, String>,
  +who: List<&2, String>
) -> Type:
  {Rd.Read.out(Rd.Read.n(sh), An.Answer.outs(rest, since, who)) == F.Filter.others(sh, since, who)
    : List<&2, S.Shard.Label()>}

# what is left out under the number of a shard after another of the run
def out_own.later(
  +one: S.Shard,
  +sh: S.Shard,
  +rest: List<&2, S.Shard>,
  +since: Maybe<&2, String>,
  +who: List<&2, String>,
  +apart: {D3.numbered(Rd.Read.n(one), rest) == False{} : Bool},
  hs: counted(sh, rest),
  ih: D2.Elem(S.Shard, sh, rest) -> own_out(sh, rest, since, who)
) -> {List.append(&2, S.Shard.Label(),
      Rd.Read.out.if(U32.is_eq(Rd.Read.n(one), Rd.Read.n(sh)), F.Filter.others(one, since, who)),
      Rd.Read.out(Rd.Read.n(sh), An.Answer.outs(rest, since, who)))
    == F.Filter.others(sh, since, who) : List<&2, S.Shard.Label()>}:
  match hs:
    case (el, en):
      %Equal.sym(Bool, U32.is_eq(Rd.Read.n(one), Rd.Read.n(sh)), False{},
        other_number.at(U32.is_eq(Rd.Read.n(one), Rd.Read.n(sh)), one, sh, rest, {==}, apart, en))
        : {List.append(&2, S.Shard.Label(), Rd.Read.out.if(_, F.Filter.others(one, since, who)),
            Rd.Read.out(Rd.Read.n(sh), An.Answer.outs(rest, since, who)))
          == F.Filter.others(sh, since, who) : List<&2, S.Shard.Label()>}
      ih(el)

# what is left out under the number of a shard of the run is the labels the
# question does not ask for there
law out_own:
  for hits: List<&2, S.Shard>
  for +sh: S.Shard
  for hs: D2.Elem(S.Shard, sh, hits)
  for +since: Maybe<&2, String>
  for +who: List<&2, String>
  for h: {D3.own_numbers(hits) == True{} : Bool}
  {Rd.Read.out(Rd.Read.n(sh), An.Answer.outs(hits, since, who)) == F.Filter.others(sh, since, who)
    : List<&2, S.Shard.Label()>}

def out_own(hits, sh, hs, since, who, h):
  match hits:
    case Nil{}:
      Empty.absurd({[] == F.Filter.others(sh, since, who) : List<&2, S.Shard.Label()>}, hs)
    case Con{+one, +rest}:
      match hs:
        case Inl{+e}:
          +hh = h
          +o = F.Filter.others(one, since, who)
          +num = Rd.Read.n(sh)
          +later = An.Answer.outs(rest, since, who)
          +apart = {so_not(D3.numbered(Rd.Read.n(one), rest),
            M2.and_l(Bool.not(D3.numbered(Rd.Read.n(one), rest)), D3.own_numbers(rest), hh))
            : {D3.numbered(Rd.Read.n(one), rest) == False{} : Bool}}
          %Equal.sym(List<&2, S.Shard.Label()>, Rd.Read.out(num, Rd.Read.out.put(o, Rd.Read.n(one), later)),
            List.append(&2, S.Shard.Label(), Rd.Read.out.if(U32.is_eq(Rd.Read.n(one), num), o),
              Rd.Read.out(num, later)),
            out_put(o, Rd.Read.n(one), num, later))
            : {_ == F.Filter.others(sh, since, who) : List<&2, S.Shard.Label()>}
          %Equal.sym(S.Shard, sh, one, e)
            : {List.append(&2, S.Shard.Label(), Rd.Read.out.if(U32.is_eq(Rd.Read.n(one), Rd.Read.n(_)), o),
                Rd.Read.out(Rd.Read.n(_), later)) == F.Filter.others(_, since, who) : List<&2, S.Shard.Label()>}
          %Equal.sym(Bool, U32.is_eq(Rd.Read.n(one), Rd.Read.n(one)), True{}, P2.u32_refl(Rd.Read.n(one)))
            : {List.append(&2, S.Shard.Label(), Rd.Read.out.if(_, o), Rd.Read.out(Rd.Read.n(one), later)) == o
              : List<&2, S.Shard.Label()>}
          %Equal.sym(List<&2, S.Shard.Label()>, Rd.Read.out(Rd.Read.n(one), later), [],
            out_none(rest, Rd.Read.n(one), since, who, apart))
            : {List.append(&2, S.Shard.Label(), o, _) == o : List<&2, S.Shard.Label()>}
          M5.lapp_nil(S.Shard.Label(), o)
        case Inr{later_on}:
          +hh = h
          +o = F.Filter.others(one, since, who)
          +num = Rd.Read.n(sh)
          +later = An.Answer.outs(rest, since, who)
          +apart = {so_not(D3.numbered(Rd.Read.n(one), rest),
            M2.and_l(Bool.not(D3.numbered(Rd.Read.n(one), rest)), D3.own_numbers(rest), hh))
            : {D3.numbered(Rd.Read.n(one), rest) == False{} : Bool}}
          %Equal.sym(List<&2, S.Shard.Label()>, Rd.Read.out(num, Rd.Read.out.put(o, Rd.Read.n(one), later)),
            List.append(&2, S.Shard.Label(), Rd.Read.out.if(U32.is_eq(Rd.Read.n(one), num), o),
              Rd.Read.out(num, later)),
            out_put(o, Rd.Read.n(one), num, later))
            : {_ == F.Filter.others(sh, since, who) : List<&2, S.Shard.Label()>}
          out_own.later(one, sh, rest, since, who, apart, numbered_elem(rest, sh, later_on),
            x => out_own(rest, sh, x, since, who,
              M2.and_r(Bool.not(D3.numbered(Rd.Read.n(one), rest)), D3.own_numbers(rest), hh)))

# every line fits a question with neither since nor authors
def lines_any(
  ps: List<&2, S.Shard.Line()>
) -> {ps == D3.fitting(ps, None{}, []) : List<&2, S.Shard.Line()>}:
  match ps:
    case Nil{}:
      {==}
    case Con{(R.Record{+id, +ts, +src, +au, +th, +pt, +rps, +ptr}, +pa), +rest}:
      Equal.cong(List<&2, S.Shard.Line()>, List<&2, S.Shard.Line()>,
        x => (R.Record{id, ts, src, au, th, pt, rps, ptr}, pa) <> x, rest, D3.fitting(rest, None{}, []),
        lines_any(rest))

# what the reads name of a shard without what does not fit
def alone_left(
  +hits: List<&2, S.Shard>,
  +rs: List<&2, Rd.Read>,
  +since: Maybe<&2, String>,
  +who: List<&2, String>,
  +sh: S.Shard,
  hs: D2.Elem(S.Shard, sh, hits),
  +hn: {D3.own_numbers(hits) == True{} : Bool},
  hl: {D3.own_labels(S.Shard.labels(sh)) == True{} : Bool}
) -> {D3.lines_named(sh, D3.of_shard(sh, Rd.Read.without(rs, An.Answer.outs(hits, since, who))))
    == D3.fitting(D3.lines_named(sh, D3.of_shard(sh, rs)), since, who) : List<&2, S.Shard.Line()>}:
  match sh:
    case S.Shard{+n, +items, +sources, +chars, +frozen}:
      +one = {S.Shard{n, items, sources, chars, frozen} : S.Shard}
      +outs = An.Answer.outs(hits, since, who)
      +left = Rd.Read.labels(Rd.Read.find(n, Rd.Read.without(rs, outs)))
      +had = Rd.Read.labels(Rd.Read.find(n, rs))
      +lines = S.Shard.lines(items)
      %Equal.sym(List<&2, S.Shard.Line()>, D1.lines(E.Excerpt.items(items, 1, left)),
        D1.named(D1.items.cover(items), 1, left), P3.items_lines(items, 1, left))
        : {_ == D3.fitting(D1.lines(E.Excerpt.items(items, 1, had)), since, who) : List<&2, S.Shard.Line()>}
      %Equal.sym(List<&2, S.Shard.Line()>, D1.lines(E.Excerpt.items(items, 1, had)),
        D1.named(D1.items.cover(items), 1, had), P3.items_lines(items, 1, had))
        : {D1.named(D1.items.cover(items), 1, left) == D3.fitting(_, since, who) : List<&2, S.Shard.Line()>}
      %M4.lines_same(items)
        : {D1.named(_, 1, left) == D3.fitting(D1.named(_, 1, had), since, who) : List<&2, S.Shard.Line()>}
      %Equal.sym(List<&2, S.Shard.Line()>, D1.named(lines, 1, left), picked(lines, 1, had, Rd.Read.out(n, outs)),
        reads_left(rs, n, outs, lines))
        : {_ == D3.fitting(D1.named(lines, 1, had), since, who) : List<&2, S.Shard.Line()>}
      %Equal.sym(List<&2, S.Shard.Label()>, Rd.Read.out(n, outs), F.Filter.others(one, since, who),
        out_own(hits, one, hs, since, who, hn))
        : {picked(lines, 1, had, _) == D3.fitting(D1.named(lines, 1, had), since, who) : List<&2, S.Shard.Line()>}
      picked_fit(lines, 1, had, since, who, hl)

def Laws.fitting_alone(hits, rs, since, who, sh, hs, numbers, labels):
  match since who:
    case None{} Nil{}:
      lines_any(D3.lines_named(sh, D3.of_shard(sh, rs)))
    case None{} Con{+name, +rest}:
      alone_left(hits, rs, None{}, name <> rest, sh, hs, numbers, labels)
    case Some{+at} +who:
      alone_left(hits, rs, Some{at}, who, sh, hs, numbers, labels)
