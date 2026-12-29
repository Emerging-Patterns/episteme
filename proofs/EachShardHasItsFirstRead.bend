# proofs of laws/EachShardHasItsFirstRead.bend
import Base
import ../src/shard.bend as S
import ../src/read.bend as Rd
import ../laws/EachShardHasItsFirstRead.bend as Laws
import ./MergeOrdersByTime.bend as P1
import ./lemmas/BoolFacts.bend as M1
import ./lemmas/TextOrder.bend as M2

# numbers x not above last, and last below num, by how last compared to x:
# last is below num, so x is
def under.at(
  c: Cmp,
  +x: U32,
  +last: U32,
  +num: U32,
  ec: {U32.cmp(last, x) == c : Cmp},
  ex: {Cmp.is_lt(c) == False{} : Bool},
  +en: {U32.cmp(last, num) == LT{} : Cmp}
) -> {U32.cmp(x, num) == LT{} : Cmp}:
  match c:
    case LT{}:
      Empty.absurd({U32.cmp(x, num) == LT{} : Cmp}, M1.clash(Equal.sym(Bool, True{}, False{}, ex)))
    case EQ{}:
      %M2.u32_eq(last, x, ec) : {U32.cmp(_, num) == LT{} : Cmp}
      en
    case GT{}:
      P1.u32_lt_trans(x, last, num,
        Equal.trans(Cmp, U32.cmp(x, last), M2.cflip(U32.cmp(last, x)), LT{},
          M2.u32_cmp_flip(last, x),
          Equal.cong(Cmp, Cmp, d => M2.cflip(d), U32.cmp(last, x), GT{}, ec)), en)

# a number not above last is below a num above it
def under(
  +x: U32,
  +last: U32,
  +num: U32,
  ex: {U32.is_lt(last, x) == False{} : Bool},
  en: {U32.is_lt(last, num) == True{} : Bool}
) -> {U32.cmp(x, num) == LT{} : Cmp}:
  under.at(U32.cmp(last, x), x, last, num, {==}, ex, P1.cmp_lt(U32.cmp(last, num), en))

# a number below num is not num
def not_num(
  +x: U32,
  +num: U32,
  e: {U32.cmp(x, num) == LT{} : Cmp}
) -> {U32.is_eq(x, num) == False{} : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), U32.cmp(x, num), LT{}, e)

# a number below num is not above it
def not_past(
  +x: U32,
  +num: U32,
  e: {U32.cmp(x, num) == LT{} : Cmp}
) -> {U32.is_lt(num, x) == False{} : Bool}:
  Equal.trans(Bool, U32.is_lt(num, x), Cmp.is_lt(M2.cflip(U32.cmp(x, num))), False{},
    Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(num, x), M2.cflip(U32.cmp(x, num)),
      M2.u32_cmp_flip(x, num)),
    Equal.cong(Cmp, Bool, c => Cmp.is_lt(M2.cflip(c)), U32.cmp(x, num), LT{}, e))

# finding num in rs from the first read above last on, one read of rs before
# the rest of them, by whether that one is above last
def find_after.at(
  b: Bool,
  +rd: Rd.Read,
  +rest: List<&2, Rd.Read>,
  +last: U32,
  +num: U32,
  eb: {U32.is_lt(last, Rd.Read.shard(rd)) == b : Bool},
  en: {U32.is_lt(last, num) == True{} : Bool},
  ih: {Rd.Read.find(num, Rd.Read.after(rest, last)) == Rd.Read.find(num, rest) : Maybe<&2, Rd.Read>}
) -> {Rd.Read.find(num, Rd.Read.after.if(b, rd, rest, _u => Rd.Read.after(rest, last)))
    == Rd.Read.find(num, rd <> rest)
    : Maybe<&2, Rd.Read>}:
  match b:
    case True{}:
      {==}
    case False{}:
      match rd:
        case Rd.Read{+shard, inst, labels, ranks, ok, why, pn, pm, cn, ms}:
          %Equal.sym(Bool, U32.is_eq(shard, num), False{}, not_num(shard, num, under(shard, last, num, eb, en)))
            : {Rd.Read.find(num, Rd.Read.after(rest, last))
              == Rd.Read.find.if(_, Rd.Read{shard, inst, labels, ranks, ok, why, pn, pm, cn, ms},
                _u => Rd.Read.find(num, rest))
              : Maybe<&2, Rd.Read>}
          ih

# a read numbered above last is found among those from the first above last
# on as it is among all
law find_after:
  for rs: List<&2, Rd.Read>
  for +last: U32
  for +num: U32
  for +en: {U32.is_lt(last, num) == True{} : Bool}
  {Rd.Read.find(num, Rd.Read.after(rs, last)) == Rd.Read.find(num, rs) : Maybe<&2, Rd.Read>}

def find_after(rs, last, num, en):
  match rs:
    case Nil{}:
      {==}
    case Con{+rd, +rest}:
      find_after.at(U32.is_lt(last, Rd.Read.shard(rd)), rd, rest, last, num, {==}, en,
        find_after(rest, last, num, en))

# the reads above num of those above last, one read before the rest of them,
# by whether that one is above last
def after_after.at(
  b: Bool,
  +rd: Rd.Read,
  +rest: List<&2, Rd.Read>,
  +last: U32,
  +num: U32,
  eb: {U32.is_lt(last, Rd.Read.shard(rd)) == b : Bool},
  en: {U32.is_lt(last, num) == True{} : Bool},
  ih: {Rd.Read.after(Rd.Read.after(rest, last), num) == Rd.Read.after(rest, num) : List<&2, Rd.Read>}
) -> {Rd.Read.after(Rd.Read.after.if(b, rd, rest, _u => Rd.Read.after(rest, last)), num)
    == Rd.Read.after(rd <> rest, num)
    : List<&2, Rd.Read>}:
  match b:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_lt(num, Rd.Read.shard(rd)), False{},
        not_past(Rd.Read.shard(rd), num, under(Rd.Read.shard(rd), last, num, eb, en)))
        : {Rd.Read.after(Rd.Read.after(rest, last), num)
          == Rd.Read.after.if(_, rd, rest, _u => Rd.Read.after(rest, num))
          : List<&2, Rd.Read>}
      ih

# the reads from the first above last on, from the first above a higher num
# on, are those from the first above num on
law after_after:
  for rs: List<&2, Rd.Read>
  for +last: U32
  for +num: U32
  for +en: {U32.is_lt(last, num) == True{} : Bool}
  {Rd.Read.after(Rd.Read.after(rs, last), num) == Rd.Read.after(rs, num) : List<&2, Rd.Read>}

def after_after(rs, last, num, en):
  match rs:
    case Nil{}:
      {==}
    case Con{+rd, +rest}:
      after_after.at(U32.is_lt(last, Rd.Read.shard(rd)), rd, rest, last, num, {==}, en,
        after_after(rest, last, num, en))

# what a shard is looked for in finds what all the reads do
def find_in(
  b: Bool,
  +all: List<&2, Rd.Read>,
  +last: U32,
  +num: U32,
  eb: {U32.is_lt(last, num) == b : Bool}
) -> {Rd.Read.find(num, Rd.Read.beside.in(b, Rd.Read.after(all, last), all)) == Rd.Read.find(num, all)
    : Maybe<&2, Rd.Read>}:
  match b:
    case True{}:
      find_after(all, last, num, eb)
    case False{}:
      {==}

# what is left of it for the next shard is what is left of all the reads
def after_in(
  b: Bool,
  +all: List<&2, Rd.Read>,
  +last: U32,
  +num: U32,
  eb: {U32.is_lt(last, num) == b : Bool}
) -> {Rd.Read.after(Rd.Read.beside.in(b, Rd.Read.after(all, last), all), num) == Rd.Read.after(all, num)
    : List<&2, Rd.Read>}:
  match b:
    case True{}:
      after_after(all, last, num, eb)
    case False{}:
      {==}

# the walk from any shard on, with what is left of the reads there, looks
# each shard up in all of them
law go_looked_up:
  for ss: List<&2, S.Shard>
  for +all: List<&2, Rd.Read>
  for +last: U32
  {Rd.Read.beside.go(ss, Rd.Read.after(all, last), all, last) == Laws.looked_up(ss, all)
    : List<&2, Rd.Read.Beside()>}

def go_looked_up(ss, all, last):
  match ss:
    case Nil{}:
      {==}
    case Con{+sh, +rest}:
      +num = Rd.Read.n(sh)
      +here = Rd.Read.beside.in(U32.is_lt(last, num), Rd.Read.after(all, last), all)
      %Equal.sym(List<&2, Rd.Read>, Rd.Read.after(here, num), Rd.Read.after(all, num),
        after_in(U32.is_lt(last, num), all, last, num, {==}))
        : {(sh, Rd.Read.find(num, here)) <> Rd.Read.beside.go(rest, _, all, num)
          == Laws.looked_up(sh <> rest, all)
          : List<&2, Rd.Read.Beside()>}
      %Equal.sym(Maybe<&2, Rd.Read>, Rd.Read.find(num, here), Rd.Read.find(num, all),
        find_in(U32.is_lt(last, num), all, last, num, {==}))
        : {(sh, _) <> Rd.Read.beside.go(rest, Rd.Read.after(all, num), all, num)
          == Laws.looked_up(sh <> rest, all)
          : List<&2, Rd.Read.Beside()>}
      Equal.cong(List<&2, Rd.Read.Beside()>, List<&2, Rd.Read.Beside()>,
        more => (sh, Rd.Read.find(num, all)) <> more,
        Rd.Read.beside.go(rest, Rd.Read.after(all, num), all, num), Laws.looked_up(rest, all),
        go_looked_up(rest, all, num))

def Laws.beside_first(ss, rs):
  go_looked_up(ss, rs, 0)

def Laws.beside_example(_u):
  {==}
