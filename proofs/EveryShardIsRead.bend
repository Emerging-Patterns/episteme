# proofs of laws/EveryShardIsRead.bend
import Base
import ../src/shard.bend as S
import ../src/read.bend as Rd
import ../laws/EveryShardIsRead.bend as Laws
import ../laws/EachShardHasItsFirstRead.bend as L1
import ./EachShardHasItsFirstRead.bend as P1

# putting a found read or a failed one adds one read
law put_len:
  for got: Maybe<&2, Rd.Read>
  for num: U32
  for rest: List<&2, Rd.Read>
  {List.length(&2, Rd.Read, Rd.Read.ordered.put(got, num, rest))
    == 1n+List.length(&2, Rd.Read, rest) : Nat}

def put_len(got, _num, _rest):
  match got:
    case None{}:
      {==}
    case Some{_rd}:
      {==}

# one read per shard of those beside their reads
law of_len:
  for ss: List<&2, S.Shard>
  for +rs: List<&2, Rd.Read>
  {List.length(&2, Rd.Read, Rd.Read.ordered.of(L1.looked_up(ss, rs))) == List.length(&2, S.Shard, ss) : Nat}

def of_len(ss, rs):
  match ss:
    case Nil{}:
      {==}
    case Con{+sh, +rest}:
      Equal.trans(Nat,
        List.length(&2, Rd.Read, Rd.Read.ordered.put(Rd.Read.find(Rd.Read.n(sh), rs),
          Rd.Read.n(sh), Rd.Read.ordered.of(L1.looked_up(rest, rs)))),
        1n+List.length(&2, Rd.Read, Rd.Read.ordered.of(L1.looked_up(rest, rs))),
        1n+List.length(&2, S.Shard, rest),
        put_len(Rd.Read.find(Rd.Read.n(sh), rs), Rd.Read.n(sh), Rd.Read.ordered.of(L1.looked_up(rest, rs))),
        Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Rd.Read, Rd.Read.ordered.of(L1.looked_up(rest, rs))),
          List.length(&2, S.Shard, rest), of_len(rest, rs)))

# one read per shard
def ordered_len(
  +ss: List<&2, S.Shard>,
  +rs: List<&2, Rd.Read>
) -> {List.length(&2, Rd.Read, Rd.Read.ordered(ss, rs)) == List.length(&2, S.Shard, ss) : Nat}:
  %Equal.sym(List<&2, Rd.Read.Beside()>, Rd.Read.beside(ss, rs), L1.looked_up(ss, rs), P1.go_looked_up(ss, rs, 0))
    : {List.length(&2, Rd.Read, Rd.Read.ordered.of(_)) == List.length(&2, S.Shard, ss) : Nat}
  of_len(ss, rs)

def Laws.ordered_length(ss, rs):
  ordered_len(ss, rs)
