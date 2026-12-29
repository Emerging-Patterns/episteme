# proofs of laws/ShardsAreReadSideBySide.bend
import Base
import ../src/shard.bend as S
import ../src/packed.bend as K
import ../laws/ShardsAreReadSideBySide.bend as Laws

# a list is what a number of its first and the rest make up
def cut(
  -A: Data,
  xs: List<&2, A>,
  n: Nat
) -> {List.append(&2, A, List.take(&2, A, xs, n), List.drop(&2, A, xs, n)) == xs : List<&2, A>}:
  match xs n:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+_p:
      {==}
    case Con{_x, _rest} 0n:
      {==}
    case Con{x, +rest} 1n++p:
      Equal.cong(List<&2, A>, List<&2, A>, t => Con{x, t},
        List.append(&2, A, List.take(&2, A, rest, p), List.drop(&2, A, rest, p)), rest, cut(A, rest, p))

# the code's walk is the law's
def each_same(tss: List<&2, K.Texts>) -> {K.Packed.each(tss) == Laws.one_by_one(tss) : List<&2, Maybe<&2, S.Shard>>}:
  match tss:
    case Nil{}:
      {==}
    case Con{+ts, +rest}:
      Equal.cong(List<&2, Maybe<&2, S.Shard>>, List<&2, Maybe<&2, S.Shard>>, t => Con{K.Packed.found(ts), t},
        K.Packed.each(rest), Laws.one_by_one(rest), each_same(rest))

# the texts of two lists, one after another, are those of the first and then
# of the second
def split_same(
  xs: List<&2, K.Texts>,
  +ys: List<&2, K.Texts>
) -> {List.append(&2, Maybe<&2, S.Shard>, Laws.one_by_one(xs), Laws.one_by_one(ys))
  == Laws.one_by_one(List.append(&2, K.Texts, xs, ys)) : List<&2, Maybe<&2, S.Shard>>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+ts, +rest}:
      Equal.cong(List<&2, Maybe<&2, S.Shard>>, List<&2, Maybe<&2, S.Shard>>, t => Con{K.Packed.found(ts), t},
        List.append(&2, Maybe<&2, S.Shard>, Laws.one_by_one(rest), Laws.one_by_one(ys)),
        Laws.one_by_one(List.append(&2, K.Texts, rest, ys)), split_same(rest, ys))

# laws/ShardsAreReadSideBySide.bend
def Laws.side_by_side(cuts, tss):
  match cuts:
    case 0n:
      each_same(tss)
    case 1n++less:
      +half = K.Packed.half(List.length(&2, K.Texts, tss))
      +one = List.take(&2, K.Texts, tss, half)
      +two = List.drop(&2, K.Texts, tss, half)
      %Equal.sym(List<&2, Maybe<&2, S.Shard>>, K.Packed.fork(less, one), Laws.one_by_one(one),
        Laws.side_by_side(less, one))
        : {List.append(&2, Maybe<&2, S.Shard>, _, K.Packed.fork(less, two)) == Laws.one_by_one(tss)
          : List<&2, Maybe<&2, S.Shard>>}
      %Equal.sym(List<&2, Maybe<&2, S.Shard>>, K.Packed.fork(less, two), Laws.one_by_one(two),
        Laws.side_by_side(less, two))
        : {List.append(&2, Maybe<&2, S.Shard>, Laws.one_by_one(one), _) == Laws.one_by_one(tss)
          : List<&2, Maybe<&2, S.Shard>>}
      Equal.trans(List<&2, Maybe<&2, S.Shard>>,
        List.append(&2, Maybe<&2, S.Shard>, Laws.one_by_one(one), Laws.one_by_one(two)),
        Laws.one_by_one(List.append(&2, K.Texts, one, two)), Laws.one_by_one(tss), split_same(one, two),
        Equal.cong(List<&2, K.Texts>, List<&2, Maybe<&2, S.Shard>>, t => Laws.one_by_one(t),
          List.append(&2, K.Texts, one, two), tss, cut(K.Texts, tss, half)))
