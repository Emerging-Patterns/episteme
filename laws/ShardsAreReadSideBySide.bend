# The shards of a question or of a source are read as they would be one after
# another: the same shards, in the same order, one for each asked for, None
# where one is missing.
#
# Their files' texts are read one by one and then parsed side by side, cut in
# two again and again (`Packed.fork`), which is most of the time a warm
# question spends on this side. Into how many parts they are cut changes
# nothing that comes of them.
import Base
import ../src/shard.bend as S
import ../src/packed.bend as K

# the shards in the texts tss, one after another
def one_by_one(tss: List<&2, K.Texts>) -> List<&2, Maybe<&2, S.Shard>>:
  match tss:
    case Nil{}:
      []
    case Con{ts, rest}:
      K.Packed.found(ts) <> one_by_one(rest)

# LAW: the texts cut in two cuts times give the shards they give read one
# after another
law side_by_side:
  for cuts: Nat
  for +tss: List<&2, K.Texts>
  {K.Packed.fork(cuts, tss) == one_by_one(tss) : List<&2, Maybe<&2, S.Shard>>}
