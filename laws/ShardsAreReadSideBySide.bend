# The shards of a question or of a source are read as they would be one after
# another: the same shards, in the same order, one for each asked for, None
# where one is missing.
#
# Their files are read some at once, and when the last text has come they are
# parsed side by side, cut in two again and again
# (`Packed.fork`), which is most of the time a warm question spends on this
# side. Into how many parts they are cut changes nothing that comes of them.
#
# Trusted, on src/store.bend: that each text is taken where its own shard
# stands in the order, whichever of them the disk gives first
# (`Store.beside`), as the shards of a source are among those of the others
# (`Store.light.dirs`), and that no more than `Store.beside.most` files are
# open for it at once.
#
# Why it is trusted: it is Base's `IO.fork`, `IO.join` and a `Chan` of so many
# places, which no law reaches. `tests/smoke.sh` lists sixty sources with 24
# files allowed to be open.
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
