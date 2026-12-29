# A source packed again has exactly the shards of its new pack, though only
# those that changed are written.
#
# One changed record among tens of thousands changes a few shards of the
# hundreds its source has: the one it is in, and those after it until a shard
# begins with the record it began with before. So an ingest compares the
# shards of the new pack with those the source has, place by place
# (`Packed.puts`), and makes the new directory of two kinds of files: the file
# of a shard that is as it was is linked there from the old directory, under
# its name, and any other shard is saved. What the directory then holds is the
# new pack (`puts_whole`), each shard under its own number (`puts_numbered`).
# What the shell links and what it saves are those two kinds, none left out
# and none more (`puts_split`). The tail is always saved, because its file
# names the batch it covers too (`tail_saved`). The shards are compared side by
# side, some at a time, which changes nothing that comes of it (`puts_halved`).
#
# Trusted, on src/store.bend: that `ln` makes a file appear under a second
# name with the bytes it has, and that no file of the store is ever written in
# place: each is saved under another name and renamed, so a file that is
# linked keeps its bytes for whoever has it under the other name.
import Base
import ../src/shard.bend as S
import ../src/packed.bend as K

# sh ahead of rest when it is there
def there(hit: Bool, sh: S.Shard, rest: List<&2, S.Shard>) -> List<&2, S.Shard>:
  match hit:
    case True{}:
      sh <> rest
    case False{}:
      rest

# what a directory holds when it is made as ps says of one that holds the
# shards olds: where a shard is linked, the one of olds at that place if it
# has the number, and where one is saved, that one
def made(olds: List<&2, S.Shard>, ps: List<&2, K.Put>) -> List<&2, S.Shard>:
  match olds ps:
    case Con{+old, rest} Con{K.Link{num}, more}:
      there(K.Packed.is(old, num), old, made(rest, more))
    case Con{_old, rest} Con{K.Save{sh}, more}:
      sh <> made(rest, more)
    case Nil{} Con{K.Link{_num}, more}:
      made([], more)
    case Nil{} Con{K.Save{sh}, more}:
      sh <> made([], more)
    case _ Nil{}:
      []

# LAW: made of links to the shards that are as they were and of the others,
# the directory holds the new pack
law puts_whole:
  for olds: List<&2, S.Shard>
  for news: List<&2, S.Shard>
  {made(olds, K.Packed.puts(olds, news)) == news : List<&2, S.Shard>}

# LAW: into however many parts the two lists are cut to be compared side by
# side, what comes of it is the same
law puts_halved:
  for cuts: Nat
  for +olds: List<&2, S.Shard>
  for +news: List<&2, S.Shard>
  {K.Packed.puts.fork(cuts, olds, news) == K.Packed.puts(olds, news) : List<&2, K.Put>}

# the number a shard is linked or saved under
def name(put: K.Put) -> U32:
  match put:
    case K.Link{num}:
      num
    case K.Save{sh}:
      K.Packed.num(sh)

# the numbers shards are linked or saved under
def names(ps: List<&2, K.Put>) -> List<&2, U32>:
  match ps:
    case Nil{}:
      []
    case Con{put, rest}:
      name(put) <> names(rest)

# the numbers of shards
def nums(ss: List<&2, S.Shard>) -> List<&2, U32>:
  match ss:
    case Nil{}:
      []
    case Con{sh, rest}:
      K.Packed.num(sh) <> nums(rest)

# LAW: each shard is linked or saved under its own number
law puts_numbered:
  for olds: List<&2, S.Shard>
  for news: List<&2, S.Shard>
  {names(K.Packed.puts(olds, news)) == nums(news) : List<&2, U32>}

# a put ahead of the rest, or None
def cons(put: K.Put, rest: Maybe<&2, List<&2, K.Put>>) -> Maybe<&2, List<&2, K.Put>>:
  match rest:
    case None{}:
      None{}
    case Some{ps}:
      Some{put <> ps}

# the links and saves of two lists, taken in turn as the kinds of ps say, to
# the end of all three, or None
def woven(ps: List<&2, K.Put>, ls: List<&2, U32>, ss: List<&2, S.Shard>) -> Maybe<&2, List<&2, K.Put>>:
  match ps ls ss:
    case Nil{} Nil{} Nil{}:
      Some{[]}
    case Con{K.Link{_num}, rest} Con{num, more} ss:
      cons(K.Link{num}, woven(rest, more, ss))
    case Con{K.Save{_sh}, rest} ls Con{sh, more}:
      cons(K.Save{sh}, woven(rest, ls, more))
    case _ _ _:
      None{}

# LAW: the numbers linked and the shards saved are all of them, in order
law puts_split:
  for ps: List<&2, K.Put>
  {woven(ps, K.Packed.links(ps), K.Packed.saves(ps)) == Some{ps} : Maybe<&2, List<&2, K.Put>>}

# LAW: a shard that is not frozen is never taken for one that was there
law tail_saved:
  for old: S.Shard
  for num: U32
  for items: List<&2, S.Item>
  for sources: List<&2, String>
  for chars: U32
  {K.Packed.same(old, S.Shard{num, items, sources, chars, False{}}) == False{} : Bool}
