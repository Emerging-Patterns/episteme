# A shard of a run is taken with the first read of its number, and with none
# when no read has it, whatever order the reads come in and however many of
# them there are for a shard. `Read.beside(ss, rs)` puts each shard beside
# that read; what a run answers with, what its telemetry says of a shard and
# which shards it loads all take a shard's read from there.
#
# The reads of a run come in the shards' order but for a few, and each is then
# found where the one before it was: `Read.beside` steps through both lists
# together. This law holds it to what looking each shard up in all the reads
# (`Read.find`) gives, so that order is never relied on: reads in another
# order, a shard read twice and one not read are looked up like any other.
import Base
import ../src/shard.bend as S
import ../src/read.bend as Rd

# each shard beside what looking it up in all the reads gives
def looked_up(ss: List<&2, S.Shard>, +rs: List<&2, Rd.Read>) -> List<&2, Rd.Read.Beside()>:
  match ss:
    case Nil{}:
      []
    case Con{+sh, rest}:
      (sh, Rd.Read.find(Rd.Read.n(sh), rs)) <> looked_up(rest, rs)

# LAW: each shard is beside the read that looking its number up in all the
# reads gives, for every list of shards and every list of reads
law beside_first:
  for ss: List<&2, S.Shard>
  for +rs: List<&2, Rd.Read>
  {Rd.Read.beside(ss, rs) == looked_up(ss, rs) : List<&2, Rd.Read.Beside()>}

# a shard with this number
def numbered(num: U32) -> S.Shard:
  S.Shard{num, [], [], 0, True{}}

# LAW: an example: shard 3 is read before shard 1, shard 1 twice, shard 2 not
# at all, and the shards themselves are out of order
law beside_example:
  for u: Unit
  {Rd.Read.beside([numbered(1), numbered(2), numbered(3), numbered(1)],
      [Rd.Read.fail(3, "a", "x"), Rd.Read.fail(1, "a", "first"), Rd.Read.fail(1, "b", "second")])
    == [(numbered(1), Some{Rd.Read.fail(1, "a", "first")}), (numbered(2), None{}),
      (numbered(3), Some{Rd.Read.fail(3, "a", "x")}), (numbered(1), Some{Rd.Read.fail(1, "a", "first")})]
    : List<&2, Rd.Read.Beside()>}
