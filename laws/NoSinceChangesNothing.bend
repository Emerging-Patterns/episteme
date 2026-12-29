# With no `--since` nothing changes: `Filter.since.arg(None)` is `Done{None}`,
# `Filter.recent(None, ss)` is `ss`, and no record is left out for its time.
# With no author named either, every label is taken as its reader named it
# (laws/FilterComesBeforeTheBudget.bend, laws `unfiltered_as_named` and, of the
# run notice, `no_since_as_before`).
import Base
import ../src/shard.bend as S
import ../src/filter.bend as F

# LAW: no --since reads as no since
law since_absent_arg:
  for u: Unit
  {F.Filter.since.arg(None{}) == Done{None{}}
    : Result<&2, &2, String, Maybe<&2, String>>}

# LAW: no since keeps every shard, in order
law since_absent_shards:
  for ss: List<&2, S.Shard>
  {F.Filter.recent(None{}, ss) == ss : List<&2, S.Shard>}

# LAW: no since leaves out no record for its time
law since_absent_excerpts:
  for ts: String
  {F.Filter.timely(None{}, ts) == True{} : Bool}
