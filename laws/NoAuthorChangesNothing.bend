# With no `--author` nothing changes: `Filter.who(None)` names no author, for
# a question that names none no record is left out for its author, and the
# run notice is the body it was before authors could be named
# (laws/RunNoticeNamesShards.bend, law notice_names_shards). With no since
# either, every label is taken as its reader named it
# (laws/FilterComesBeforeTheBudget.bend, law `unfiltered_as_named`).
import Base
import ../src/filter.bend as F

# LAW: no --author names no author
law author_absent_value:
  for u: Unit
  {F.Filter.who(None{}) == [] : List<&2, String>}

# LAW: a question that names no author leaves out no record for its author
law author_absent_excerpts:
  for author: String
  {F.Filter.spoken([], author) == True{} : Bool}
