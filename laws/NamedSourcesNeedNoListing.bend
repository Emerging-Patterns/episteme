# A question whose filter names its sources, each whole, takes them from the
# filter and does not list the store: `Filter.dirs(f)` is the directories to
# look in, or None when a selector of `f` is a prefix, which only a listing
# answers.
#
# They are the directories a listing would have given, in the order it gives
# them, each once: `Filter.dirs(f)` is ascending with no two equal, as a
# listing is (`dirs_ascending`), and a name is one of them exactly when
# `Filter.reads(f, name)`, the test each name of a listing is put to, lets it
# through (`dirs_read`). So a source two selectors name is read once, and a
# name that is no source's is never looked for.
#
# Trusted, on src/store.bend: that a directory which is not there reads as
# one of a source without shards, so a source that is named and not held
# gives what it gave when the listing did not have it. A source whose
# directory comes or goes while the question is asked is there or not at the
# moment it is looked in, as it was at the moment of the listing
# (laws/QuestionsRunWhileIngestWrites.bend).
import Base
import ../src/filter.bend as F
import ./defs/Specification.bend as D1

# LAW: the directories a filter names are ascending, no two equal
law dirs_ascending:
  for sels: List<&2, F.Sel>
  for +ds: List<&2, String>
  for e: {F.Filter.dirs(sels) == Some{ds} : Maybe<&2, List<&2, String>>}
  {D1.ascending(ds) == True{} : Bool}

# LAW: a name is one of them exactly when the filter lets it through where
# the store is listed
law dirs_read:
  for +sels: List<&2, F.Sel>
  for +ds: List<&2, String>
  for e: {F.Filter.dirs(sels) == Some{ds} : Maybe<&2, List<&2, String>>}
  for +name: String
  {D1.mem(name, ds) == F.Filter.reads(sels, name) : Bool}

# LAW: an example: a source named twice is looked for once, whatever is
# named beside it, and one prefix has the store listed
law dirs_example:
  for u: Unit
  {[F.Filter.dirs(F.Filter.parse(["b/c, a.b", "b/c"])), F.Filter.dirs(F.Filter.parse(["b", "b/"]))]
    == [Some{["a%2Eb", "b%2Fc"]}, None{}] : List<&2, Maybe<&2, List<&2, String>>>}
