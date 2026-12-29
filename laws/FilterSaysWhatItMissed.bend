# A part of a filter that selects no source is said in the answer's footer.
# `Filter.unmet(f, shards)`, of the filter's selectors and the sources of
# each shard the filter hit (before any since), is the text of each selector
# that selects none of them, in the filter's order, and
# `Filter.unmet.line` the line that names them, "" when each selected one.
# Without it a misspelt source, or a prefix without its `/`, read as a record
# with nothing on the question: an answer of no shards that gave no reason,
# or one over the filter's other sources that looked whole.
import Base
import ../src/filter.bend as F

# LAW: a selector that selects no source is among those said, where it stands
# in the filter
law missed_is_said:
  for +before: List<&2, F.Sel>
  for +after: List<&2, F.Sel>
  for +sel: F.Sel
  for +shards: List<&2, List<&2, String>>
  for none: {F.Filter.met(sel, shards) == False{} : Bool}
  {F.Filter.unmet(List.append(&2, F.Sel, before, sel <> after), shards)
    == List.append(&2, String, F.Filter.unmet(before, shards), F.Filter.text(sel) <> F.Filter.unmet(after, shards))
    : List<&2, String>}

# LAW: a selector that selects a source is not
law met_is_not_said:
  for +after: List<&2, F.Sel>
  for +sel: F.Sel
  for +shards: List<&2, List<&2, String>>
  for some: {F.Filter.met(sel, shards) == True{} : Bool}
  {F.Filter.unmet(sel <> after, shards) == F.Filter.unmet(after, shards) : List<&2, String>}

# LAW: a selector that hits one of the shards selects a source
law hit_is_met:
  for +before: List<&2, List<&2, String>>
  for +after: List<&2, List<&2, String>>
  for +sel: F.Sel
  for +srcs: List<&2, String>
  for hit: {F.Filter.hits([sel], srcs) == True{} : Bool}
  {F.Filter.met(sel, List.append(&2, List<&2, String>, before, srcs <> after)) == True{} : Bool}

# LAW: with no shard hit no selector selects a source
law nothing_is_met:
  for +sel: F.Sel
  {F.Filter.met(sel, []) == False{} : Bool}

# LAW: what the filter spelt is named in the line
law line_names_it:
  for +text: String
  {F.Filter.unmet.line([text])
    == String.concat(["no source matches ", text, "; run \"episteme sources\" to list them"])
    : String}

# LAW: a filter that missed nothing adds no line
law whole_says_nothing:
  for +sel: F.Sel
  for +shards: List<&2, List<&2, String>>
  for some: {F.Filter.met(sel, shards) == True{} : Bool}
  {F.Filter.unmet.line(F.Filter.unmet([sel], shards)) == "" : String}
