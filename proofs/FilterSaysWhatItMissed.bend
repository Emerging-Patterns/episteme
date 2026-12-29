# proofs of laws/FilterSaysWhatItMissed.bend
import Base
import ../src/filter.bend as F
import ../laws/FilterSaysWhatItMissed.bend as Laws

# a text put ahead of a list or left out stays there when more is appended
law put_append:
  for met: Bool
  for +text: String
  for +xs: List<&2, String>
  for +ys: List<&2, String>
  {F.Filter.unmet.if(met, text, List.append(&2, String, xs, ys))
    == List.append(&2, String, F.Filter.unmet.if(met, text, xs), ys)
    : List<&2, String>}

def put_append(met, _text, _xs, _ys):
  match met:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.missed_is_said(before, after, sel, shards, none):
  match before:
    case Nil{}:
      %Equal.sym(Bool, F.Filter.met(sel, shards), False{}, none)
        : {F.Filter.unmet.if(_, F.Filter.text(sel), F.Filter.unmet(after, shards))
            == F.Filter.text(sel) <> F.Filter.unmet(after, shards)
            : List<&2, String>}
      {==}
    case Con{+one, +rest}:
      %Equal.sym(List<&2, String>, F.Filter.unmet(List.append(&2, F.Sel, rest, sel <> after), shards),
          List.append(&2, String, F.Filter.unmet(rest, shards), F.Filter.text(sel) <> F.Filter.unmet(after, shards)),
          Laws.missed_is_said(rest, after, sel, shards, none))
        : {F.Filter.unmet.if(F.Filter.met(one, shards), F.Filter.text(one), _)
            == List.append(&2, String,
              F.Filter.unmet.if(F.Filter.met(one, shards), F.Filter.text(one), F.Filter.unmet(rest, shards)),
              F.Filter.text(sel) <> F.Filter.unmet(after, shards))
            : List<&2, String>}
      put_append(F.Filter.met(one, shards), F.Filter.text(one), F.Filter.unmet(rest, shards),
        F.Filter.text(sel) <> F.Filter.unmet(after, shards))

def Laws.met_is_not_said(after, sel, shards, some):
  %Equal.sym(Bool, F.Filter.met(sel, shards), True{}, some)
    : {F.Filter.unmet.if(_, F.Filter.text(sel), F.Filter.unmet(after, shards)) == F.Filter.unmet(after, shards)
        : List<&2, String>}
  {==}

# one that is met by what follows is met whatever stands before
law any_met:
  for hit: Bool
  for more: Bool
  for met: {more == True{} : Bool}
  {List.any.if(_u => more, hit) == True{} : Bool}

def any_met(hit, _more, met):
  match hit:
    case True{}:
      {==}
    case False{}:
      met

def Laws.hit_is_met(before, after, sel, srcs, hit):
  match before:
    case Nil{}:
      %Equal.sym(Bool, F.Filter.hits([sel], srcs), True{}, hit)
        : {List.any.if(_u => F.Filter.met(sel, after), _) == True{} : Bool}
      {==}
    case Con{+one, +rest}:
      any_met(F.Filter.hits([sel], one), F.Filter.met(sel, List.append(&2, List<&2, String>, rest, srcs <> after)),
        Laws.hit_is_met(rest, after, sel, srcs, hit))

def Laws.nothing_is_met(_sel):
  {==}

def Laws.line_names_it(_text):
  {==}

def Laws.whole_says_nothing(sel, shards, some):
  %Equal.sym(Bool, F.Filter.met(sel, shards), True{}, some)
    : {F.Filter.unmet.line(F.Filter.unmet.if(_, F.Filter.text(sel), [])) == "" : String}
  {==}
