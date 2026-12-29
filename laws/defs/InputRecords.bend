# the words the laws on records given as input are stated in
import Base
import ../../src/record.bend as R
import ../../src/live.bend as L
import ../../src/intake.bend as I

# a text with each digit written 0
def digits_as_0(str: String) -> String:
  match str:
    case SNil{}:
      ""
    case SCon{+chr, rest}:
      SCon{Bool.pick(Char, Char.is_digit(chr), '0', chr), digits_as_0(rest)}

# what the records give against the current records held, each on its own,
# in order
def each(+held: List<&2, R.Record>, xs: List<&2, R.Record>) -> List<&2, R.Record>:
  match xs:
    case Nil{}:
      []
    case Con{x, rest}:
      I.Intake.one(held, x, each(held, rest))

# the records of xs whose id no later record of xs has, in order
def lasts(xs: List<&2, R.Record>) -> List<&2, R.Record>:
  match xs:
    case Nil{}:
      []
    case Con{+x, +rest}:
      I.Intake.put(Bool.not(L.Live.has(L.Live.id(x), rest)), x, lasts(rest))

# h ahead of rest when keep
def lacking.if(keep: Bool, h: R.Record, rest: List<&2, R.Record>) -> List<&2, R.Record>:
  match keep:
    case True{}:
      h <> rest
    case False{}:
      rest

# the records of held whose id no record of xs has, in order
def lacking(held: List<&2, R.Record>, +xs: List<&2, R.Record>) -> List<&2, R.Record>:
  match held:
    case Nil{}:
      []
    case Con{+h, rest}:
      lacking.if(Bool.not(L.Live.has(L.Live.id(h), xs)), h, lacking(rest, xs))

# the removal of each record of hs, in order
def removals(hs: List<&2, R.Record>) -> List<&2, R.Record>:
  match hs:
    case Nil{}:
      []
    case Con{h, rest}:
      I.Intake.removal(h) <> removals(rest)
