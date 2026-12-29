# proofs of laws/TelemetryLineOfARun.bend
import Base
import ../laws/TelemetryLineOfARun.bend as Laws

def Laws.tele_example(_u):
  {==}

def Laws.tele_counts(_ts, _via, _question, _filter, _since, _who, _ms, _code, _why, _all, _hits, _names, _rs, _xs):
  {==}

# one octet with its gap behind it ends with a line feed
def one_whole(
  b: Bool,
  +end: U32,
  e: {U32.is_eq(end, 10) == b : Bool}
) -> {Laws.whole(end <> Laws.codes(Bool.pick(String, b, "", "\n"))) == True{} : Bool}:
  match b:
    case True{}:
      e
    case False{}:
      {==}

def Laws.gap_ends_the_line(file):
  match file:
    case Nil{}:
      {==}
    case Con{+end, Nil{}}:
      one_whole(U32.is_eq(end, 10), end, {==})
    case Con{_oct, Con{+next, +rest}}:
      Laws.gap_ends_the_line(next <> rest)

def Laws.gap_after_a_whole_line(file, e):
  match file:
    case Nil{}:
      {==}
    case Con{+end, Nil{}}:
      %Equal.sym(Bool, U32.is_eq(end, 10), True{}, e) : {Bool.pick(String, _, "", "\n") == "" : String}
      {==}
    case Con{_oct, Con{+next, +rest}}:
      Laws.gap_after_a_whole_line(next <> rest, e)
