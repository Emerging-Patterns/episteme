# proofs of laws/AnswerOutlivesItsRunFiles.bend
import Base
import ../src/read.bend as Rd
import ../laws/AnswerOutlivesItsRunFiles.bend as Laws

def Laws.unwritten_says_why(printed, _why):
  match printed:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.unwritten_exits_with_one(_rs):
  {==}

def Laws.written_exits_as_its_reads(_rs):
  {==}
