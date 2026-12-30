# proofs of laws/CallAnswersAsItsProcess.bend
import Base
import ../src/call.bend as C
import ../laws/CallAnswersAsItsProcess.bend as Laws

def Laws.answers_the_same(res, err):
  match res:
    case Done{_text}:
      {==}
    case Fail{_why}:
      {==}

# refused with either status that is not an answer's
def not_done(
  no: Bool,
  +code: U32,
  +out: String,
  +err: String
) -> {Laws.refused(C.Call.heard.if(False{}, no, code, out, err)) == True{} : Bool}:
  match no:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.ended_is_refused(code, out, err, done):
  %Equal.sym(Bool, U32.is_eq(code, 0), False{}, done)
    : {Laws.refused(C.Call.heard.if(_, U32.is_eq(code, 3), code, out, err)) == True{} : Bool}
  not_done(U32.is_eq(code, 3), code, out, err)

def Laws.unrun_is_refused(_code, _why):
  {==}

def Laws.why_example(_u):
  {==}
