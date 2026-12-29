# proofs of laws/OnlyWhatIsThereIsTaken.bend
import Base
import ../src/missing.bend as M
import ../laws/OnlyWhatIsThereIsTaken.bend as Laws

def Laws.made_is_made(said):
  match said:
    case (_out, _err):
      {==}

def Laws.failure_is_said(code, _out, err, failed):
  %Equal.sym(Bool, U32.is_eq(code, 0), False{}, failed)
    : {Bool.pick(Result<&2, &2, String, Unit>, _, Done{Unit{}}, Fail{String.trim(err)})
      == Fail{String.trim(err)} : Result<&2, &2, String, Unit>}
  {==}

def Laws.there_is_taken(_names, _why):
  {==}

def Laws.not_there_is_not_taken(_err, _why):
  {==}
