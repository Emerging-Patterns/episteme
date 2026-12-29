# proofs of laws/ShowRunsCommandOutput.bend
import Base
import ../src/cli.bend as Cl
import ../laws/ShowRunsCommandOutput.bend as Laws

def Laws.ran_done(_code, _out, _err):
  {==}

def Laws.ran_failed(_code, _why):
  {==}

def Laws.fits_done(_code, _out, _err):
  {==}

def Laws.fits_failed(code, why, not):
  %Equal.sym(Bool, U32.is_eq(code, 27), False{}, not)
    : {Bool.pick(Maybe<&2, Cl.Shown>, _, None{}, Some{Cl.Cli.ran(Fail{(code, why)})})
        == Some{Cl.Shown{"", "episteme: " ++ why}}
        : Maybe<&2, Cl.Shown>}
  {==}

def Laws.fits_over(_why):
  {==}

def Laws.files_say(_out, _err, _repo, _hash):
  {==}
