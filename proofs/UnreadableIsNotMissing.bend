# proofs of laws/UnreadableIsNotMissing.bend
import Base
import ../src/missing.bend as M
import ../laws/UnreadableIsNotMissing.bend as Laws

def Laws.read_is_read(A, got):
  {==}

def Laws.no_file_is_missing(A, why):
  {==}

def Laws.no_directory_is_missing(A, why):
  {==}

def Laws.no_such_name_is_missing(A, why):
  {==}

def Laws.nor_on_macos(A, why):
  {==}

# a failure with a number that is of no missing file is the failure
def Kept(A: Data, missing: Bool, +code: U32, +why: String) -> Type:
  {M.Missing.if(A, missing, (code, why)) == Fail{(code, why)} : Result<&1, &1, U32 & String, Maybe<&1, A>>}

def Laws.others_are_failures(A, code, why, file, directory, name, macos):
  +long = Bool.or(U32.is_eq(code, 36), U32.is_eq(code, 63))
  +more = Bool.or(U32.is_eq(code, 20), long)
  %Equal.sym(Bool, U32.is_eq(code, 2), False{}, file) : Kept(A, Bool.or(_, more), code, why)
  %Equal.sym(Bool, U32.is_eq(code, 20), False{}, directory) : Kept(A, Bool.or(_, long), code, why)
  %Equal.sym(Bool, U32.is_eq(code, 36), False{}, name) : Kept(A, Bool.or(_, U32.is_eq(code, 63)), code, why)
  %Equal.sym(Bool, U32.is_eq(code, 63), False{}, macos) : Kept(A, _, code, why)
  {==}
