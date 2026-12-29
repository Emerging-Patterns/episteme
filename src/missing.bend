# episteme/src/missing: whether a file that could not be read is one that is
# not there. Some of the store's files may rightly be missing: a source's
# sizes and tail before it has shards, `covered.json` before anything is
# packed, the notes of ids before there are any, `config.json` before the
# first run. A file that is there and could not be read is none of these, and
# is never taken for one (`Missing.read`, laws/UnreadableIsNotMissing.bend).
# Pure: no IO.
import Base

# whether an error's number says that there is no such file: nothing has the
# name (ENOENT, 2), a directory on the way to it is a file (ENOTDIR, 20), or
# the name is longer than a file's can be (ENAMETOOLONG, 36, on macOS 63)
def Missing.is(+code: U32) -> Bool:
  Bool.or(U32.is_eq(code, 2), Bool.or(U32.is_eq(code, 20), Bool.or(U32.is_eq(code, 36), U32.is_eq(code, 63))))

# a failed read by whether its file is missing
def Missing.if(-A: Type, missing: Bool, err: U32 & String) -> Result<&1, &1, U32 & String, Maybe<&1, A>>:
  match missing:
    case True{}:
      Done{None{}}
    case False{}:
      Fail{err}

# what a read got, None when there is no such file; any other failure is one
# still
def Missing.read(
  -A: Type,
  res: Result<&1, &1, U32 & String, A>
) -> Result<&1, &1, U32 & String, Maybe<&1, A>>:
  match res:
    case Done{got}:
      Done{Some{got}}
    case Fail{(+code, why)}:
      Missing.if(A, Missing.is(code), (code, why))
