# A file that is there and could not be read is not taken for one that is not
# there: the command stops and says which file and why.
#
# Some files of the store may be missing: a source has no `sizes` and no
# `tail.json` before its first shards are written, a store no `covered.json`
# before anything is packed, no `ids/` before an ingest wrote notes and no
# `config.json` before its first run. What reads them goes on without: there
# is no such source, nothing is packed, no id is noted, the settings are the
# defaults and are written. All of that is wrong for a file that is there:
# with too many files open (EMFILE) or a disk that fails a read (EIO) a
# source would be left out of an answer without a word, the settings written
# over with the defaults, and an ingest that takes a tail for missing packs
# new records into an empty one, over the source's first shards.
#
# `Missing.read(res)` is what a read is taken as. What was read is what was
# read (`read_is_read`). A failure whose number says that there is no such
# file, ENOENT (2), ENOTDIR (20) where a directory on the way is a file, or
# ENAMETOOLONG (36, on macOS 63) for a name longer than any file's, is none
# (`no_file_is_missing`, `no_directory_is_missing`, `no_such_name_is_missing`,
# `nor_on_macos`). A failure with any other number is that failure still,
# number and message (`others_are_failures`): those numbers are not listed, so
# one that nobody thought of is not taken for a missing file either.
#
# Trusted, not proved: every read in src/store.bend of a file or directory
# that may be missing goes through it (`Store.got`), which stops at a failure
# with the path and the reason, exit code 1; an ingest that stops so has
# removed its lock, and the next goes on where it was, as after any other
# stop.
#
# Why it is trusted: `tests/smoke.sh` takes the permission to read from each
# of these files and from the directories in turn, and finds `sources`,
# `show` and an ingest to stop with the file's name or to do as before, and
# the store to be what it was.
import Base
import ../src/missing.bend as M

# LAW: what was read is what was read
law read_is_read:
  for A: Data
  for +got: A
  {M.Missing.read(A, Done{got}) == Done{Some{got}} : Result<&1, &1, U32 & String, Maybe<&1, A>>}

# LAW: a file that nothing has the name of is missing
law no_file_is_missing:
  for A: Data
  for why: String
  {M.Missing.read(A, Fail{(2, why)}) == Done{None{}} : Result<&1, &1, U32 & String, Maybe<&1, A>>}

# LAW: and so is one that a directory is missing for, being a file
law no_directory_is_missing:
  for A: Data
  for why: String
  {M.Missing.read(A, Fail{(20, why)}) == Done{None{}} : Result<&1, &1, U32 & String, Maybe<&1, A>>}

# LAW: and one whose name is longer than a file's can be
law no_such_name_is_missing:
  for A: Data
  for why: String
  {M.Missing.read(A, Fail{(36, why)}) == Done{None{}} : Result<&1, &1, U32 & String, Maybe<&1, A>>}

# LAW: by the number macOS has for it too
law nor_on_macos:
  for A: Data
  for why: String
  {M.Missing.read(A, Fail{(63, why)}) == Done{None{}} : Result<&1, &1, U32 & String, Maybe<&1, A>>}

# LAW: every other failure is the failure it was
law others_are_failures:
  for A: Data
  for +code: U32
  for +why: String
  for file: {U32.is_eq(code, 2) == False{} : Bool}
  for directory: {U32.is_eq(code, 20) == False{} : Bool}
  for name: {U32.is_eq(code, 36) == False{} : Bool}
  for macos: {U32.is_eq(code, 63) == False{} : Bool}
  {M.Missing.read(A, Fail{(code, why)}) == Fail{(code, why)} : Result<&1, &1, U32 & String, Maybe<&1, A>>}
