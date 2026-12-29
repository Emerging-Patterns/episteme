# A directory that could not be made is taken for another run's only when
# there is one: a question's run directory, and the lock of an ingest.
#
# A question's run files lie in a directory of their own, `runs/<time>/`,
# which `mkdir` without `-p` makes, so that of two runs in one instant only
# one gets the name; the other tries the next, `<time>-1`, and up to 99. But
# mkdir fails as well when the disk is full, when there is no permission and
# when it can't be started, and no other name would do better then: `ask`
# tried a hundred, and said "no free run directory", which nobody can act on.
#
# So a failed mkdir is asked about: `Missing.made(res)` is why it made none
# (`made_is_made`, `failure_is_said`), and `Missing.taken(there, why)`, there
# being what a listing of the directory gives, passes the name over when
# there is one (`there_is_taken`), and else is that reason
# (`not_there_is_not_taken`), with which `ask` tries no other name.
#
# An ingest takes the store's lock the same way, and with a full disk was
# refused with "another ingest is running; if none is, remove it by hand" and
# the exit code of a run to be tried again, 75, when there was no lock to
# remove. That is now what it says when the lock is there; when it is not,
# the ingest stops with the reason and exit code 1.
#
# Trusted, not proved: src/ask.bend's `Ask.claim` lists the directory only
# after mkdir failed, and goes on to the next name only when it is taken;
# src/store.bend's `Store.lock` does the same with the one name it has, and
# tries it again before it stops, for the holder may just have ended.
#
# Why it is trusted: `tests/serve.sh` asks with a name that other runs have,
# and with `runs` a file; `tests/smoke.sh` ingests while the lock exists and
# where it can't be made.
import Base
import ../src/missing.bend as M

# LAW: a mkdir that ended with 0 made the directory
law made_is_made:
  for said: String & String
  {M.Missing.made(Done{(0, said)}) == Done{Unit{}} : Result<&2, &2, String, Unit>}

# LAW: one that ended with anything else did not, for the reason it printed
law failure_is_said:
  for +code: U32
  for out: String
  for +err: String
  for failed: {U32.is_eq(code, 0) == False{} : Bool}
  {M.Missing.made(Done{(code, (out, err))}) == Fail{String.trim(err)} : Result<&2, &2, String, Unit>}

# LAW: a name is another run's when a directory has it
law there_is_taken:
  for names: List<&2, String>
  for why: String
  {M.Missing.taken(Done{names}, why) == None{} : Maybe<&2, String>}

# LAW: and else there is the reason it was not made
law not_there_is_not_taken:
  for err: U32 & String
  for +why: String
  {M.Missing.taken(Fail{err}, why) == Some{why} : Maybe<&2, String>}
