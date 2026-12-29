# What `episteme show` writes for a `git:<repo>@<hash>` pointer is `Shown`,
# its output and what goes to stderr, from what `git show` returned
# (`Cli.ran`): the command's stdout and stderr as they came when it ran,
# whatever its exit code, and when it could not be run no output and the
# reason after `episteme: ` on stderr.
#
# A patch may be of any size, and `show` holds at most `Cli.room()` bytes of
# one: `episteme serve` answers all its callers from one process, and a patch
# of forty megabytes took more memory than a server has and ended the
# questions beside it. `Cli.fits(res)` is what is shown of a command that
# had room, and `None` for one stopped because its output had none (error 27,
# EFBIG, which `Process.run` gives). In its place `show` lists the commit's
# files (`Cli.files`): what `git show --stat` returned, and after its
# stderr that the patch is not there and the command that prints it.
import Base
import ../src/cli.bend as Cl

# LAW: a command that ran shows its stdout and its stderr
law ran_done:
  for code: U32
  for +out: String
  for +err: String
  {Cl.Cli.ran(Done{(code, (out, err))}) == Cl.Shown{out, err} : Cl.Shown}

# LAW: a command that could not run shows nothing and the reason on stderr
law ran_failed:
  for code: U32
  for +why: String
  {Cl.Cli.ran(Fail{(code, why)}) == Cl.Shown{"", "episteme: " ++ why} : Cl.Shown}

# LAW: a command whose output had room is shown as it ran
law fits_done:
  for code: U32
  for +out: String
  for +err: String
  {Cl.Cli.fits(Done{(code, (out, err))}) == Some{Cl.Shown{out, err}} : Maybe<&2, Cl.Shown>}

# LAW: a command that failed for any other reason than its output's size is
# shown with that reason
law fits_failed:
  for +code: U32
  for +why: String
  for not: {U32.is_eq(code, 27) == False{} : Bool}
  {Cl.Cli.fits(Fail{(code, why)}) == Some{Cl.Shown{"", "episteme: " ++ why}} : Maybe<&2, Cl.Shown>}

# LAW: a command whose output had no room is not shown as it ended
law fits_over:
  for why: String
  {Cl.Cli.fits(Fail{(27, why)}) == None{} : Maybe<&2, Cl.Shown>}

# LAW: a patch that is not shown is said to be missing after what is shown,
# with the command that prints it
law files_say:
  for +out: String
  for +err: String
  for +repo: String
  for +hash: String
  {Cl.Cli.files(Cl.Shown{out, err}, repo, hash)
    == Cl.Shown{out, String.concat([err, "episteme: the patch is over 4 MiB, so only its files are listed; git -C ", repo,
      " show ", hash, " prints it"])}
    : Cl.Shown}
