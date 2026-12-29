# An answer that is ready is printed whether its run files can be written or
# not.
#
# When a question prints less than its readers named, `ask` writes all of it
# to files in a directory of the run's own, `runs/<time>/`. By then the
# question is answered, which may have taken a reader minutes, so a full
# disk, a `runs/` without permission or one that is a file must not cost the
# answer: `ask` prints the excerpts and the footer as ever, and where it
# would have said where the files are, `Read.unwritten(printed, why)`: what
# is not there, and why (`unwritten_says_why`). The exit code is then 1, as
# for a run with a failed read (`Read.code.told`, `unwritten_exits_with_one`,
# `written_exits_as_its_reads`): something of what was asked for is missing.
# The server's `ask` answers with the same text, and goes on.
#
# Trusted, not proved: src/ask.bend's `Ask.spill` stops at the first of the
# files that can't be written, and stops no process.
#
# Why it is trusted: `tests/serve.sh` asks by the command and by the tool
# with `runs` a file, and with files that can't be written in the directory
# made.
import Base
import ../src/read.bend as Rd

# how the line after the excerpts opens, by whether any of what the readers
# named is printed
def opens(printed: Bool) -> String:
  match printed:
    case True{}:
      "\nThe readers named more than is printed above: the best ranked is printed. The rest"
    case False{}:
      String.append("\nNothing is printed above: the readers named more than a question prints and ranked none of it ",
        "before the rest. It")

# LAW: the line in the place of the run files' says that the best ranked is
# printed, or that nothing is, and then why the rest is nowhere
law unwritten_says_why:
  for printed: Bool
  for +why: String
  {Rd.Read.unwritten(printed, why)
    == String.append(opens(printed), String.append(" could not be written to run files: ", why)) : String}

# LAW: a run whose files could not be written exits with 1
law unwritten_exits_with_one:
  for rs: List<&2, Rd.Read>
  {Rd.Read.code.told(False{}, rs) == 1 : U32}

# LAW: any other exits as its reads say
law written_exits_as_its_reads:
  for rs: List<&2, Rd.Read>
  {Rd.Read.code.told(True{}, rs) == Rd.Read.code(rs) : U32}
