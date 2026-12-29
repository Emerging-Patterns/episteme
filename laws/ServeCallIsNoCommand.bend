# The process of a tool call is episteme itself, run as `episteme serve-call
# <tool> -` with the call's arguments on standard input. That word is not
# for people: it is no command, so no help names it (`word_is_no_command`),
# and a command line that does not start with it is read as if there were no
# such word (`others_are_read`). `serve` writes the words `Call.argv` and
# the process reads its tool back from them (`tool_is_read_back`); every
# other line that starts with the word is refused before standard input is
# read, so a person who types it is told and not left waiting
# (`strays_example`).
import Base
import ../src/call.bend as C
import ../src/cli.bend as Cl
import shake@0.10.0.0/main.bend as Shake

# whether a parse was refused
def unread(got: Result<&2, &2, Shake.ParseErr, Shake.Matched>) -> Bool:
  match got:
    case Fail{_err}:
      True{}
    case Done{_m}:
      False{}

# LAW: the command line has no such command
law word_is_no_command:
  for u: Unit
  {[unread(Shake.parse(Cl.Cli.spec(), [C.Call.word()])), String.contains(Shake.help(Cl.Cli.spec(), []), C.Call.word())]
    == [True{}, False{}]
    : List<&2, Bool>}

# LAW: a command line that starts with another word is no call
law others_are_read:
  for +word: String
  for +rest: List<&2, String>
  for other: {String.eq(word, C.Call.word()) == False{} : Bool}
  {C.Call.want(word <> rest) == C.Usual{} : C.Want}

# LAW: the words serve writes for a tool are read as that tool's call
law tool_is_read_back:
  for +name: String
  {C.Call.want(C.Call.argv(name)) == C.Called{name} : C.Want}

# LAW: examples: no words at all are no call; the word alone, with a tool
# and no `-`, and with more after it are refused
law strays_example:
  for u: Unit
  {[C.Call.want([]), C.Call.want([C.Call.word()]), C.Call.want([C.Call.word(), "ask"]),
      C.Call.want([C.Call.word(), "ask", "-", "more"])]
    == [C.Usual{}, C.Stray{}, C.Stray{}, C.Stray{}]
    : List<&2, C.Want>}
