# `episteme serve` runs each tool call in a process of its own, and answers
# what that process said: the same text, as an answer or as a refusal. The
# process puts its text on standard output and ends with the status
# `Call.said` gives it, 0 for an answer and 3 for a refusal, and the server
# reads the two back with `Call.heard`: for every text the call ends as it
# would have in the server itself (`answers_the_same`), and what the process
# put on standard error goes to the server's (`aside_is_its_stderr`).
#
# A process that ended in any other way, crashed or killed when memory ran
# out, gives a refusal and never an answer, however much text it had
# written by then (`ended_is_refused`): half an answer is not passed on as
# a whole one. So does one that could not be started, or that said more than
# the server takes (`unrun_is_refused`). Either refusal is that call's
# alone. It says why, and the server puts the same on its own standard error
# (`why_example`).
import Base
import ../src/call.bend as C

# what a process that ended with a status and a text, and put err on
# standard error, gives Process.run
def ran(said: U32 & String, err: String) -> Result<&1, &1, U32 & String, U32 & (String & String)>:
  (code, out) = said
  Done{(code, (out, err))}

# whether a call was refused
def refused(heard: C.Heard) -> Bool:
  match heard:
    case C.Heard{Fail{_why}, _err}:
      True{}
    case C.Heard{Done{_text}, _err}:
      False{}

# LAW: a call ends in the server as it did in its process, and what the
# process put on standard error is kept beside it
law answers_the_same:
  for +res: Result<&2, &2, String, String>
  for +err: String
  {C.Call.heard(ran(C.Call.said(res), err)) == C.Heard{res, err} : C.Heard}

# LAW: a process that ended with any other status than those two gave no
# answer, whatever it wrote
law ended_is_refused:
  for +code: U32
  for +out: String
  for +err: String
  for done: {U32.is_eq(code, 0) == False{} : Bool}
  {refused(C.Call.heard(ran((code, out), err))) == True{} : Bool}

# LAW: neither did one that could not be run to its end
law unrun_is_refused:
  for +code: U32
  for +why: String
  {refused(C.Call.heard(Fail{(code, why)})) == True{} : Bool}

# a call refused with why, which the server says too
def lost(+why: String) -> C.Heard:
  C.Heard{Fail{why}, "episteme: " ++ why}

# LAW: examples: a process killed by signal 9, one that stopped with a
# message, one whose program is gone, and one that said too much
law why_example:
  for u: Unit
  {[C.Call.heard(ran((137, "half of"), "")), C.Call.heard(ran((1, ""), "episteme: no config.json\n")),
      C.Call.heard(Fail{(2, "No such file or directory")}), C.Call.heard(Fail{(27, "File too large")})]
    == [lost("the process of this call was ended by signal 9 before it answered"
          ++ " (9 is how a system that runs out of memory ends one: a narrower filter or a later since takes less)"),
        lost("the process of this call ended with status 1 before it answered: episteme: no config.json"),
        lost("the process of this call could not be run: No such file or directory"
          ++ " (episteme was moved or removed since its server started: start that again)"),
        lost("the answer is over 16 MiB, more than a tool call passes on: ask for less, or run the command in a shell")]
    : List<&2, C.Heard>}
