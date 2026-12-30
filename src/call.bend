# episteme/src/call: a tool call of `episteme serve`, run in a process of its
# own: which program that is (laws/ServeRunsOneProgram.bend), the words it is
# run with (laws/ServeCallIsNoCommand.bend), and how its answer comes back
# (laws/CallAnswersAsItsProcess.bend). Pure: main.bend runs the processes.
import Base

# --- which program ---

# whether a text holds a slash, as a path does and a bare name does not
def Call.slashed(text: String) -> Bool:
  match text:
    case SNil{}:
      False{}
    case SCon{chr, rest}:
      Bool.or(Char.is_eq(chr, '/'), Call.slashed(rest))

# a path as it is from the root, one that is not under cwd
def Call.whole(+cwd: String, +path: String) -> String:
  Bool.pick(String, Bool.or(String.starts_with(path, "/"), String.is_empty(cwd)), path, cwd ++ "/" ++ path)

# the path of a name in a directory of PATH; an empty one is the working one
def Call.under(+dir: String, name: String) -> String:
  Bool.pick(String, String.is_empty(dir), ".", dir) ++ "/" ++ name

# the paths of a name in each directory, in order
def Call.in_dirs(dirs: List<&2, String>, +cwd: String, +name: String) -> List<&2, String>:
  match dirs:
    case Nil{}:
      []
    case Con{dir, rest}:
      Call.whole(cwd, Call.under(dir, name)) <> Call.in_dirs(rest, cwd, name)

# the paths to try, given whether the name holds a slash
def Call.paths.if(path: Bool, +cwd: String, dirs: String, +name: String) -> List<&2, String>:
  match path:
    case True{}:
      [Call.whole(cwd, name)]
    case False{}:
      Call.in_dirs(String.split(dirs, ':'), cwd, name)

# the paths to try for a program started by a name, in a working directory
# and with the directories of a PATH
def Call.paths(+cwd: String, dirs: String, +name: String) -> List<&2, String>:
  Call.paths.if(Call.slashed(name), cwd, dirs, name)

# what episteme of a version answers when asked whether it takes calls
def Call.ready(version: String) -> String:
  "episteme " ++ version ++ " takes calls\n"

# whether a program that was asked answered as episteme of this version does
def Call.own(res: Result<&1, &1, U32 & String, U32 & (String & String)>, version: String) -> Bool:
  match res:
    case Fail{_why}:
      False{}
    case Done{(code, (out, _err))}:
      Bool.and(U32.is_eq(code, 0), String.eq(out, Call.ready(version)))

# --- its words ---

# the word that makes a process the one of a call: not a command, and not
# for people
def Call.word() -> String:
  "serve-call"

# the words a tool's call is run with; `-` says its arguments are on
# standard input
def Call.argv(name: String) -> List<&2, String>:
  [Call.word(), name, "-"]

# the words that ask a program whether it takes calls
def Call.asks() -> List<&2, String>:
  [Call.word(), "ready"]

# what a command line wants: something else than a call, to be told that
# calls are taken, the call of a tool, or a call that is none
type Want is Data:
  Usual{}
  Probe{}
  Called{name: String}
  Stray{}

# what the words after the word want
def Call.want.of(rest: List<&2, String>) -> Want:
  match rest:
    case Con{word, Nil{}}:
      Bool.pick(Want, String.eq(word, "ready"), Probe{}, Stray{})
    case Con{name, Con{word, Nil{}}}:
      Bool.pick(Want, String.eq(word, "-"), Called{name}, Stray{})
    case other:
      Stray{}

# what a command line wants, given whether it starts with the word
def Call.want.if(word: Bool, rest: List<&2, String>) -> Want:
  match word:
    case True{}:
      Call.want.of(rest)
    case False{}:
      Usual{}

# what a command line wants
def Call.want(words: List<&2, String>) -> Want:
  match words:
    case Nil{}:
      Usual{}
    case Con{word, rest}:
      Call.want.if(String.eq(word, Call.word()), rest)

# --- its answer ---

# what a call's process ends with: its status, and its text
def Call.said(res: Result<&2, &2, String, String>) -> U32 & String:
  match res:
    case Done{text}:
      (0, text)
    case Fail{why}:
      (3, why)

# a call's answer or refusal as the server heard it, and what it puts on its
# own standard error
type Heard is Data:
  Heard{res: Result<&2, &2, String, String>, err: String}

# the most a call's process may say, 16 MiB: a text takes the server some 30
# times its size in memory
def Call.room() -> U32:
  16777216

# how a process ended that did not answer
def Call.ending(+code: U32) -> String:
  Bool.pick(String, U32.is_lt(128, code),
    "was ended by signal " ++ U32.show(U32.sub(code, 128)) ++ " before it answered"
      ++ Bool.pick(String, U32.is_eq(code, 137),
        " (9 is how a system that runs out of memory ends one: a narrower filter or a later since takes less)", ""),
    "ended with status " ++ U32.show(code) ++ " before it answered")

# the refusal of a call whose process did not answer, with its last words
def Call.ended(code: U32, +err: String) -> String:
  "the process of this call " ++ Call.ending(code) ++ Bool.pick(String, String.is_empty(err), "", ": " ++ err)

# why a process could not be run to its end; 27 is EFBIG, more output than
# room, and 2 is ENOENT, no such program
def Call.unrun(+code: U32, why: String) -> String:
  Bool.pick(String, U32.is_eq(code, 27),
    "the answer is over 16 MiB, more than a tool call passes on: ask for less, or run the command in a shell",
    "the process of this call could not be run: " ++ why
      ++ Bool.pick(String, U32.is_eq(code, 2), " (episteme was moved or removed since its server started: start that again)", ""))

# a call whose process did not answer: refused, and said on standard error too
def Call.lost(+why: String) -> Heard:
  Heard{Fail{why}, "episteme: " ++ why}

# what a process that ended said, given whether it answered or refused
def Call.heard.if(done: Bool, no: Bool, code: U32, out: String, +err: String) -> Heard:
  match done no:
    case True{} _:
      Heard{Done{out}, err}
    case False{} True{}:
      Heard{Fail{out}, err}
    case False{} False{}:
      Call.lost(Call.ended(code, String.trim(err)))

# what a call's process said, as Process.run gives it
def Call.heard(res: Result<&1, &1, U32 & String, U32 & (String & String)>) -> Heard:
  match res:
    case Fail{(code, why)}:
      Call.lost(Call.unrun(code, why))
    case Done{(+code, (out, err))}:
      Call.heard.if(U32.is_eq(code, 0), U32.is_eq(code, 3), code, out, err)
