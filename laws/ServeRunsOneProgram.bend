# The program `episteme serve` runs for each call is settled once, when it
# starts, from the name it was started by: the first of `Call.paths` that
# answers as episteme does. A name with a slash is a path and the only one
# tried, whatever `PATH` says (`slash_is_the_path`). A name without one is
# looked for in the directories of `PATH`, in order, as the shell did that
# started it; an empty one is the working directory (`paths_example`).
#
# Every path tried holds a slash (`none_is_a_name`), so no call looks a
# program up in `PATH`, and one changed later, or a program of that name put
# before this one, changes nothing. Under a working directory named from the
# root each starts at the root (`all_from_the_root`).
import Base
import ../src/call.bend as C

# whether every path holds a slash
def slashed(ps: List<&2, String>) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{path, rest}:
      Bool.and(C.Call.slashed(path), slashed(rest))

# whether every path starts at the root
def rooted(ps: List<&2, String>) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{path, rest}:
      Bool.and(String.starts_with(path, "/"), rooted(rest))

# LAW: a name with a slash is one path, and PATH plays no part
law slash_is_the_path:
  for +cwd: String
  for +dirs: String
  for +name: String
  for path: {C.Call.slashed(name) == True{} : Bool}
  {C.Call.paths(cwd, dirs, name) == [C.Call.whole(cwd, name)] : List<&2, String>}

# LAW: no path tried is a bare name
law none_is_a_name:
  for +cwd: String
  for +dirs: String
  for +name: String
  {slashed(C.Call.paths(cwd, dirs, name)) == True{} : Bool}

# LAW: every path tried starts at the root when the working directory does
law all_from_the_root:
  for +cwd: String
  for +dirs: String
  for +name: String
  {rooted(C.Call.paths(SCon{'/', cwd}, dirs, name)) == True{} : Bool}

# LAW: examples: a path from the root, one from the working directory, and
# a name with four directories in PATH, one of them empty and one not from
# the root
law paths_example:
  for u: Unit
  {[C.Call.paths("/w", "/a", "/b/x"), C.Call.paths("/w", "/a", "b/x"), C.Call.paths("/w", "/a:b::/c", "x")]
    == [["/b/x"], ["/w/b/x"], ["/a/x", "/w/b/x", "/w/./x", "/c/x"]]
    : List<&2, List<&2, String>>}
