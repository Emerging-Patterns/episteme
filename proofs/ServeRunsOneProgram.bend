# proofs of laws/ServeRunsOneProgram.bend
import Base
import ../src/call.bend as C
import ../laws/ServeRunsOneProgram.bend as Laws

def Laws.slash_is_the_path(cwd, dirs, name, path):
  %Equal.sym(Bool, C.Call.slashed(name), True{}, path)
    : {C.Call.paths.if(_, cwd, dirs, name) == [C.Call.whole(cwd, name)] : List<&2, String>}
  {==}

# a Bool or True is True
def or_true(b: Bool) -> {Bool.or(b, True{}) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# a text with a slash after some of it holds one
def slash_after(a: String, +b: String) -> {C.Call.slashed(String.append(a, SCon{'/', b})) == True{} : Bool}:
  match a:
    case SNil{}:
      {==}
    case SCon{chr, +rest}:
      %Equal.sym(Bool, C.Call.slashed(String.append(rest, SCon{'/', b})), True{}, slash_after(rest, b))
        : {Bool.or(Char.is_eq(chr, '/'), _) == True{} : Bool}
      or_true(Char.is_eq(chr, '/'))

# a path that holds a slash does whichever way it is picked
def whole_if(
  root: Bool,
  +cwd: String,
  +path: String,
  held: {C.Call.slashed(path) == True{} : Bool}
) -> {C.Call.slashed(Bool.pick(String, root, path, cwd ++ "/" ++ path)) == True{} : Bool}:
  match root:
    case True{}:
      held
    case False{}:
      slash_after(cwd, path)

# a path that holds a slash holds one from the root too
def whole_slashed(
  +cwd: String,
  +path: String,
  held: {C.Call.slashed(path) == True{} : Bool}
) -> {C.Call.slashed(C.Call.whole(cwd, path)) == True{} : Bool}:
  whole_if(Bool.or(String.starts_with(path, "/"), String.is_empty(cwd)), cwd, path, held)

# every path of a list of directories holds a slash
def dirs_slashed(
  ds: List<&2, String>,
  +cwd: String,
  +name: String
) -> {Laws.slashed(C.Call.in_dirs(ds, cwd, name)) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{+dir, rest}:
      %Equal.sym(Bool, C.Call.slashed(C.Call.whole(cwd, C.Call.under(dir, name))), True{},
        whole_slashed(cwd, C.Call.under(dir, name),
          slash_after(Bool.pick(String, String.is_empty(dir), ".", dir), name)))
        : {Bool.and(_, Laws.slashed(C.Call.in_dirs(rest, cwd, name))) == True{} : Bool}
      dirs_slashed(rest, cwd, name)

# a slash in the name, or a list of directories
def paths_slashed(
  held: Bool,
  +cwd: String,
  +dirs: String,
  +name: String,
  eq: {C.Call.slashed(name) == held : Bool}
) -> {Laws.slashed(C.Call.paths.if(held, cwd, dirs, name)) == True{} : Bool}:
  match held:
    case True{}:
      %Equal.sym(Bool, C.Call.slashed(C.Call.whole(cwd, name)), True{}, whole_slashed(cwd, name, eq))
        : {Bool.and(_, True{}) == True{} : Bool}
      {==}
    case False{}:
      dirs_slashed(String.split(dirs, ':'), cwd, name)

def Laws.none_is_a_name(cwd, dirs, name):
  paths_slashed(C.Call.slashed(name), cwd, dirs, name, {==})

# a path is from the root, or put under a directory that is
def whole_root(
  root: Bool,
  +cwd: String,
  +path: String,
  eq: {String.starts_with(path, "/") == root : Bool}
) -> {String.starts_with(Bool.pick(String, Bool.or(root, False{}), path, SCon{'/', cwd} ++ "/" ++ path), "/")
    == True{} : Bool}:
  match root:
    case True{}:
      eq
    case False{}:
      {==}

# every path of a list of directories starts at the root
def dirs_rooted(
  ds: List<&2, String>,
  +cwd: String,
  +name: String
) -> {Laws.rooted(C.Call.in_dirs(ds, SCon{'/', cwd}, name)) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{+dir, rest}:
      %Equal.sym(Bool, String.starts_with(C.Call.whole(SCon{'/', cwd}, C.Call.under(dir, name)), "/"), True{},
        whole_root(String.starts_with(C.Call.under(dir, name), "/"), cwd, C.Call.under(dir, name), {==}))
        : {Bool.and(_, Laws.rooted(C.Call.in_dirs(rest, SCon{'/', cwd}, name))) == True{} : Bool}
      dirs_rooted(rest, cwd, name)

# a slash in the name, or a list of directories
def paths_rooted(
  held: Bool,
  +cwd: String,
  +dirs: String,
  +name: String
) -> {Laws.rooted(C.Call.paths.if(held, SCon{'/', cwd}, dirs, name)) == True{} : Bool}:
  match held:
    case True{}:
      %Equal.sym(Bool, String.starts_with(C.Call.whole(SCon{'/', cwd}, name), "/"), True{},
        whole_root(String.starts_with(name, "/"), cwd, name, {==}))
        : {Bool.and(_, True{}) == True{} : Bool}
      {==}
    case False{}:
      dirs_rooted(String.split(dirs, ':'), cwd, name)

def Laws.all_from_the_root(cwd, dirs, name):
  paths_rooted(C.Call.slashed(name), cwd, dirs, name)

def Laws.paths_example(_u):
  {==}
