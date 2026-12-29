# proofs of laws/ToolReadsEveryArgument.bend
import Base
import ezjson@1.6.0.0/main.bend as Json
import ezjson@1.6.0.0/src/value.bend as Value
import ../src/filter.bend as F
import ../src/tool.bend as T
import ../laws/ToolReadsEveryArgument.bend as Laws

# a refusal of the first or of a later argument is a refusal
law pick_some:
  for reads: Bool
  for more: Maybe<&2, String>
  for why: String
  for some: {Maybe.is_some(&2, String, more) == True{} : Bool}
  {Maybe.is_some(&2, String, T.Tool.unread.if(reads, why, _u => more)) == True{} : Bool}

def pick_some(reads, _more, _why, some):
  match reads:
    case True{}:
      some
    case False{}:
      {==}

# whether any of what is left is so
def any(one: Bool, more: Bool) -> Bool:
  List.any.if(_u => more, one)

# a name that is none of the five takes nothing
law strayed:
  for ask: Bool
  for since: Bool
  for author: Bool
  for filter: Bool
  for depth: Bool
  for text: String
  for other: {any(ask, any(since, any(author, any(filter, any(depth, False{}))))) == False{} : Bool}
  {T.Tool.fits(Bool.pick(T.Takes, any(ask, any(since, any(author, False{}))), T.AText{},
      Bool.pick(T.Takes, filter, T.ATexts{}, Bool.pick(T.Takes, depth, T.ACount{}, T.AStray{}))), Value.JStr{text})
    == False{}
    : Bool}

def strayed(ask, since, author, filter, depth, _text, other):
  match ask since author filter depth:
    case False{} False{} False{} False{} False{}:
      {==}
    case False{} False{} False{} False{} True{}:
      other
    case False{} False{} False{} True{} _:
      other
    case False{} False{} True{} _ _:
      other
    case False{} True{} _ _ _:
      other
    case True{} _ _ _ _:
      other

def Laws.unread_is_refused(before, after, name, val, not):
  match before:
    case Nil{}:
      %Equal.sym(Bool, T.Tool.reads(name, val), False{}, not)
        : {Maybe.is_some(&2, String, T.Tool.unread.if(_, T.Tool.unread.why(T.Tool.takes(name), name),
            _u => T.Tool.unread(after))) == True{}
            : Bool}
      {==}
    case Con{(+key, +one), +rest}:
      pick_some(T.Tool.reads(key, one), T.Tool.unread(List.append(&2, T.Tool.Arg(), rest, (name, val) <> after)),
        T.Tool.unread.why(T.Tool.takes(key), key), Laws.unread_is_refused(rest, after, name, val, not))

def Laws.read_is_passed(rest, name, val, reads):
  %Equal.sym(Bool, T.Tool.reads(name, val), True{}, reads)
    : {T.Tool.unread.if(_, T.Tool.unread.why(T.Tool.takes(name), name), _u => T.Tool.unread(rest))
        == T.Tool.unread(rest)
        : Maybe<&2, String>}
  {==}

def Laws.ask_refuses(refs, args, why, not):
  %Equal.sym(Maybe<&2, String>, T.Tool.unread(T.Tool.args(args)), Some{why}, not)
    : {T.Tool.ask.if(_, refs, args) == Fail{why} : Result<&2, &2, String, T.Query>}
  {==}

def Laws.ask_is_query(refs, args, all):
  %Equal.sym(Maybe<&2, String>, T.Tool.unread(T.Tool.args(args)), None{}, all)
    : {T.Tool.ask.if(_, refs, args)
        == T.Tool.query(refs, T.Tool.strings(Json.get(args, "filter")), Json.as_str(Json.get(args, "since")),
          Json.as_str(Json.get(args, "author")), Json.as_str(Json.get(args, "question")),
          T.Tool.text(Json.get(args, "depth")))
        : Result<&2, &2, String, T.Query>}
  {==}

def Laws.author_is_text(_val):
  {==}

def Laws.since_is_text(_val):
  {==}

def Laws.depth_is_count(_val):
  {==}

def Laws.filter_is_texts(_items):
  {==}

def Laws.stray_is_unread(name, text, other):
  strayed(String.eq("question", name), String.eq("since", name), String.eq("author", name), String.eq("filter", name),
    String.eq("depth", name), text, other)
