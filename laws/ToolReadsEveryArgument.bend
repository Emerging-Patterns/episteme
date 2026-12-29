# An `ask` of `episteme serve` is answered only when all its arguments were
# read. `Tool.reads(name, val)` says whether one is: it is an argument an
# `ask` has, and its value is what that takes (a string for `question`,
# `since` and `author`, a string or an array of strings for `filter`, a
# string or a number for `depth`), or it has no value (`null`), which says
# no more than one not given. `Tool.unread(args)` is the refusal of the
# first argument that is not read, and `Tool.ask` refuses the call with it.
# Without it an argument that did not read was as one not given: an ask with
# `author` a list of names was answered with everybody's words, and one with
# `since` misspelt with every day's, and neither said so.
#
# With all of them read, the call is the query of its values
# (laws/ToolQueryIsCliQuery.bend). `Tool.args(val)` is an object's members
# in order: trusted, as the readers of values in src/tool.bend are.
import Base
import ezjson@1.6.0.0/main.bend as Json
import ezjson@1.6.0.0/src/value.bend as Value
import ../src/filter.bend as F
import ../src/tool.bend as T

# LAW: an argument that is not read is refused, wherever it stands
law unread_is_refused:
  for +before: List<&2, T.Tool.Arg()>
  for +after: List<&2, T.Tool.Arg()>
  for +name: String
  for +val: Value.Json
  for not: {T.Tool.reads(name, val) == False{} : Bool}
  {Maybe.is_some(&2, String, T.Tool.unread(List.append(&2, T.Tool.Arg(), before, (name, val) <> after))) == True{}
    : Bool}

# LAW: an argument that is read refuses nothing
law read_is_passed:
  for +rest: List<&2, T.Tool.Arg()>
  for +name: String
  for +val: Value.Json
  for reads: {T.Tool.reads(name, val) == True{} : Bool}
  {T.Tool.unread((name, val) <> rest) == T.Tool.unread(rest) : Maybe<&2, String>}

# LAW: a call with an argument that is not read is refused with it, whatever
# else it holds
law ask_refuses:
  for +refs: List<&2, F.Refusal>
  for +args: Value.Json
  for +why: String
  for not: {T.Tool.unread(T.Tool.args(args)) == Some{why} : Maybe<&2, String>}
  {T.Tool.ask(refs, args) == Fail{why} : Result<&2, &2, String, T.Query>}

# LAW: a call whose arguments are all read is the query of their values
law ask_is_query:
  for +refs: List<&2, F.Refusal>
  for +args: Value.Json
  for all: {T.Tool.unread(T.Tool.args(args)) == None{} : Maybe<&2, String>}
  {T.Tool.ask(refs, args)
    == T.Tool.query(refs, T.Tool.strings(Json.get(args, "filter")), Json.as_str(Json.get(args, "since")),
      Json.as_str(Json.get(args, "author")), Json.as_str(Json.get(args, "question")),
      T.Tool.text(Json.get(args, "depth")))
    : Result<&2, &2, String, T.Query>}

# LAW: an author is read when it is a string or nothing, and so a list of
# them is not
law author_is_text:
  for +val: Value.Json
  {T.Tool.reads("author", val)
    == Bool.or(T.Tool.empty(val), Maybe.is_some(&2, String, Json.as_str(val)))
    : Bool}

# LAW: a since is read when it is a string or nothing, and so a number is not
law since_is_text:
  for +val: Value.Json
  {T.Tool.reads("since", val)
    == Bool.or(T.Tool.empty(val), Maybe.is_some(&2, String, Json.as_str(val)))
    : Bool}

# LAW: a depth is read when it is a string, a number or nothing
law depth_is_count:
  for +val: Value.Json
  {T.Tool.reads("depth", val) == Bool.or(T.Tool.empty(val), Maybe.is_some(&2, String, T.Tool.text(val))) : Bool}

# LAW: an array is read as a filter only when each of its items is a string
law filter_is_texts:
  for +items: Value.Json
  {T.Tool.reads("filter", Value.JArr{items}) == T.Tool.texts(Json.items(Value.JArr{items})) : Bool}

# LAW: an argument of any other name is not read
law stray_is_unread:
  for +name: String
  for +text: String
  for other: {List.contains(~String, ~String.eq, ["question", "since", "author", "filter", "depth"], name) == False{} : Bool}
  {T.Tool.reads(name, Value.JStr{text}) == False{} : Bool}
