# episteme/src/tool: the arguments of an `episteme serve` tool call, read as
# the command line reads its flags (laws/ToolQueryIsCliQuery.bend); one that
# does not read refuses the call (laws/ToolReadsEveryArgument.bend). Pure: the
# server in main.bend runs what this decides.
#
# Trusted, not proved: `Tool.strings(v)` is `[s]` for a JSON string `s`, the
# string items of a JSON array in order (a call with other items is
# refused), and `[]` for anything else, so a `filter` given as one
# comma-separated string and one given as an array of them read alike.
# `Tool.text(v)` is a JSON string's text or a JSON number as it is written,
# and nothing for anything else, so a `depth` given as "4000" and one given
# as 4000 read alike. `Tool.args(v)` is a JSON object's members in order.
#
# Why it is trusted: it is ezjson's `as_str`, `as_num` and `items`, whose
# guarantees are ezjson's own; `tests/serve.sh` checks both shapes of each.
import Base
import ./filter.bend as F
import ezjson@1.6.0.0/main.bend as Json
import ezjson@1.6.0.0/src/value.bend as Value

# an ask call's question, its filter, its since value, the authors it
# names and its depth value
type Query is Data:
  Query{filter: List<&2, F.Sel>, since: Maybe<&2, String>, who: List<&2, String>, question: String,
    depth: Maybe<&2, String>}

# the refusal of an ask call without a question
def Tool.no_question() -> String:
  "ask needs a question"

# the query when the filter's check passed, else its refusal
def Tool.checked(
  res: Result<&2, &2, String, Unit>,
  sels: List<&2, F.Sel>,
  since: Maybe<&2, String>,
  who: List<&2, String>,
  question: String,
  depth: Maybe<&2, String>
) -> Result<&2, &2, String, Query>:
  match res:
    case Fail{why}:
      Fail{why}
    case Done{_u}:
      Done{Query{sels, since, who, question, depth}}

# an ask call from its filter strings, since value, author value, question
# and depth value: refused without a question, else the command line's
# filter, refused as the command line refuses it, the authors the command
# line reads from the value, and the since and depth values as they came
def Tool.query(
  +refs: List<&2, F.Refusal>,
  +vals: List<&2, String>,
  since: Maybe<&2, String>,
  author: Maybe<&2, String>,
  question: Maybe<&2, String>,
  depth: Maybe<&2, String>
) -> Result<&2, &2, String, Query>:
  match question:
    case None{}:
      Fail{Tool.no_question()}
    case Some{q}:
      Tool.checked(F.Filter.check(refs, F.Filter.parse(vals)), F.Filter.parse(vals), since,
        F.Filter.who(author), q, depth)

# s ahead of more when the item was a string, else more
def Tool.string.or(got: Maybe<&2, String>, more: List<&2, String>) -> List<&2, String>:
  match got:
    case None{}:
      more
    case Some{s}:
      s <> more

# the strings of JSON items, others dropped
def Tool.strings.of(vs: List<&2, Value.Json>) -> List<&2, String>:
  match vs:
    case Nil{}:
      []
    case Con{v, rest}:
      Tool.string.or(Json.as_str(v), Tool.strings.of(rest))

# one string as one value, else the items' strings
def Tool.strings.if(got: Maybe<&2, String>, +val: Value.Json) -> List<&2, String>:
  match got:
    case Some{s}:
      [s]
    case None{}:
      Tool.strings.of(Json.items(val))

# a string as one value, an array as its strings, else none
def Tool.strings(+val: Value.Json) -> List<&2, String>:
  Tool.strings.if(Json.as_str(val), val)

# a string's text, else a number as it is written
def Tool.text.if(got: Maybe<&2, String>, val: Value.Json) -> Maybe<&2, String>:
  match got:
    case Some{s}:
      Some{s}
    case None{}:
      Json.as_num(val)

# a string's text or a number as it is written, else nothing
def Tool.text(+val: Value.Json) -> Maybe<&2, String>:
  Tool.text.if(Json.as_str(val), val)

# what an argument of an ask call takes: a string, a string or an array of
# them, a string or a number, or nothing, as an ask has no such argument
type Takes is Data:
  AText{}
  ATexts{}
  ACount{}
  AStray{}

# what the argument of a name takes
def Tool.takes(+name: String) -> Takes:
  Bool.pick(Takes, List.contains(~String, ~String.eq, ["question", "since", "author"], name), AText{},
    Bool.pick(Takes, String.eq("filter", name), ATexts{}, Bool.pick(Takes, String.eq("depth", name), ACount{}, AStray{})))

# an argument of a call: its name and its value
def Tool.Arg() -> Data:
  +Sigma<String, _name => Value.Json>

# the arguments in the cells of an object
def Tool.args.go(cells: Value.Json) -> List<&2, Tool.Arg()>:
  match cells:
    case Value.JPair{key, val, rest}:
      (key, val) <> Tool.args.go(rest)
    case Value.JBind{src, num, val, rest}:
      (Value.span.text(src, num), val) <> Tool.args.go(rest)
    case other:
      []

# the arguments of a call's object, in order
def Tool.args(val: Value.Json) -> List<&2, Tool.Arg()>:
  match val:
    case Value.JObj{cells}:
      Tool.args.go(cells)
    case other:
      []

# whether an argument has no value, and so says no more than one not given
def Tool.empty(val: Value.Json) -> Bool:
  match val:
    case Value.JNull{}:
      True{}
    case other:
      False{}

# whether all of an array's items are strings
def Tool.texts(vs: List<&2, Value.Json>) -> Bool:
  match vs:
    case Nil{}:
      True{}
    case Con{val, rest}:
      Bool.and(Maybe.is_some(&2, String, Json.as_str(val)), Tool.texts(rest))

# whether a value is what an argument takes
def Tool.fits(takes: Takes, +val: Value.Json) -> Bool:
  match takes:
    case AText{}:
      Maybe.is_some(&2, String, Json.as_str(val))
    case ATexts{}:
      Bool.or(Maybe.is_some(&2, String, Json.as_str(val)), Bool.and(Json.is_arr(val), Tool.texts(Json.items(val))))
    case ACount{}:
      Maybe.is_some(&2, String, Tool.text(val))
    case AStray{}:
      False{}

# whether an ask call reads all of an argument: it has no value, or is one
# an ask has and its value what that takes
def Tool.reads(+name: String, +val: Value.Json) -> Bool:
  Bool.or(Tool.empty(val), Tool.fits(Tool.takes(name), val))

# the refusal of an argument an ask call does not read
def Tool.unread.why(takes: Takes, name: String) -> String:
  match takes:
    case AText{}:
      "ask takes a string as its " ++ name
    case ATexts{}:
      "ask takes a string or an array of strings as its " ++ name
    case ACount{}:
      "ask takes a number as its " ++ name
    case AStray{}:
      String.concat(["ask has no argument ", name, "; it has question, filter, since, author and depth"])

# what the arguments after one that was read give, else its refusal
def Tool.unread.if(reads: Bool, why: String, more: Unit -> Maybe<&2, String>) -> Maybe<&2, String>:
  match reads:
    case True{}:
      more(Unit{})
    case False{}:
      Some{why}

# the refusal of the first argument an ask call does not read, or None when
# it reads them all
def Tool.unread(args: List<&2, Tool.Arg()>) -> Maybe<&2, String>:
  match args:
    case Nil{}:
      None{}
    case Con{(+name, +val), rest}:
      Tool.unread.if(Tool.reads(name, val), Tool.unread.why(Tool.takes(name), name), _u => Tool.unread(rest))

# an ask call from its arguments object, when it reads them all; else its
# refusal
def Tool.ask.if(why: Maybe<&2, String>, +refs: List<&2, F.Refusal>, +args: Value.Json) -> Result<&2, &2, String, Query>:
  match why:
    case Some{text}:
      Fail{text}
    case None{}:
      Tool.query(refs, Tool.strings(Json.get(args, "filter")),
        Json.as_str(Json.get(args, "since")), Json.as_str(Json.get(args, "author")),
        Json.as_str(Json.get(args, "question")), Tool.text(Json.get(args, "depth")))

# an ask call from its arguments object
def Tool.ask(+refs: List<&2, F.Refusal>, +args: Value.Json) -> Result<&2, &2, String, Query>:
  Tool.ask.if(Tool.unread(Tool.args(args)), refs, args)
