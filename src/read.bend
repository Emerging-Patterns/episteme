# episteme/src/read: what a reader is asked, what its reply means, which
# failed read is tried again, and what `ask` prints about a run. A failed
# call is never an empty answer: only a reply naming an ids array is ok.
# Pure: no IO.
import Base
import ./record.bend as R
import ./shard.bend as S
import ./excerpt.bend as E
import ezjson@1.6.0.0/main.bend as Json
import ezjson@1.6.0.0/src/value.bend as Value

# one reader call: the shard it read, the instance that read it, the labels
# it named, the ranks it gave them (the rank of the label in the same place,
# 1 the best of the run; none from a reader that does not rank), whether it
# answered (False when the call failed, which is never an empty answer), why
# it failed, and the server's timings: prompt tokens processed, their
# milliseconds, prompt tokens reused from the cache, and the call's
# milliseconds (prompt and generation)
type Read is Data:
  Read{shard: U32, inst: String, labels: List<&2, String>, ranks: List<&2, U32>,
    ok: Bool, why: String, prompt_n: U32, prompt_ms: U32, cache_n: U32, ms: U32}

# --- the request ---

# the reader's system prompt
def Read.prompt() -> String:
  "You read one slice of a record and find every paragraph that could help answer a question. Each paragraph starts with a label in square brackets, like [p12]. Return the labels of every paragraph that is plausibly related to the question: direct answers, definitions, background, examples, and anything mentioning the same people, terms or events. When unsure, include it. If nothing is related, return an empty list. Return only labels that appear in the text."

# the labels p<idx> to p<idx + cnt - 1> as JSON strings
def Read.enum(cnt: Nat, +idx: U32) -> List<&2, Value.Json>:
  match cnt:
    case 0n:
      []
    case 1n+more:
      Json.str(S.Shard.label(idx)) <> Read.enum(more, U32.inc(idx))

# the response format for a shard of cnt paragraphs: an object whose ids
# are at most cnt of its own labels p1 to p<cnt>, so the grammar admits no
# other label
def Read.schema(+cnt: Nat) -> Value.Json:
  Json.obj([("type", Json.str("json_schema")),
    ("json_schema", Json.obj([("schema", Json.obj([
      ("type", Json.str("object")),
      ("properties", Json.obj([("ids", Json.obj([
        ("type", Json.str("array")),
        ("items", Json.obj([("enum", Json.arr(Read.enum(cnt, 1)))])),
        ("maxItems", Json.num(Nat.show(cnt)))]))])),
      ("required", Json.arr([Json.str("ids")]))]))]))])

# a chat message
def Read.message(role: String, content: String) -> Value.Json:
  Json.obj([("role", Json.str(role)), ("content", Json.str(content))])

# the messages: the prompt, then the shard, then the question, so the
# shard is the prefix every question shares
def Read.messages(sh: S.Shard, question: String) -> List<&2, Value.Json>:
  [Read.message("system", Read.prompt()),
    Read.message("user", S.Shard.render(sh)),
    Read.message("user", "Question: " ++ question)]

# how many paragraphs a shard holds: one label each
def Read.paras(sh: S.Shard) -> Nat:
  List.length(&2, S.Shard.Label(), S.Shard.labels(sh))

# the most tokens a reply may take for cnt paragraphs: enough for every
# label, 6 a paragraph, and 64 more, plus 512 for the reader's thinking,
# which deploy/reader.sh caps at 512 (a thinking model thinks whatever the
# request says, and one that cannot think lists every paragraph)
def Read.max_tokens(cnt: Nat) -> U32:
  U32.add(U32.mul(6, U32.from_nat(cnt)), 576)

# the body of POST /v1/chat/completions for a shard and a question, on a
# slot of the instance
def Read.request(slot: U32, +sh: S.Shard, question: String) -> Value.Json:
  +cnt = Read.paras(sh)
  Json.obj([("messages", Json.arr(Read.messages(sh, question))),
    ("temperature", Json.num("0")), ("max_tokens", Json.num(U32.show(Read.max_tokens(cnt)))),
    ("cache_prompt", Json.bool(True{})),
    ("id_slot", Json.num(U32.show(slot))),
    ("chat_template_kwargs", Json.obj([("enable_thinking", Json.bool(False{}))])),
    ("response_format", Read.schema(cnt))])

# --- the reply ---

# a string ahead of more, or None when either is missing
def Read.strs.cons(got: Maybe<&2, String>, more: Maybe<&2, List<&2, String>>) -> Maybe<&2, List<&2, String>>:
  match got more:
    case Some{x} Some{xs}:
      Some{x <> xs}
    case _ _:
      None{}

# the strings of JSON values, or None when one is not a string
def Read.strs(js: List<&2, Value.Json>) -> Maybe<&2, List<&2, String>>:
  match js:
    case Nil{}:
      Some{[]}
    case Con{head, rest}:
      Read.strs.cons(Json.as_str(head), Read.strs(rest))

# the strings of an array, or None when it is no array
def Read.arr.if(arr: Bool, js: Value.Json) -> Maybe<&2, List<&2, String>>:
  match arr:
    case True{}:
      Read.strs(Json.items(js))
    case False{}:
      None{}

# an array of strings, or None when it is not one
def Read.arr(+js: Value.Json) -> Maybe<&2, List<&2, String>>:
  Read.arr.if(Json.is_arr(js), js)

# the ids of a parsed answer, or None
def Read.answer.of(got: Maybe<&2, Value.Json>) -> Maybe<&2, List<&2, String>>:
  match got:
    case None{}:
      None{}
    case Some{js}:
      Read.arr(Json.get(js, "ids"))

# a rank read from a JSON value, 0 when it is no whole number
def Read.rank(got: Maybe<&2, U32>) -> U32:
  match got:
    case None{}:
      0
    case Some{num}:
      num

# the ranks of JSON values, in order
def Read.ranks.each(js: List<&2, Value.Json>) -> List<&2, U32>:
  match js:
    case Nil{}:
      []
    case Con{head, rest}:
      Read.rank(Json.as_u32(head)) <> Read.ranks.each(rest)

# the ranks of a parsed answer, none when it is not JSON
def Read.ranks.of(got: Maybe<&2, Value.Json>) -> List<&2, U32>:
  match got:
    case None{}:
      []
    case Some{js}:
      Read.ranks.each(Json.items(Json.get(js, "ranks")))

# the ranks of the reader's answer {"ids": [...], "ranks": [...]}, in
# order, the rank of the id in the same place: none when the answer names
# no ranks, 0 for one that is no whole number
def Read.ranks(content: Maybe<&2, String>) -> List<&2, U32>:
  match content:
    case None{}:
      []
    case Some{text}:
      Read.ranks.of(Json.parse(text))

# the ids of the reader's answer {"ids": [...]}, or None when it is not
# JSON or its ids is not an array of strings
def Read.answer(content: Maybe<&2, String>) -> Maybe<&2, List<&2, String>>:
  match content:
    case None{}:
      None{}
    case Some{text}:
      Read.answer.of(Json.parse(text))

# the content of a chat completion's first choice, or None
def Read.content(js: Value.Json) -> Maybe<&2, String>:
  Json.as_str(Json.get(Json.get(Json.at(Json.get(js, "choices"), 0), "message"), "content"))

# the first piece read as a U32, or 0
def Read.num.whole(ps: List<&2, String>) -> U32:
  match ps:
    case Nil{}:
      0
    case Con{head, _rest}:
      Maybe.default(&2, U32, U32.read(head), 0)

# a JSON number's whole part as a U32, or 0
def Read.num.raw(got: Maybe<&2, String>) -> U32:
  match got:
    case None{}:
      0
    case Some{raw}:
      Read.num.whole(String.split(raw, '.'))

# a timing in whole units: the number's digits before any point, 0 when
# there is none
def Read.num(+tm: Value.Json, key: String) -> U32:
  Read.num.raw(Json.as_num(Json.get(tm, key)))

# a line feed or carriage return as a space, any other code point as it is
def Read.flat(chr: Char) -> Char:
  match chr:
    case Chr{+code}:
      Bool.pick(Char, Bool.or(U32.is_eq(code, 10), U32.is_eq(code, 13)), ' ', Chr{code})

# at most n code points of a text on one line, "..." when it was longer
def Read.clip.go(str: String, cnt: Nat) -> String:
  match str cnt:
    case SNil{} _:
      ""
    case SCon{_c, _rest} 0n:
      "..."
    case SCon{c, rest} 1n+k:
      SCon{Read.flat(c), Read.clip.go(rest, k)}

# a reply's text cut for a reason line
def Read.clip(sh: String) -> String:
  Read.clip.go(sh, 300n)

# a failed read: no labels, ok False, and why
def Read.fail(shard: U32, inst: String, why: String) -> Read:
  Read{shard, inst, [], [], False{}, why, 0, 0, 0, 0}

# the read of a 200 reply's ids: ok with them and the timings, or failed
# when there are none
def Read.got(
  ids: Maybe<&2, List<&2, String>>,
  shard: U32,
  inst: String,
  +tm: Value.Json,
  text: String
) -> Read:
  match ids:
    case None{}:
      Read.fail(shard, inst, "the reply holds no ids: " ++ Read.clip(text))
    case Some{ls}:
      Read{shard, inst, ls, [], True{}, "", Read.num(tm, "prompt_n"),
        Read.num(tm, "prompt_ms"), Read.num(tm, "cache_n"),
        U32.add(Read.num(tm, "prompt_ms"), Read.num(tm, "predicted_ms"))}

# a read with the ranks its reply gave its labels, when it is ok
def Read.rated(rd: Read, ranks: List<&2, U32>) -> Read:
  match rd:
    case Read{shard, inst, labels, _ranks, +ok, why, pn, pm, cn, ms}:
      Read{shard, inst, labels, Bool.pick(List<&2, U32>, ok, ranks, []), ok, why, pn, pm, cn, ms}

# the read of a 200 reply's parsed body, or failed when it is not JSON
def Read.parsed(got: Maybe<&2, Value.Json>, shard: U32, inst: String, +text: String) -> Read:
  match got:
    case None{}:
      Read.fail(shard, inst, "the reply is not JSON: " ++ Read.clip(text))
    case Some{+js}:
      Read.rated(Read.got(Read.answer(Read.content(js)), shard, inst, Json.get(js, "timings"), text),
        Read.ranks(Read.content(js)))

# the read of a reply by whether its status is 200
def Read.reply.if(ok: Bool, shard: U32, inst: String, status: U32, +text: String) -> Read:
  match ok:
    case True{}:
      Read.parsed(Json.parse(text), shard, inst, text)
    case False{}:
      Read.fail(shard, inst, "HTTP " ++ U32.show(status) ++ ": " ++ Read.clip(text))

# the read of a reply's status and body: ok only for a 200 whose first
# choice's content is {"ids": [<string>, ...]}, else failed
def Read.reply(shard: U32, inst: String, +status: U32, text: String) -> Read:
  Read.reply.if(U32.is_eq(status, 200), shard, inst, status, text)

# --- the pool ---

# whether a read is ok
def Read.ok(rd: Read) -> Bool:
  match rd:
    case Read{_shard, _inst, _labels, _ranks, ok, _why, _pn, _pm, _cn, _ms}:
      ok

# --- the run ---

# r ahead of rest when it failed
def Read.failed.if(ok: Bool, rd: Read, rest: List<&2, Read>) -> List<&2, Read>:
  match ok:
    case True{}:
      rest
    case False{}:
      rd <> rest

# the failed reads, in order
def Read.failed(rs: List<&2, Read>) -> List<&2, Read>:
  match rs:
    case Nil{}:
      []
    case Con{+r, rest}:
      Read.failed.if(Read.ok(r), r, Read.failed(rest))

# 1 when a read failed, else the code of the rest
def Read.code.if(ok: Bool, rest: Unit -> U32) -> U32:
  match ok:
    case True{}:
      rest(Unit{})
    case False{}:
      1

# the exit code of a run: 1 when some read failed, else 0
def Read.code(rs: List<&2, Read>) -> U32:
  match rs:
    case Nil{}:
      0
    case Con{r, rest}:
      Read.code.if(Read.ok(r), _u => Read.code(rest))

# the exit code of a run as it was delivered: 1 when what the readers named
# could not be written, else that of its reads
def Read.code.told(written: Bool, rs: List<&2, Read>) -> U32:
  match written:
    case True{}:
      Read.code(rs)
    case False{}:
      1

# --- shards that went while they were read ---

# the number in the run of the shard a read is of
def Read.shard(rd: Read) -> U32:
  match rd:
    case Read{shard, _inst, _labels, _ranks, _ok, _why, _pn, _pm, _cn, _ms}:
      shard

# whether num is among nums
def Read.has(+num: U32, nums: List<&2, U32>) -> Bool:
  match nums:
    case Nil{}:
      False{}
    case Con{one, rest}:
      Bool.or(U32.is_eq(num, one), Read.has(num, rest))

# why the read of a shard that is gone failed
def Read.gone.why() -> String:
  String.concat(["it is no longer in the store as it was read: its source was packed again meanwhile, ",
    "so ask again; if that does not help, run episteme ingest --reshard"])

# the read failed when its shard is gone, else as it is
def Read.gone.if(gone: Bool, rd: Read) -> Read:
  match gone:
    case False{}:
      rd
    case True{}:
      match rd:
        case Read{shard, inst, _labels, _ranks, _ok, _why, _pn, _pm, _cn, _ms}:
          Read.fail(shard, inst, Read.gone.why())

# a read, failed when its shard is among the ones gone
def Read.gone.one(gone: List<&2, U32>, +rd: Read) -> Read:
  Read.gone.if(Read.has(Read.shard(rd), gone), rd)

# the reads, those of the shards gone failed
def Read.gone(rs: List<&2, Read>, +gone: List<&2, U32>) -> List<&2, Read>:
  match rs:
    case Nil{}:
      []
    case Con{rd, rest}:
      Read.gone.one(gone, rd) <> Read.gone(rest, gone)

# True when excerpts of chars code points fit the budget of budget tokens
# at per / 100 characters a token
def Read.fits(chars: Nat, budget: U32, per: U32) -> Bool:
  Nat.is_le(chars, Nat.div(Nat.mul(U32.to_nat(budget), U32.to_nat(per)), 100n))

# a shard's number
def Read.n(sh: S.Shard) -> U32:
  match sh:
    case S.Shard{n, _items, _sources, _chars, _frozen}:
      n

# --- shards that grew while they were read ---

# a label and the ranks beside it ahead of the ones kept, unless it is left
# out
def Read.without.put(
  leave: Bool,
  label: String,
  rank: List<&2, U32>,
  kept: List<&2, String> & List<&2, U32>
) -> List<&2, String> & List<&2, U32>:
  match leave:
    case True{}:
      kept
    case False{}:
      (ls, rks) = kept
      (label <> ls, List.append(&2, U32, rank, rks))

# a read's labels but for those among out, and the rank each kept one had
def Read.without.go(
  ls: List<&2, String>,
  rks: List<&2, U32>,
  +out: List<&2, S.Shard.Label()>
) -> List<&2, String> & List<&2, U32>:
  match ls rks:
    case Nil{} _:
      ([], [])
    case Con{+l, rest} Nil{}:
      Read.without.put(E.Excerpt.known(l, out), l, [], Read.without.go(rest, [], out))
    case Con{+l, rest} Con{rk, more}:
      Read.without.put(E.Excerpt.known(l, out), l, [rk], Read.without.go(rest, more, out))

# the read with the kept labels and ranks for its own
def Read.without.with(rd: Read, kept: List<&2, String> & List<&2, U32>) -> Read:
  match rd:
    case Read{shard, inst, _labels, _ranks, ok, why, pn, pm, cn, ms}:
      (ls, rks) = kept
      Read{shard, inst, ls, rks, ok, why, pn, pm, cn, ms}

# a read without the labels among out
def Read.without.one(+rd: Read, out: List<&2, S.Shard.Label()>) -> Read:
  match rd:
    case Read{_shard, _inst, labels, ranks, _ok, _why, _pn, _pm, _cn, _ms}:
      Read.without.with(rd, Read.without.go(labels, ranks, out))

# a shard of a run, by its number there, and labels of it that are left out
# of its read
type Out is Data:
  Out{shard: U32, labels: List<&2, S.Shard.Label()>}

# a shard with labels to leave out ahead of the others, one with none not
def Read.out.put(out: List<&2, S.Shard.Label()>, num: U32, rest: List<&2, Out>) -> List<&2, Out>:
  match out:
    case Nil{}:
      rest
    case Con{one, more}:
      Out{num, one <> more} <> rest

# the shards of a run that have more paragraphs than the counts say, which
# are those they had when it began, and the labels of the ones after those
def Read.grown(ss: List<&2, S.Shard>, counts: List<&2, Nat>) -> List<&2, Out>:
  match ss counts:
    case Con{+sh, rest} Con{count, more}:
      Read.out.put(List.drop(&2, S.Shard.Label(), S.Shard.labels(sh), count), Read.n(sh), Read.grown(rest, more))
    case _ _:
      []

# out when hit, else none
def Read.out.if(hit: Bool, out: List<&2, S.Shard.Label()>) -> List<&2, S.Shard.Label()>:
  match hit:
    case True{}:
      out
    case False{}:
      []

# the labels left out of the read of the shard numbered num
def Read.out(+num: U32, outs: List<&2, Out>) -> List<&2, S.Shard.Label()>:
  match outs:
    case Nil{}:
      []
    case Con{one, rest}:
      match one:
        case Out{shard, labels}:
          List.append(&2, S.Shard.Label(), Read.out.if(U32.is_eq(shard, num), labels), Read.out(num, rest))

# the reads without the labels left out of their shards
def Read.without(rs: List<&2, Read>, +outs: List<&2, Out>) -> List<&2, Read>:
  match rs:
    case Nil{}:
      []
    case Con{+rd, rest}:
      Read.without.one(rd, Read.out(Read.shard(rd), outs)) <> Read.without(rest, outs)

# rd when it is the one, else what later finds
def Read.find.if(hit: Bool, rd: Read, later: Unit -> Maybe<&2, Read>) -> Maybe<&2, Read>:
  match hit:
    case True{}:
      Some{rd}
    case False{}:
      later(Unit{})

# the read of shard num, or None
def Read.find(+num: U32, rs: List<&2, Read>) -> Maybe<&2, Read>:
  match rs:
    case Nil{}:
      None{}
    case Con{+rd, rest}:
      match rd:
        case Read{+shard, _inst, _labels, _ranks, _ok, _why, _pn, _pm, _cn, _ms}:
          Read.find.if(U32.is_eq(shard, num), rd, _u => Read.find(num, rest))

# rd and the reads after it when it is past the number, else what later leaves
def Read.after.if(
  past: Bool,
  rd: Read,
  rest: List<&2, Read>,
  later: Unit -> List<&2, Read>
) -> List<&2, Read>:
  match past:
    case True{}:
      rd <> rest
    case False{}:
      later(Unit{})

# rs from its first read numbered above num on
def Read.after(rs: List<&2, Read>, +num: U32) -> List<&2, Read>:
  match rs:
    case Nil{}:
      []
    case Con{+rd, +rest}:
      Read.after.if(U32.is_lt(num, Read.shard(rd)), rd, rest, _u => Read.after(rest, num))

# a shard beside its read, or None when it has none
def Read.Beside() -> Data:
  Sigma<&2, &2, S.Shard, _sh => Maybe<&2, Read>>

# the reads a shard is looked for in: those left when its number is above the
# last one's, else all of them
def Read.beside.in(on: Bool, left: List<&2, Read>, all: List<&2, Read>) -> List<&2, Read>:
  match on:
    case True{}:
      left
    case False{}:
      all

# Read.beside of the shards after the one numbered last; left holds the reads
# of all from the first one numbered above last on
def Read.beside.go(
  ss: List<&2, S.Shard>,
  left: List<&2, Read>,
  +all: List<&2, Read>,
  +last: U32
) -> List<&2, Read.Beside()>:
  match ss:
    case Nil{}:
      []
    case Con{+sh, rest}:
      +num = Read.n(sh)
      +here = Read.beside.in(U32.is_lt(last, num), left, all)
      (sh, Read.find(num, here)) <> Read.beside.go(rest, Read.after(here, num), all, num)

# each shard beside the first read of its number, or None when there is none
# (laws/EachShardHasItsFirstRead.bend). While the numbers of shards and reads
# rise, a shard's read is the next one; otherwise it is looked for in all
def Read.beside(ss: List<&2, S.Shard>, +rs: List<&2, Read>) -> List<&2, Read.Beside()>:
  Read.beside.go(ss, Read.after(rs, 0), rs, 0)

# a found read ahead of rest, or a failed read of shard num when none was
# found: a shard is never unread
def Read.ordered.put(got: Maybe<&2, Read>, num: U32, rest: List<&2, Read>) -> List<&2, Read>:
  match got:
    case None{}:
      Read.fail(num, "", "no read") <> rest
    case Some{rd}:
      rd <> rest

# Read.ordered of shards beside their reads
def Read.ordered.of(xs: List<&2, Read.Beside()>) -> List<&2, Read>:
  match xs:
    case Nil{}:
      []
    case Con{(sh, got), rest}:
      Read.ordered.put(got, Read.n(sh), Read.ordered.of(rest))

# one read per shard, in the shards' order: the first read of its number,
# or a failed read when there is none
def Read.ordered(ss: List<&2, S.Shard>, +rs: List<&2, Read>) -> List<&2, Read>:
  Read.ordered.of(Read.beside(ss, rs))

# the labels to resolve on a shard: those of its read when it is ok, none
# when it failed or has no read
def Read.labels(got: Maybe<&2, Read>) -> List<&2, String>:
  match got:
    case None{}:
      []
    case Some{r}:
      match r:
        case Read{_shard, _inst, labels, _ranks, ok, _why, _pn, _pm, _cn, _ms}:
          Bool.pick(List<&2, String>, ok, labels, [])

# a shard's resolved excerpts and unknown labels ahead of the rest's
def Read.excerpts.add(
  got: List<&2, E.Ex> & U32,
  more: List<&2, List<&2, E.Ex>> & U32
) -> List<&2, List<&2, E.Ex>> & U32:
  (xs, k) = got
  (ys, total) = more
  (xs <> ys, U32.add(k, total))

# Read.excerpts of shards beside their reads
def Read.excerpts.of(xs: List<&2, Read.Beside()>) -> List<&2, List<&2, E.Ex>> & U32:
  match xs:
    case Nil{}:
      ([], 0)
    case Con{(+sh, got), rest}:
      Read.excerpts.add(E.Excerpt.resolve(sh, Read.labels(got)), Read.excerpts.of(rest))

# each shard's excerpts, in the shards' order, and the count of labels
# the shards do not have
def Read.excerpts(ss: List<&2, S.Shard>, +rs: List<&2, Read>) -> List<&2, List<&2, E.Ex>> & U32:
  Read.excerpts.of(Read.beside(ss, rs))

# milliseconds as seconds with one decimal
def Read.secs(+ms: Nat) -> String:
  Nat.show(Nat.div(ms, 1000n)) ++ "." ++ Nat.show(Nat.div(Nat.mod(ms, 1000n), 100n))

# a shard's own name: its source and its number within that source. A
# run numbers the shards it reads 1, 2, ... so that reads match shards;
# names[k - 1] is the name of the run's shard k
type Name is Data:
  Name{source: String, n: U32}

# --- the run notice ---

# a shard's name as an object: its source and its own number
def Read.notice.name(nm: Name) -> Value.Json:
  match nm:
    case Name{source, n}:
      Json.obj([("source", Json.str(source)), ("n", Json.num(U32.show(n)))])

# the names as objects, in order
def Read.notice.names(names: List<&2, Name>) -> List<&2, Value.Json>:
  match names:
    case Nil{}:
      []
    case Con{nm, rest}:
      Read.notice.name(nm) <> Read.notice.names(rest)

# the authors as JSON strings, in order
def Read.notice.strs(who: List<&2, String>) -> List<&2, Value.Json>:
  match who:
    case Nil{}:
      []
    case Con{name, rest}:
      Json.str(name) <> Read.notice.strs(rest)

# the notice's fields, "authors" last and only when the question names some
def Read.notice.fields(
  question: String,
  shards: List<&2, Value.Json>,
  who: List<&2, String>
) -> List<&1, String & Value.Json>:
  match who:
    case Nil{}:
      [("question", Json.str(question)), ("shards", Json.arr(shards))]
    case Con{name, rest}:
      [("question", Json.str(question)), ("shards", Json.arr(shards)),
        ("authors", Json.arr(Json.str(name) <> Read.notice.strs(rest)))]

# the body of POST <url>/v1/episteme/run before a run's reads: the question
# and the names of every shard the run reads, so a reader that ranks across
# shards fills one budget for the run, and the authors the question names,
# when it names any, so that the budget is filled from their paragraphs
def Read.notice(names: List<&2, Name>, question: String, who: List<&2, String>) -> Value.Json:
  Json.obj(Read.notice.fields(question, Read.notice.names(names), who))

# --- how deep a run is sifted (laws/DepthLimitsARankedRun.bend) ---

# the depth a --depth value says once it is read as a number, or the refusal
def Read.depth.said(got: Maybe<&2, U32>, text: String) -> Result<&2, &2, String, Maybe<&2, U32>>:
  match got:
    case None{}:
      Fail{"--depth takes a whole number of tokens, not " ++ text}
    case Some{n}:
      Done{Some{n}}

# the --depth value read: no depth when none was given
def Read.depth.arg(arg: Maybe<&2, String>) -> Result<&2, &2, String, Maybe<&2, U32>>:
  match arg:
    case None{}:
      Done{None{}}
    case Some{+text}:
      Read.depth.said(U32.read(text), text)

# a run's depth: the flag's when it gave one, else the config's
def Read.deeper(flag: Maybe<&2, U32>, config: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match flag:
    case None{}:
      config
    case Some{n}:
      Some{n}

# the fields, then the depth
def Read.announce.after(fields: List<&1, String & Value.Json>, +n: U32) -> List<&1, String & Value.Json>:
  match fields:
    case Nil{}:
      [("depth", Json.num(U32.show(n)))]
    case Con{field, rest}:
      field <> Read.announce.after(rest, n)

# the notice's fields, "depth" after them when the run's depth is said
def Read.announce.fields(fields: List<&1, String & Value.Json>, depth: Maybe<&2, U32>) -> List<&1, String & Value.Json>:
  match depth:
    case None{}:
      fields
    case Some{+n}:
      Read.announce.after(fields, n)

# the run notice of a question that may say how deep its run is sifted:
# Read.notice, and one more field, "depth", when it does
def Read.announce(
  names: List<&2, Name>,
  question: String,
  who: List<&2, String>,
  depth: Maybe<&2, U32>
) -> Value.Json:
  Json.obj(Read.announce.fields(Read.notice.fields(question, Read.notice.names(names), who), depth))

# the notice's fields, "since" after them when there is one
def Read.dated.fields(fields: List<&1, String & Value.Json>, since: Maybe<&2, String>) -> List<&1, String & Value.Json>:
  match since:
    case None{}:
      fields
    case Some{at}:
      List.append(&1, String & Value.Json, fields, [("since", Json.str(at))])

# the run notice of a question that may say from when on: Read.announce, and
# one more field, "since", when it does, so that a reader that ranks the run
# takes no paragraph of a record before it
def Read.dated(
  names: List<&2, Name>,
  question: String,
  who: List<&2, String>,
  depth: Maybe<&2, U32>,
  since: Maybe<&2, String>
) -> Value.Json:
  Json.obj(Read.dated.fields(
    Read.announce.fields(Read.notice.fields(question, Read.notice.names(names), who), depth), since))

# --- the named read ---

# a call to a reader: the path posted to and its body
type Call is Data:
  Call{path: String, body: Value.Json}

# whether a parsed notice answer says the reader ranked the run
def Read.ranked.of(got: Maybe<&2, Value.Json>) -> Bool:
  match got:
    case None{}:
      False{}
    case Some{js}:
      Maybe.default(&2, Bool, Json.as_bool(Json.get(js, "ranked")), False{})

# Read.ranked once its status is known to be 200 or not
def Read.ranked.if(ok: Bool, text: String) -> Bool:
  match ok:
    case True{}:
      Read.ranked.of(Json.parse(text))
    case False{}:
      False{}

# whether the answer to a run notice, by its status and body, says the
# reader ranked the whole run: a 200 whose JSON ranked is true
def Read.ranked(+status: U32, text: String) -> Bool:
  Read.ranked.if(U32.is_eq(status, 200), text)

# --- the reads a notice's answer tells (laws/NoticeAnswerTellsReads.bend) ---

# the read a reader told of the run's shard numbered shard, by its content:
# the read of a 200 reply whose first choice's content it is, with no
# timings
def Read.said(shard: U32, inst: String, +content: String) -> Read:
  Read.rated(Read.got(Read.answer(Some{content}), shard, inst, Json.null(), content),
    Read.ranks(Some{content}))

# a read ahead of the reads told after it, or None when those are not told
def Read.tell.cons(rd: Read, more: Maybe<&2, List<&2, Read>>) -> Maybe<&2, List<&2, Read>>:
  match more:
    case None{}:
      None{}
    case Some{rs}:
      Some{rd <> rs}

# the reads told for names by contents, numbered from num: one a name, in
# order, and None when there are more or fewer contents than names
def Read.tell(
  names: List<&2, Name>,
  contents: List<&2, String>,
  +inst: String,
  +num: U32
) -> Maybe<&2, List<&2, Read>>:
  match names contents:
    case Nil{} Nil{}:
      Some{[]}
    case Con{_nm, rest} Con{content, more}:
      Read.tell.cons(Read.said(num, inst, content), Read.tell(rest, more, inst, U32.inc(num)))
    case Nil{} Con{_content, _more}:
      None{}
    case Con{_nm, _rest} Nil{}:
      None{}

# the strings a parsed notice answer holds as reads, or None
def Read.told.of(got: Maybe<&2, Value.Json>) -> Maybe<&2, List<&2, String>>:
  match got:
    case None{}:
      None{}
    case Some{js}:
      Read.arr(Json.get(js, "reads"))

# the reads those strings tell for names, or None
def Read.told.by(
  contents: Maybe<&2, List<&2, String>>,
  names: List<&2, Name>,
  +inst: String
) -> Maybe<&2, List<&2, Read>>:
  match contents:
    case None{}:
      None{}
    case Some{cs}:
      Read.tell(names, cs, inst, 1)

# Read.told once the answer is known to say ranked or not
def Read.told.if(
  ranked: Bool,
  text: String,
  names: List<&2, Name>,
  +inst: String
) -> Maybe<&2, List<&2, Read>>:
  match ranked:
    case False{}:
      None{}
    case True{}:
      Read.told.by(Read.told.of(Json.parse(text)), names, inst)

# the run's reads the answer to a run notice tells, by its status and body,
# for the shards named names on the instance inst: one a name, when the
# answer says the run was ranked and holds `reads`, a string for each name;
# else None, and the shards are read one by one
def Read.told(
  +status: U32,
  +text: String,
  names: List<&2, Name>,
  +inst: String
) -> Maybe<&2, List<&2, Read>>:
  Read.told.if(Read.ranked(status, text), text, names, inst)

# what a run takes of its instances' answers: the reads of the first that
# told them, None when none did
def Read.first(told: List<&2, Maybe<&2, List<&2, Read>>>) -> Maybe<&2, List<&2, Read>>:
  match told:
    case Nil{}:
      None{}
    case Con{got, rest}:
      match got:
        case Some{rs}:
          Some{rs}
        case None{}:
          Read.first(rest)

# --- a run no reader ranked (laws/UnrankedRunIsSaid.bend) ---

# what a reader that ranked a run says beside its reads: a note for whoever
# asked, or "", and for the telemetry what it had to do for the shards,
# `states`, any JSON its answer holds under that name
type Aside is Data:
  Aside{note: String, states: Maybe<&2, Value.Json>}

# what a reader made of a run's notice: it ranked the run, and told what it
# told of its reads and what it said beside them; or it ranks no run, and
# reads each shard it is sent; or it could not, and why
type Heard is Data:
  Ranked{told: Maybe<&2, List<&2, Read>>, aside: Aside}
  Alone{}
  Broke{why: String}

# a string that is there, cut for a line, else ""
def Read.note.cut(got: Maybe<&2, String>) -> String:
  match got:
    case None{}:
      ""
    case Some{text}:
      Read.clip(text)

# a reader that said nothing beside its reads
def Read.aside.none() -> Aside:
  Aside{"", None{}}

# the value a parsed answer holds under key, or None
def Read.held(+js: Value.Json, +key: String) -> Maybe<&2, Value.Json>:
  Bool.pick(Maybe<&2, Value.Json>, Json.has(js, key), Some{Json.get(js, key)}, None{})

# what a parsed notice answer says beside the reads
def Read.aside.of(got: Maybe<&2, Value.Json>) -> Aside:
  match got:
    case None{}:
      Read.aside.none()
    case Some{+js}:
      Aside{Read.note.cut(Json.as_str(Json.get(js, "note"))), Read.held(js, "states")}

# what is said when an instance told no reads, aside by it and later by those
# after it: by these when one of them told its reads (after), else by itself
def Read.aside.unless(after: Maybe<&2, List<&2, Read>>, aside: Aside, later: Aside) -> Aside:
  match after:
    case Some{_rs}:
      later
    case None{}:
      aside

# what is said beside a run's reads, aside by one instance that ranked it,
# later by those after it, which told tolds: by the one whose reads the run
# takes (`Read.first`), or by the first that ranked it when none told them
def Read.aside.first(
  told: Maybe<&2, List<&2, Read>>,
  tolds: List<&2, Maybe<&2, List<&2, Read>>>,
  aside: Aside,
  later: Aside
) -> Aside:
  match told:
    case Some{_rs}:
      aside
    case None{}:
      Read.aside.unless(Read.first(tolds), aside, later)

# what a notice answer that did not rank the run says, broke whether its
# status is 500 or more
def Read.heard.not(broke: Bool, status: U32, text: String) -> Heard:
  match broke:
    case True{}:
      Broke{String.concat(["HTTP ", U32.show(status), ": ", Read.clip(text)])}
    case False{}:
      Alone{}

# Read.heard once the answer is known to say ranked or not
def Read.heard.if(ranked: Bool, +status: U32, +text: String, names: List<&2, Name>, inst: String) -> Heard:
  match ranked:
    case True{}:
      Ranked{Read.told(status, text, names, inst), Read.aside.of(Json.parse(text))}
    case False{}:
      Read.heard.not(U32.is_ge(status, 500), status, text)

# what the answer to a run notice for the shards named, by its status and
# body, says the reader at inst made of the run
def Read.heard(+status: U32, +text: String, names: List<&2, Name>, inst: String) -> Heard:
  Read.heard.if(Read.ranked(status, text), status, text, names, inst)

# a reader that is up and could not rank a run it was told of, and why
type Unread is Data:
  Unread{url: String, why: String}

# why a question was not answered: no reader is up, or the first that is
# could not rank its run
def Read.refusal(up: List<&2, Unread>) -> String:
  match up:
    case Nil{}:
      "no reader instance is healthy"
    case Con{one, _rest}:
      match one:
        case Unread{url, why}:
          String.concat(["the record was not searched: the reader at ", url, " could not rank the run: ", why])

# the line of a footer that says the readers named paragraphs and none is
# printed, "" unless that is so
def Read.unprinted(printed: List<&2, E.Ex>, named: List<&2, E.Ex>) -> String:
  match printed named:
    case Nil{} Con{_x, _rest}:
      "nothing is printed, and the readers did name paragraphs: more than a question prints, none ranked before the rest"
    case Nil{} Nil{}:
      ""
    case Con{_x, _rest} _:
      ""

# the body of POST <url>/v1/episteme/read: the question and a shard's own
# name, for a reader that ranked the run
def Read.named(nm: Name, question: String) -> Value.Json:
  match nm:
    case Name{source, n}:
      Json.obj([("question", Json.str(question)), ("source", Json.str(source)),
        ("n", Json.num(U32.show(n)))])

# the call that reads the run's shard sh, named nm, on an instance's slot:
# by name when the instance ranked the run, else the chat request
def Read.call(ranked: Bool, slot: U32, sh: S.Shard, nm: Name, question: String) -> Call:
  match ranked:
    case True{}:
      Call{"/v1/episteme/read", Read.named(nm, question)}
    case False{}:
      Call{"/v1/chat/completions", Read.request(slot, sh, question)}

# nm when it is the one, else what later finds
def Read.name.if(hit: Bool, nm: Name, later: Unit -> Name) -> Name:
  match hit:
    case True{}:
      nm
    case False{}:
      later(Unit{})

# the name of the run's shard num among names, the first counting as idx;
# the source "" and num itself when there is none
def Read.name(names: List<&2, Name>, +num: U32, +idx: U32) -> Name:
  match names:
    case Nil{}:
      Name{"", num}
    case Con{nm, rest}:
      Read.name.if(U32.is_eq(num, idx), nm, _u => Read.name(rest, num, U32.inc(idx)))

# the line of a failed read of the shard named nm
def Read.failure(nm: Name, inst: String, why: String) -> String:
  match nm:
    case Name{source, n}:
      String.concat(["failed ", source, " shard ", U32.show(n), " at ", inst, ": ", why, "\n"])

# one line per failed read: its shard's source and own number, its
# instance and why
def Read.failures(rs: List<&2, Read>, +names: List<&2, Name>) -> String:
  match rs:
    case Nil{}:
      ""
    case Con{r, rest}:
      match r:
        case Read{shard, inst, _labels, _ranks, _ok, why, _pn, _pm, _cn, _ms}:
          Read.failure(Read.name(names, shard, 1), inst, why) ++ Read.failures(rest, names)

# the footer of a run: the shards read and failed, each failed shard named
# by its source and own number with its instance and reason, the unknown
# labels and the wall time
def Read.footer(+rs: List<&2, Read>, names: List<&2, Name>, unknown: U32, ms: Nat) -> String:
  +bad = Read.failed(rs)
  String.concat(["shards: ", Nat.show(List.length(&2, Read, rs)), " read, ",
    Nat.show(List.length(&2, Read, bad)), " failed\n", Read.failures(bad, names),
    "unknown labels: ", U32.show(unknown), "\n",
    "wall time: ", Read.secs(ms), " s"])

# --- files and JSON ---

# where a run that is not whole says all the readers named was written, by
# whether any of it is printed above
def Read.more.head(printed: Bool) -> String:
  match printed:
    case True{}:
      "\nThe readers named more than is printed above: the best ranked is printed, and all of it is in "
    case False{}:
      "\nNothing is printed above: the readers named more than a question prints and ranked none of it before the rest. All of it is in "

# the line after the printed excerpts (any, whether there are some) of a run
# that is not whole: where all the readers named was written (dir, the run's
# directory, and name, its name under runs/), and how a run file is shown
def Read.more(printed: Bool, dir: String, name: String) -> String:
  String.concat([Read.more.head(printed),
    dir, "/ (one file per source, in time order; INDEX.md lists them). The next best are its page-2.md",
    " and on, best first; `episteme show runs/", name, "/<file>` prints one of its files"])

# the line after the printed excerpts (any, whether there are some) of a run
# that is not whole and whose files could not be written, and why
def Read.unwritten(printed: Bool, why: String) -> String:
  match printed:
    case True{}:
      "\nThe readers named more than is printed above: the best ranked is printed. The rest could not be written to run files: "
        ++ why
    case False{}:
      ("\nNothing is printed above: the readers named more than a question prints and ranked none of it "
        ++ "before the rest. It could not be written to run files: ") ++ why

# a page's run file: page-<k>.md
def Read.page.file(k: Nat) -> String:
  String.concat(["page-", Nat.show(k), ".md"])

# a source's name with every / as _
def Read.slug(src: String) -> String:
  match src:
    case SNil{}:
      ""
    case SCon{+chr, rest}:
      SCon{Bool.pick(Char, Char.is_eq(chr, '/'), '_', chr), Read.slug(rest)}

# a source's name as its run file has it: its first 60 code points alone
# when a file's name could not hold it all
def Read.brief(src: String) -> String:
  +name = Read.slug(src)
  Bool.pick(String, Nat.is_le(R.Record.octets(name), 240n), name, String.take(name, 60n))

# a file's name, with a _ ahead when it starts as INDEX.md or a page's does
def Read.apart(taken: Bool, name: String) -> String:
  match taken:
    case True{}:
      SCon{'_', name}
    case False{}:
      name

# a source's run file: its name with every / as _, then .md. Two sources
# may have one file (n:a/b and n:a_b), which then holds both
# (laws/RunFilesHoldEverySource.bend)
def Read.file(src: String) -> String:
  +name = Read.brief(src) ++ ".md"
  Read.apart(Bool.or(String.starts_with(name, "INDEX"), String.starts_with(name, "page-")), name)

# an excerpt beside its source's run file
type Filed is Data:
  Filed{file: String, ex: E.Ex}

# excerpts, each beside its source's run file, in order
def Read.filed(xs: List<&2, E.Ex>) -> List<&2, Filed>:
  match xs:
    case Nil{}:
      []
    case Con{+x, rest}:
      Filed{Read.file(E.Excerpt.source(E.Excerpt.rec(x))), x} <> Read.filed(rest)

# the distinct run files of excerpts, sorted
def Read.files(fs: List<&2, Filed>) -> List<&2, String>:
  match fs:
    case Nil{}:
      []
    case Con{Filed{file, _ex}, rest}:
      S.Shard.insert(Read.files(rest), file)

# the distinct sources of excerpts, sorted
def Read.sources(xs: List<&2, E.Ex>, ys: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}:
      ys
    case Con{x, rest}:
      Read.sources(rest, S.Shard.insert(ys, E.Excerpt.source(E.Excerpt.rec(x))))

# x ahead of rest when it is of the source, or of the run file
def Read.of_source.if(hit: Bool, ex: E.Ex, rest: List<&2, E.Ex>) -> List<&2, E.Ex>:
  match hit:
    case True{}:
      ex <> rest
    case False{}:
      rest

# the excerpts of one source, in order
def Read.of_source(+src: String, xs: List<&2, E.Ex>) -> List<&2, E.Ex>:
  match xs:
    case Nil{}:
      []
    case Con{+x, rest}:
      Read.of_source.if(String.eq(E.Excerpt.source(E.Excerpt.rec(x)), src), x,
        Read.of_source(src, rest))

# the excerpts of one run file, in order
def Read.of_file(+name: String, fs: List<&2, Filed>) -> List<&2, E.Ex>:
  match fs:
    case Nil{}:
      []
    case Con{Filed{file, ex}, rest}:
      Read.of_source.if(String.eq(file, name), ex, Read.of_file(name, rest))

# the ts of the last excerpt, or dflt
def Read.last_ts(xs: List<&2, E.Ex>, dflt: String) -> String:
  match xs:
    case Nil{}:
      dflt
    case Con{x, rest}:
      Read.last_ts(rest, E.Excerpt.ts(E.Excerpt.rec(x)))

# a source's INDEX.md line: its file, its excerpt count, its first and
# last ts
def Read.index.line(+src: String, +xs: List<&2, E.Ex>) -> String:
  +first = Read.last_ts(List.take(&2, E.Ex, xs, 1n), "")
  String.concat([Read.file(src), " ", src, " ",
    Nat.show(List.length(&2, E.Ex, xs)), " ", first, " ", Read.last_ts(xs, first), "\n"])

# a page's line of INDEX.md: its file, "next-best", its excerpt count and
# their first and last ts
def Read.index.page(k: Nat, +xs: List<&2, E.Ex>) -> String:
  +first = Read.last_ts(List.take(&2, E.Ex, xs, 1n), "")
  String.concat([Read.page.file(k), " next-best ",
    Nat.show(List.length(&2, E.Ex, xs)), " ", first, " ", Read.last_ts(xs, first), "\n"])

# the line when the page holds an excerpt, else nothing
def Read.index.page.if(empty: Bool, k: Nat, xs: List<&2, E.Ex>) -> String:
  match empty:
    case True{}:
      ""
    case False{}:
      Read.index.page(k, xs)

# INDEX.md's lines of the pages k, k + 1, ...: one per page that holds an
# excerpt
def Read.index.pages(pages: List<&2, List<&2, E.Ex>>, +k: Nat) -> String:
  match pages:
    case Nil{}:
      ""
    case Con{+xs, rest}:
      Read.index.page.if(List.is_empty(&2, E.Ex, xs), k, xs) ++ Read.index.pages(rest, 1n+k)

# INDEX.md's lines of the sources: one line per source
def Read.index(srcs: List<&2, String>, +xs: List<&2, E.Ex>) -> String:
  match srcs:
    case Nil{}:
      ""
    case Con{+src, rest}:
      Read.index.line(src, Read.of_source(src, xs)) ++ Read.index(rest, xs)

# a U32 as a JSON number
def Read.u32(num: U32) -> Value.Json:
  Json.num(U32.show(num))

# strings as JSON strings
def Read.strs.json(xs: List<&2, String>) -> List<&2, Value.Json>:
  match xs:
    case Nil{}:
      []
    case Con{x, rest}:
      Json.str(x) <> Read.strs.json(rest)

# a name's source
def Read.name.source(nm: Name) -> String:
  match nm:
    case Name{source, _n}:
      source

# a name's number
def Read.name.n(nm: Name) -> U32:
  match nm:
    case Name{_source, n}:
      n

# a read as JSON: its run's shard number, then that shard's source and own
# number
def Read.to_json(rd: Read, +names: List<&2, Name>) -> Value.Json:
  match rd:
    case Read{+shard, inst, labels, _ranks, ok, why, prompt_n, prompt_ms, cache_n, ms}:
      Json.obj([("shard", Read.u32(shard)),
        ("source", Json.str(Read.name.source(Read.name(names, shard, 1)))),
        ("n", Read.u32(Read.name.n(Read.name(names, shard, 1)))), ("inst", Json.str(inst)),
        ("labels", Json.arr(Read.strs.json(labels))),
        ("ok", Json.bool(ok)), ("why", Json.str(why)),
        ("prompt_n", Read.u32(prompt_n)), ("prompt_ms", Read.u32(prompt_ms)),
        ("cache_n", Read.u32(cache_n)), ("ms", Read.u32(ms))])

# an excerpt as JSON: its record's id, source, ts and author, and its
# paragraphs as [n, start, end, text]
def Read.ex_json(ex: E.Ex) -> Value.Json:
  E.Ex{rec, paras} = ex
  R.Record{id, ts, source, author, _thread, _parent, _rps, _ptr} = rec
  Json.obj([("id", Json.str(id)), ("source", Json.str(source)),
    ("ts", Json.str(ts)), ("author", Json.str(author)),
    ("paras", Json.arr(R.Record.paras(paras)))])

# excerpts as JSON
def Read.exs.json(xs: List<&2, E.Ex>) -> List<&2, Value.Json>:
  match xs:
    case Nil{}:
      []
    case Con{x, rest}:
      Read.ex_json(x) <> Read.exs.json(rest)

# reads as JSON
def Read.reads.json(rs: List<&2, Read>, +names: List<&2, Name>) -> List<&2, Value.Json>:
  match rs:
    case Nil{}:
      []
    case Con{r, rest}:
      Read.to_json(r, names) <> Read.reads.json(rest, names)

# a run as one JSON object: its excerpts and its reads
def Read.report(xs: List<&2, E.Ex>, rs: List<&2, Read>, names: List<&2, Name>) -> String:
  Json.print(Json.obj([
    ("excerpts", Json.arr(Read.exs.json(xs))),
    ("reads", Json.arr(Read.reads.json(rs, names)))]))
