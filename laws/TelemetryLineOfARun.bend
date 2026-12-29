# Every question `ask`, `serve` and `eval` run, refused or not, appends one
# line to `telemetry.jsonl` under the store: `Tele.line` of the run, a JSON
# object with, in order, `ts` (when it was asked), `via` (`ask`, `serve` or
# `eval`), the `question`, its `filter` as written, its `since` (or null),
# the `authors` it names (none when it names none), `ms` (milliseconds from
# the question to its excerpts), its exit `code` and `refused` (the refusal,
# "" when it ran), then:
#
# - `states`: what the reader whose reads the run took said it had to do for
#   the shards, the value its answer to the run notice held under that name
#   (laws/UnrankedRunIsSaid.bend), as it said it: how many it had in memory
#   and how many it read anew, say. What it says there is the reader's to
#   choose and is read by nothing here. When it said nothing, or none ranked
#   the run, the line has no such field and is otherwise the same;
# - `sources`: each source the filter hits, before the since, with its
#   `shards`, their `chars` (code points) and `paras`;
# - `shards`: each shard the run read, in run order, by its own name
#   (`source`, `n`), with what went in (`chars`, `paras`), its read (`ok`,
#   `ms`, the count of `labels` it named) and what came out (`out_paras`,
#   `out_chars`: the paragraphs its labels kept and their code points);
# - the run's totals: `in_chars` (the shards read), `excerpts` and
#   `out_chars` (the merged excerpts' paragraph code points);
# - `returned`: what the question delivered, each excerpt in order as its
#   record's `id` and `author` and the numbers of its `paras`, so that a past
#   question's result is read again with `episteme show <id>#<n>` and no
#   reader is asked.
#
# A shard with no read is not ok, with ms and labels 0. The example pins
# the field names and their order.
#
# The line is on a line of its own whatever the file holds: a machine that
# lost power in a write leaves half a line, or NULs, at the end, and the next
# line put right behind it was lost with it. `Tele.gap(last)` goes ahead of
# the line, by the file's last octet: with it the file ends with a line feed,
# or is empty, before the line begins (`gap_ends_the_line`), and after a
# whole line it is nothing (`gap_after_a_whole_line`).
#
# The paragraph counts are given to `Tele.line.with` beside the shards, so
# that a shard the question did not read from its file is listed with
# the count its source's sizes file holds (src/store.bend); `Tele.line` is
# that line with every count taken from the shard itself.
import Base
import ../src/para.bend as P
import ../src/record.bend as R
import ../src/shard.bend as S
import ../src/filter.bend as F
import ../src/excerpt.bend as E
import ../src/read.bend as Rd
import ../src/telemetry.bend as T
import ezjson@1.6.0.0/main.bend as Json
import ezjson@1.6.0.0/src/value.bend as Value

# a book section of two paragraphs
def tele.rec() -> R.Record:
  R.Record{"s1", "t", "book:x/y", "", "", "",
    [P.Para{1, 0, 10, "0123456789"}, P.Para{2, 12, 15, "abc"}], ""}

# a frozen shard of the section, the third of its source
def tele.shard(num: U32) -> S.Shard:
  S.Shard{num, [S.Item{tele.rec(), 1, 2}], ["book:x/y"], 40, True{}}

# a read of the run's shard 1 that named p2
def tele.read() -> Rd.Read:
  Rd.Read{1, "u", ["p2"], [], True{}, "", 30, 5, 0, 7}

# LAW: an example: a run of one shard, for a question that names an author,
# whose read kept one paragraph of three code points
law tele_example:
  for u: Unit
  {T.Tele.line(T.Asked{"2026-11-03T00:00:00.000Z", "ask", "q?", [F.Prefix{"book:x/"}], None{}, ["noah"], 9n, 0, "", None{}},
      [tele.shard(3)], [tele.shard(1)], [Rd.Name{"book:x/y", 3}], [tele.read()],
      [E.Ex{tele.rec(), [P.Para{2, 12, 15, "abc"}]}])
    == "{\"ts\":\"2026-11-03T00:00:00.000Z\",\"via\":\"ask\",\"question\":\"q?\",\"filter\":[\"book:x/\"],\"since\":null,\"authors\":[\"noah\"],\"ms\":9,\"code\":0,\"refused\":\"\",\"sources\":[{\"source\":\"book:x/y\",\"shards\":1,\"chars\":40,\"paras\":2}],\"shards\":[{\"source\":\"book:x/y\",\"n\":3,\"chars\":40,\"paras\":2,\"ok\":true,\"ms\":7,\"labels\":1,\"out_paras\":1,\"out_chars\":3}],\"in_chars\":40,\"excerpts\":1,\"out_chars\":3,\"returned\":[{\"id\":\"s1\",\"author\":\"\",\"paras\":[2]}]}"
    : String}

# a field ahead of the others, unless it is the one named states
def ahead(
  same: Bool,
  name: String,
  js: Value.Json,
  rest: List<&1, String & Value.Json>
) -> List<&1, String & Value.Json>:
  match same:
    case True{}:
      rest
    case False{}:
      (name, js) <> rest

# the fields of a line but the one named states
def besides(fields: List<&1, String & Value.Json>) -> List<&1, String & Value.Json>:
  match fields:
    case Nil{}:
      []
    case Con{field, rest}:
      match field:
        case (+name, js):
          ahead(String.eq(name, "states"), name, js, besides(rest))

# a question whose reader said states of its shards
def saying(q: T.Asked, states: Maybe<&2, Value.Json>) -> T.Asked:
  match q:
    case T.Asked{ts, via, question, filter, since, who, ms, code, why, _said}:
      T.Asked{ts, via, question, filter, since, who, ms, code, why, states}

# LAW: the line is its fields, printed as one JSON object
law tele_line_is_its_fields:
  for q: T.Asked
  for all: List<&2, S.Shard>
  for ap: List<&2, Nat>
  for +hits: List<&2, S.Shard>
  for hp: List<&2, Nat>
  for names: List<&2, Rd.Name>
  for +rs: List<&2, Rd.Read>
  for +xs: List<&2, E.Ex>
  {T.Tele.line.with(q, all, ap, hits, hp, names, rs, xs)
    == Json.print(Json.obj(T.Tele.fields(q, all, ap, hits, hp, names, rs, xs))) : String}

# LAW: what the reader said is among them, as it said it, whatever it said
# and whatever the question and its run were
law tele_says_what_the_reader_said:
  for q: T.Asked
  for js: Value.Json
  for all: List<&2, S.Shard>
  for ap: List<&2, Nat>
  for +hits: List<&2, S.Shard>
  for hp: List<&2, Nat>
  for names: List<&2, Rd.Name>
  for +rs: List<&2, Rd.Read>
  for +xs: List<&2, E.Ex>
  {Json.get(Json.obj(T.Tele.fields(saying(q, Some{js}), all, ap, hits, hp, names, rs, xs)), "states") == js : Value.Json}

# LAW: when it said nothing the line has no such field
law tele_says_nothing_unsaid:
  for q: T.Asked
  for all: List<&2, S.Shard>
  for ap: List<&2, Nat>
  for +hits: List<&2, S.Shard>
  for hp: List<&2, Nat>
  for names: List<&2, Rd.Name>
  for +rs: List<&2, Rd.Read>
  for +xs: List<&2, E.Ex>
  {Json.has(Json.obj(T.Tele.fields(saying(q, None{}), all, ap, hits, hp, names, rs, xs)), "states") == False{} : Bool}

# LAW: every other field, and their order, is the same whatever it said
law tele_is_otherwise_the_same:
  for +q: T.Asked
  for states: Maybe<&2, Value.Json>
  for all: List<&2, S.Shard>
  for ap: List<&2, Nat>
  for +hits: List<&2, S.Shard>
  for hp: List<&2, Nat>
  for names: List<&2, Rd.Name>
  for +rs: List<&2, Rd.Read>
  for +xs: List<&2, E.Ex>
  {besides(T.Tele.fields(saying(q, states), all, ap, hits, hp, names, rs, xs))
    == T.Tele.fields(saying(q, None{}), all, ap, hits, hp, names, rs, xs) : List<&1, String & Value.Json>}

# LAW: Tele.line is Tele.line.with given each shard's own paragraph count,
# for the shards the filter hits and for those the run read
law tele_counts:
  for ts: String
  for via: String
  for question: String
  for filter: List<&2, F.Sel>
  for since: Maybe<&2, String>
  for who: List<&2, String>
  for ms: Nat
  for code: U32
  for why: String
  for states: Maybe<&2, Value.Json>
  for +all: List<&2, S.Shard>
  for +hits: List<&2, S.Shard>
  for names: List<&2, Rd.Name>
  for +rs: List<&2, Rd.Read>
  for +xs: List<&2, E.Ex>
  {T.Tele.line(T.Asked{ts, via, question, filter, since, who, ms, code, why, states}, all, hits, names, rs, xs)
    == T.Tele.line.with(T.Asked{ts, via, question, filter, since, who, ms, code, why, states}, all,
      T.Tele.counts(all), hits, T.Tele.counts(hits), names, rs, xs)
    : String}

# the octets of a text of ASCII
def codes(str: String) -> List<&2, U32>:
  match str:
    case SNil{}:
      []
    case SCon{chr, rest}:
      Char.to_u32(chr) <> codes(rest)

# the last of a file's octets, none of an empty one
def last(file: List<&2, U32>) -> List<&2, U32>:
  match file:
    case Nil{}:
      []
    case Con{end, Nil{}}:
      [end]
    case Con{_oct, Con{next, rest}}:
      last(next <> rest)

# True when a file is empty or ends with a line feed
def whole(file: List<&2, U32>) -> Bool:
  match file:
    case Nil{}:
      True{}
    case Con{end, Nil{}}:
      U32.is_eq(end, 10)
    case Con{_oct, Con{next, rest}}:
      whole(next <> rest)

# LAW: with the gap for its last octet put behind it, a file is empty or
# ends with a line feed, whatever it held
law gap_ends_the_line:
  for +file: List<&2, U32>
  {whole(List.append(&2, U32, file, codes(T.Tele.gap(last(file))))) == True{} : Bool}

# LAW: a file that does already has nothing put behind it
law gap_after_a_whole_line:
  for +file: List<&2, U32>
  for e: {whole(file) == True{} : Bool}
  {T.Tele.gap(last(file)) == "" : String}
