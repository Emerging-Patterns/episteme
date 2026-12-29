# A question is answered while an ingest writes the store, and after one that
# was killed anywhere: from the shards as they were before the batch being
# packed or as they are after it, never from a mix and never from a wrong
# paragraph.
#
# An ingest writes a batch to the log and then packs it, one source at a
# time: into the source's directory it writes the shards that freeze, each a
# numbered file, then the tail, then the source's `sizes` file, each whole or
# not at all. A question takes from the `sizes` file which shards the source
# has (`Held`: its frozen shards 1 to n and its tail n + 1, with what their
# sizes are), so until that file is written it reads the shards of before
# the batch, and from then on those of after it. Both can be read at every
# moment: the shard a number names is the tail when the tail has that number
# and the file of that number when it does not, and what is found there
# opens with the paragraphs the shard had when the question began, under
# their labels, whatever was written since (`labels_stay`). So the label a
# reader gives names the paragraph the reader saw. What came into the shard
# after those is of a later batch, and a reader may have seen that too: its
# labels are dropped, each with its rank, and no others (`seen_ranked`,
# `seen_unranked`), so an answer never holds a part of a batch. What the
# `sizes` file
# says after a batch is what it says of the whole source packed at once
# (`set_extends`), and how many paragraphs a shard has there is how many
# labels it has (`size_labels`).
#
# A source one of whose records was changed or removed is packed again from
# shard 1, and its shards are then other shards. They are written beside its
# directory and exchanged with it in one step. Its `sizes` file names the
# batch that did so (`swap`): a question that finds another name there than
# the one it began with, when it reads the paragraphs its readers chose,
# begins again, four times at most, and after that counts those shards among the
# failed ones (`gone_failed`, `gone_others`, `gone_code`), so that it never
# answers with a paragraph no reader chose. The name lasts: whatever an ingest
# does to the source later, a batch after another or the mending of a `sizes`
# file it was cut short before, the file goes on naming that batch
# (`swap_seen`), and a source that is only packed on, or mended, keeps the
# name it had, so that no question begins again for that (`packed_on_same`).
# So the file is looked at once, after the last of those shards was read, and
# not after each: what it names then says of every one of them that it was
# read before the source was packed again, whatever was done to the source
# between that reading and the look (`kept_read`, `kept_on`).
#
# How far the shards are behind the log is said, not refused: a question
# over shards that miss the last `left` batches is answered and ends with a
# line that says how many they are (`ready_packed`, `left_said`). It is
# refused only when nothing of the log is packed at the configured shard
# size (`ready_empty`, `ready_unpacked`): that would answer that the record
# holds nothing.
#
# Trusted, on src/store.bend: that a file is written whole or not at all and
# in the order given, and that the exchange of two directories is one step
# where the system has it. What is assumed here: `labels_stay` is for a
# source whose shards have each a number of their own, as fewer than 2^32
# have.
# also rests on: laws/FreezingIsStable.bend and laws/ExtendResumesPack.bend
import Base
import ../src/record.bend as R
import ../src/shard.bend as S
import ../src/excerpt.bend as E
import ../src/read.bend as Rd
import ../src/packed.bend as K
import ./defs/FrozenShards.bend as D1
import ./defs/Specification.bend as D2
import ./defs/ThreeParagraphRecord.bend as D3

# --- a source's directory while a batch is packed ---

# a source's directory: its numbered files, in order, and its tail
type Files is Data:
  Files{numbered: List<&2, S.Shard>, tail: S.Shard}

# a shard's number
def num(sh: S.Shard) -> U32:
  match sh:
    case S.Shard{n, _items, _sources, _chars, _frozen}:
      n

# sh when hit, else what the rest gives
def file.if(hit: Bool, sh: S.Shard, rest: Maybe<&2, S.Shard>) -> Maybe<&2, S.Shard>:
  match hit:
    case True{}:
      Some{sh}
    case False{}:
      rest

# the shard in the file of a number, or none
def file(+n: U32, ss: List<&2, S.Shard>) -> Maybe<&2, S.Shard>:
  match ss:
    case Nil{}:
      None{}
    case Con{+sh, rest}:
      file.if(K.Packed.is(sh, n), sh, file(n, rest))

# the shard numbered n that a question finds: the tail when that is its
# number, else the one in the file of that number
def found(dir: Files, +n: U32) -> Maybe<&2, S.Shard>:
  match dir:
    case Files{numbered, +tail}:
      file.if(K.Packed.is(tail, n), tail, file(n, numbered))

# the empty shard 1
def none() -> S.Shard:
  S.Shard{1, [], [], 0, False{}}

# the directory of a source with the frozen shards old and the tail tail
# while the shards new are written there: the first j of the ones that
# froze, and, once done, all of them and the new tail
def during(
  old: List<&2, S.Shard>,
  +tail: S.Shard,
  +new: List<&2, S.Shard>,
  j: Nat,
  done: Bool
) -> Files:
  match done:
    case False{}:
      Files{List.append(&2, S.Shard, old, List.take(&2, S.Shard, D1.frozen(new), j)), tail}
    case True{}:
      Files{List.append(&2, S.Shard, old, D1.frozen(new)), D2.final(new, tail)}

# True when none of ss has the number of sh
def differs(+sh: S.Shard, ss: List<&2, S.Shard>) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{head, rest}:
      Bool.and(Bool.not(K.Packed.is(sh, num(head))), differs(sh, rest))

# True when no two of ss have one number
def apart(ss: List<&2, S.Shard>) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{+head, +rest}:
      Bool.and(differs(head, rest), apart(rest))

# sh is one of ss
def among(sh: S.Shard, ss: List<&2, S.Shard>) -> Data:
  match ss:
    case Nil{}:
      Empty
    case Con{head, rest}:
      Either<&2, &2, {sh == head : S.Shard}, among(sh, rest)>

# how many labels a size says its shard has
def counted(sz: K.Sz) -> U32:
  match sz:
    case K.Sz{_chars, paras, _last, _recs}:
      paras

# LAW: a shard's size says how many labels it has
law size_labels:
  for sh: S.Shard
  {counted(K.Packed.size(sh)) == U32.from_nat(List.length(&2, S.Shard.Label(), S.Shard.labels(sh))) : U32}

# LAW: what the code makes of the texts of a source's files is the shard that
# is found there: the tail read, or, when that has another number, the shard
# text, the file of the number, holds
law found_code:
  for +numbered: List<&2, S.Shard>
  for +tail: S.Shard
  for +n: U32
  for +text: String
  for h: {S.Shard.of_json(text) == file(n, numbered) : Maybe<&2, S.Shard>}
  {K.Packed.found.or(Some{tail}, n, text) == found(Files{numbered, tail}, n) : Maybe<&2, S.Shard>}

# LAW: while the batch ys is packed after the records xs of a source, at
# every step (any number of the shards that froze written, the tail written
# or not), each shard the source had is found by its number, and its labels
# are the first labels of what is found: each still names the record and the
# paragraph it named
law labels_stay:
  for +cap: U32
  for +xs: List<&2, R.Record>
  for +ys: List<&2, R.Record>
  for j: Nat
  for done: Bool
  for +sh: S.Shard
  for hs: among(sh, S.Shard.pack(cap, 1, xs))
  for ha: {apart(List.append(&2, S.Shard, D1.frozen(S.Shard.pack(cap, 1, xs)),
    S.Shard.extend(cap, D2.final(S.Shard.pack(cap, 1, xs), none()), ys))) == True{} : Bool}
  exs at: S.Shard
  exs more: List<&2, S.Shard.Label()>
  Pair({found(during(D1.frozen(S.Shard.pack(cap, 1, xs)), D2.final(S.Shard.pack(cap, 1, xs), none()),
      S.Shard.extend(cap, D2.final(S.Shard.pack(cap, 1, xs), none()), ys), j, done), num(sh))
      == Some{at} : Maybe<&2, S.Shard>},
    {S.Shard.labels(at) == List.append(&2, S.Shard.Label(), S.Shard.labels(sh), more)
      : List<&2, S.Shard.Label()>})

# LAW: the set of the packing of xs, after the batch ys, is that of the
# shards of xs ++ ys, for records with fewer than 2^32 paragraphs
law set_extends:
  for +cap: U32
  for before: U32
  for +covered: U32
  for +swap: U32
  for +xs: List<&2, R.Record>
  for +ys: List<&2, R.Record>
  for hc: D2.counted(xs)
  {K.Packed.next(K.Packed.set(before, swap, [], S.Shard.pack(cap, 1, xs)), covered,
      S.Shard.extend(cap, D2.final(S.Shard.pack(cap, 1, xs), none()), ys))
    == K.Packed.set(covered, swap, [], S.Shard.pack(cap, 1, List.append(&2, R.Record, xs, ys)))
    : K.Held}

# LAW: a batch leaves the sizes of the shards that were frozen before it as
# they were, ahead of those it freezes
law sizes_stay:
  for +st: K.Held
  for covered: U32
  for ss: List<&2, S.Shard>
  exs more: List<&2, K.Sz>
  {K.Packed.sizes(K.Packed.next(st, covered, ss)) == List.append(&2, K.Sz, K.Packed.sizes(st), more)
    : List<&2, K.Sz>}

# --- a source packed again ---

# what an ingest does to the set of a source that has shards, but for packing
# it again: it packs a batch, whose shards ss it writes after the frozen
# ones, or mends the set with the frozen shards' sizes szs and the tail sh
type Step is Data:
  Packs{covered: U32, ss: List<&2, S.Shard>}
  Mends{covered: U32, szs: List<&2, K.Sz>, sh: S.Shard}

# the set st after the steps, in order
def after(steps: List<&2, Step>, st: K.Held) -> K.Held:
  match steps:
    case Nil{}:
      st
    case Con{step, rest}:
      match step:
        case Packs{covered, ss}:
          after(rest, K.Packed.next(st, covered, ss))
        case Mends{covered, szs, sh}:
          after(rest, K.Packed.mended(st, covered, szs, sh))

# LAW: a question that began with a set finds the same source after any steps
law packed_on_same:
  for steps: List<&2, Step>
  for +st: K.Held
  {K.Packed.still(Some{after(steps, st)}, K.Packed.swap(Some{st})) == True{} : Bool}

# LAW: a question that began with a source of the swap swap finds another
# once the batch covered packed it again, and after any steps from there. No
# batch has the number of one before it; a reshard may pack a source again
# under the number it has, and gives the shards it had, unless those held an
# id twice (laws/ReshardHoldsAnIdOnce.bend)
law swap_seen:
  for steps: List<&2, Step>
  for +covered: U32
  for ss: List<&2, S.Shard>
  for +swap: U32
  for h: {U32.is_eq(covered, swap) == False{} : Bool}
  {K.Packed.still(Some{after(steps, K.Packed.again(covered, ss))}, swap) == False{} : Bool}

# LAW: and once its directory names no set, unless it began with one that had
# not been packed again
law unnamed_seen:
  for +swap: U32
  for h: {U32.is_eq(0, swap) == False{} : Bool}
  {K.Packed.still(None{}, swap) == False{} : Bool}

# what an ingest does to the set of a source that has shards: a step, or it
# packs the source again from shard 1 into ss, with the batch covered
type Turn is Data:
  Goes{step: Step}
  Again{covered: U32, ss: List<&2, S.Shard>}

# the set st after the turns, in order
def turned(turns: List<&2, Turn>, st: K.Held) -> K.Held:
  match turns:
    case Nil{}:
      st
    case Con{Goes{step}, rest}:
      turned(rest, after([step], st))
    case Con{Again{covered, ss}, rest}:
      turned(rest, K.Packed.again(covered, ss))

# whether no turn packs the source again with the batch swap
def others(turns: List<&2, Turn>, +swap: U32) -> Bool:
  match turns:
    case Nil{}:
      True{}
    case Con{Goes{_step}, rest}:
      others(rest, swap)
    case Con{Again{covered, _ss}, rest}:
      Bool.and(Bool.not(U32.is_eq(covered, swap)), others(rest, swap))

# LAW: a shard that is kept by a look at the source's set after the turns
# before and later was read, after those before, of the source the question
# began with. No turn has the batch that source was last packed again with,
# as swap_seen says
law kept_read:
  for +before: List<&2, Turn>
  for +later: List<&2, Turn>
  for +st: K.Held
  for got: Maybe<&2, S.Shard>
  for sh: S.Shard
  for hn: {others(List.append(&2, Turn, before, later), K.Packed.swap(Some{st})) == True{} : Bool}
  for hk: {K.Packed.kept(got, K.Packed.swap(Some{st}),
    Some{turned(List.append(&2, Turn, before, later), st)}) == Some{sh} : Maybe<&2, S.Shard>}
  {K.Packed.still(Some{turned(before, st)}, K.Packed.swap(Some{st})) == True{} : Bool}

# LAW: and a shard of a source that was only packed on, or mended, is kept
law kept_on:
  for steps: List<&2, Step>
  for +st: K.Held
  for +got: Maybe<&2, S.Shard>
  {K.Packed.kept(got, K.Packed.swap(Some{st}), Some{after(steps, st)}) == got : Maybe<&2, S.Shard>}

# --- shards that grew while they were read ---

# a label a reader named, and its rank
type Named is Data:
  Named{label: String, rank: U32}

# nm ahead of rest unless late
def early.if(late: Bool, nm: Named, rest: List<&2, Named>) -> List<&2, Named>:
  match late:
    case True{}:
      rest
    case False{}:
      nm <> rest

# those of ps, in order, whose label is of none of the paragraphs late
def early(ps: List<&2, Named>, +late: List<&2, S.Shard.Label()>) -> List<&2, Named>:
  match ps:
    case Nil{}:
      []
    case Con{nm, rest}:
      match nm:
        case Named{+label, rank}:
          early.if(E.Excerpt.known(label, late), Named{label, rank}, early(rest, late))

# the labels of ps
def labels(ps: List<&2, Named>) -> List<&2, String>:
  match ps:
    case Nil{}:
      []
    case Con{nm, rest}:
      match nm:
        case Named{label, _rank}:
          label <> labels(rest)

# the ranks of ps
def ranks(ps: List<&2, Named>) -> List<&2, U32>:
  match ps:
    case Nil{}:
      []
    case Con{nm, rest}:
      match nm:
        case Named{_label, rank}:
          rank <> ranks(rest)

# LAW: of the labels a reader ranked, those of the paragraphs late are
# dropped, and every other keeps its rank and its place
law seen_ranked:
  for +late: List<&2, S.Shard.Label()>
  for +ps: List<&2, Named>
  {Rd.Read.without.go(labels(ps), ranks(ps), late) == (labels(early(ps, late)), ranks(early(ps, late)))
    : List<&2, String> & List<&2, U32>}

# LAW: and so of the labels of a reader that gave no ranks
law seen_unranked:
  for +late: List<&2, S.Shard.Label()>
  for +ps: List<&2, Named>
  {Rd.Read.without.go(labels(ps), [], late) == (labels(early(ps, late)), []) : List<&2, String> & List<&2, U32>}

# LAW: an example: a shard of two paragraphs when the run began has three
# when it is read: p3, named first, is dropped, and p1 keeps its rank
law seen_example:
  for u: Unit
  {Rd.Read.without([Rd.Read{1, "u", ["p1", "p3"], [2, 1], True{}, "", 0, 0, 0, 5}],
      Rd.Read.grown([S.Shard{1, [S.Item{D3.trio(), 1, 3}], ["chat:honcho"], 40, False{}}], [2n]))
    == [Rd.Read{1, "u", ["p1"], [2], True{}, "", 0, 0, 0, 5}] : List<&2, Rd.Read>}

# --- shards that went while they were read ---

# LAW: a read of a shard that is gone comes back failed, whatever it named
law gone_failed:
  for +gone: List<&2, U32>
  for +rd: Rd.Read
  for h: {Rd.Read.has(Rd.Read.shard(rd), gone) == True{} : Bool}
  {Rd.Read.ok(Rd.Read.gone.one(gone, rd)) == False{} : Bool}

# LAW: a read of any other shard is left as it is
law gone_others:
  for +gone: List<&2, U32>
  for +rd: Rd.Read
  for h: {Rd.Read.has(Rd.Read.shard(rd), gone) == False{} : Bool}
  {Rd.Read.gone.one(gone, rd) == rd : Rd.Read}

# LAW: a run one of whose shards is gone does not come back whole: it exits
# as a run with a failed read does
law gone_code:
  for +gone: List<&2, U32>
  for +rd: Rd.Read
  for rest: List<&2, Rd.Read>
  for h: {Rd.Read.has(Rd.Read.shard(rd), gone) == True{} : Bool}
  {Rd.Read.code(Rd.Read.gone(rd <> rest, gone)) == 1 : U32}

# --- how far the shards are behind the log ---

# LAW: once a batch is packed a read goes on, however many are left
law ready_packed:
  for +chars: U32
  for +mark: U32
  for +left: U32
  for h: {U32.is_eq(mark, 0) == False{} : Bool}
  {K.Packed.ready(chars, mark, left) == Done{left} : Result<&2, &2, String, U32>}

# LAW: a read of an empty store goes on, with nothing left
law ready_empty:
  for +chars: U32
  {K.Packed.ready(chars, 0, 0) == Done{0} : Result<&2, &2, String, U32>}

# LAW: a read is refused when the log holds batches and none is packed
law ready_unpacked:
  for +chars: U32
  for +left: U32
  for h: {U32.is_eq(left, 0) == False{} : Bool}
  exs why: String
  {K.Packed.ready(chars, 0, left) == Fail{why} : Result<&2, &2, String, U32>}

# LAW: when batches are left the answer says so
law left_said:
  for +left: U32
  for h: {U32.is_eq(left, 0) == False{} : Bool}
  {String.is_empty(K.Packed.left(left)) == False{} : Bool}

# LAW: when none is left it says nothing
law left_none:
  for u: Unit
  {K.Packed.left(0) == "" : String}

# LAW: an example: the line for one batch, and for three
law left_example:
  for u: Unit
  {[K.Packed.left(1), K.Packed.left(3)] == [
    "1 log batch is not packed yet, and what it holds may be missing here: an ingest is packing it, or run episteme ingest",
    "3 log batches are not packed yet, and what they hold may be missing here: an ingest is packing them, or run episteme ingest"]
    : List<&2, String>}

# LAW: an example: a sizes file reads back as the set it was written of
law sizes_example:
  for u: Unit
  {K.Packed.read(K.Packed.text(K.Held{12, 7, [K.Sz{41779, 152, "2026-10-30T12:00:00.000Z", 31},
      K.Sz{40100, 98, "2026-10-30T12:00:01.250Z", 20}], K.Sz{120, 2, "", 0}}))
    == Some{K.Held{12, 7, [K.Sz{41779, 152, "2026-10-30T12:00:00.000Z", 31},
      K.Sz{40100, 98, "2026-10-30T12:00:01.250Z", 20}], K.Sz{120, 2, "", 0}}} : Maybe<&2, K.Held>}

# LAW: an example: a sizes file of before it held a set is none, and its
# sizes are read as they were; a cut one is none
law old_sizes_example:
  for u: Unit
  {(K.Packed.read("[[41779,152,\"2026-10-30T12:00:00.000Z\",31]]\n"),
      (K.Packed.read("{\"covered\":12,\"swap\":0,\"frozen\":[[41779,15"),
        K.Packed.old("[[41779,152,\"2026-10-30T12:00:00.000Z\",31]]\n")))
    == (None{}, (None{}, [K.Sz{41779, 152, "2026-10-30T12:00:00.000Z", 31}]))
    : Maybe<&2, K.Held> & (Maybe<&2, K.Held> & List<&2, K.Sz>)}
