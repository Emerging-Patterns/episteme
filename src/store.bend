# episteme/src/store: the data under EPISTEME_HOME. The log is
# log/<batch>.jsonl, batches numbered from 1 and never changed, each a
# header line {"conn", "cursor"} (the connector that wrote it and its
# cursor after it) and then one record per line; the shards of one size
# are split by source: shards/<chars>/<Shard.dir(source)>/<n>.json when
# frozen and .../tail.json, {"covered", "shard"}, for the tail and the
# last batch packed into it, beside .../sizes, the set of the shards the
# source has with their sizes, and shards/<chars>/covered.json, {"covered"},
# the last batch every source of that size is caught up with;
# ids/ says where in the log the records of an id are; config.json holds
# the settings. Numbers in file names are zero-padded to 8 digits, so name
# order is number order. IO: the trusted shell, which only runs what the
# pure core decides.
#
# Trusted, not proved: `src/store.bend` keeps the data under `Store.home()`,
# `$EPISTEME_HOME` or `$HOME/.local/share/episteme`, with numbers in file names
# zero-padded to 8 digits and directories made with `mkdir -p`. `Store.config`
# reads `config.json`, first writing `{"shard_tokens": 16384,
# "chars_per_token": 255, "pool": [["http://127.0.0.1:18111", 4]],
# "budget_tokens": 4000}` when it is missing, and stops, naming the field,
# when one is missing or of the wrong kind (`pool` must be an array of `[url,
# slots]`). `Store.cap` is `shard_tokens * chars_per_token / 100` characters
# and stops with a message when the product overflows 32 bits or the size is
# under `2 * Para.max()`. `Store.append(k, conn, c, xs)` writes the batch
# numbered `k`, one above the log's last, as one file with ezsys's
# `file.save` (written whole or not at all): a header line `{"conn": conn,
# "cursor": c}`, then one `Record.to_line` per record; it stops rather than
# overwrite a batch that exists. The shards of
# one size are split by source (laws/ShardHoldsOneSource.bend) under
# `shards/<chars>/<Shard.dir(s)>/` (laws/SourceDirsAreSafeAndDistinct.bend).
# `Store.put_shards(dir, set, ss, k)` writes a source's shards after the
# frozen ones of its set, in the order given: each frozen one to `<n>.json`
# in its directory, then the tail to `tail.json` there as `{"covered": k,
# "shard": ...}`, `k` the last log batch holding one of the source's records
# packed, and last `sizes`, the set of the source's shards with their sizes
# (`Packed.text`, src/packed.bend). Each file is written whole or not at all,
# and nothing reads the frozen files or the new tail as new shards before
# `sizes` names them, so writing `sizes` is the one step that shows a batch.
# `Store.tail(chars, s)` reads the tail, or answers None when the source has
# no `tail.json`, and stops, telling the user to run `episteme ingest
# --reshard`, when there is none but a `sizes`, which is written after it: a
# tail that was there is lost. A directory with neither is one whose first
# shards an ingest did not finish; the next one writes them again. Before a
# batch is packed into a source that has shards, `Store.mend` writes its
# `sizes` when that does not cover the batch the tail does, as an ingest cut
# short between the two leaves it.
# `Store.set` reads a source's `sizes`. When that holds no set, as in a
# source last packed before `sizes` was one (it then held the frozen shards'
# sizes, and `tailsize` the tail's), the set is made of those when they are
# as many as the directory's shard files, else of the files, and the next
# batch packed into the source writes it.
# `Store.light(chars, f)` answers the shards of the sources `f` picks as
# lights: their numbers, sources, code points, paragraph counts and latest
# record ts from the set, no items. `Store.lits` reads the shards of some: the
# tail's number is in `tail.json` until that tail freezes and in `<n>.json`
# from then on, so it is found in one or the other whatever is packed
# meanwhile, and it begins with the paragraphs the light counted
# (laws/QuestionsRunWhileIngestWrites.bend). It answers None for one when
# `sizes` names another `swap` than the light's, the batch that last replaced
# the source's shards, or the file is gone. Each source's `sizes` is read once,
# after the last of the shards. `Store.held(dir)` reads every shard of a set
# the same way, again when a swap came between. Both read the files one by one
# and parse their texts side by side (laws/ShardsAreReadSideBySide.bend).
# `Store.swap_shards(chars, s, olds, ss, k)` replaces all of source `s`'s
# shards of one size, `olds`, as a source packed again from shard 1 needs
# (src/ingest.bend): it makes `ss` and `sizes` as `Store.put_shards` would in
# `repack/<chars>/<Shard.dir(s)>/` (`Store.swap`), first removing what a run
# cut short left there, then exchanges the two directories in one step (`mv
# --exchange`) and removes the old one, so a reader sees the old shards or
# the new. Where the system or its `mv` has no such step, the source's
# directory is renamed to that path with `.old` after it and the new one into
# its place: between the two the source has no directory, a question then
# reads the others, and `Store.tail` puts the old one back when an ingest was
# cut short there. Frozen shards change only so: replaced whole, by a swap.
# Of `ss` it saves those that changed; the file of a frozen shard that is as it
# was is linked there from the source's directory, under its name (`ln`, some
# files a run), and keeps its time (laws/UnchangedShardsKeepTheirFiles.bend).
# When a link cannot be made every shard is saved. Links rest on this: a file
# of the store is never opened for writing, by this or a later run. It is saved
# under another name and renamed (`Store.save`), so what a run cut short left
# in `repack/` may be links to the files questions read, and saving over it or
# removing it leaves those as they are.
# `shards/<chars>/covered.json`, `{"covered": k}`, is the mark: every source
# is caught up with the log up to batch `k`; `Store.mark` reads it, 0 when it
# is missing. `Store.ids.catch(k, _)` notes the lines of the log's batches up to
# `k` that are not noted yet (src/ids.bend), one line in memory at a time,
# each at the byte it begins at in the batch's file, into `ids/noted`: `<last
# batch noted> <1 when there are notes on the shelves, else 0>`, then a line
# `<number of the id> <batch> <byte>` for each note, the last first, and
# `end`. When those are 8,000, or 200,000 while many batches are noted at
# once, it writes them ahead of what `ids/<shelf>` holds, each shelf in turn,
# and then `ids/noted` without them: cut short between, the next one puts
# them there again, and a note that is there twice says nothing new. A shelf
# written before there were notes on the shelves is written over.
# `Store.ids.mend` reads the last bytes of each shelf and removes `ids/noted`
# when one is lost or cut short, so that all are noted again
# (laws/LostNotesAreWrittenAgain.bend).
# `Store.told(id)` reads `ids/noted` and then the id's shelf, and `Store.find`
# by what they tell the log's batches as `Ids.asks` lists them, the last first
# (laws/ShowFindsAnyId.bend): a line at its byte with `File.read_at`, or a
# batch line by line, of which only a line that opens as a record of the id
# does is parsed. When what it finds is a removal, or of another source than
# the id names, it goes through the same batches line by line for all the
# records with the id (laws/ShowFindsWhatASourceHolds.bend). `Store.known`
# reads `ids/noted` and then each shelf that one of an input's ids is on, one
# in memory at a time, and `Store.lasts` reads the batches `Ids.lines` lists
# for each id, the same way (laws/InputIsComparedByNotes.bend). Notes of more
# batches than the log has are given up and written again (`Ids.within`). A
# log whose batches were written over needs its `ids/` removed, or
# `--reshard`, before the next ingest of records: one whose note is missing
# would be taken as new, and be in the shards twice until a `--reshard`
# (laws/ReshardHoldsAnIdOnce.bend).
# `Store.left(k)` counts the batches after it by opening `k + 1`,
# `k + 2`, ... until there is none, and `Store.ready(chars)` is
# `Packed.ready` of the two. `Store.light` reads, in name order, the directories
# under `shards/<chars>/` whose name `Filter.reads(f, ...)` takes
# (laws/FilterHitsChosenSources.bend: `Shard.undir` reads it as a source
# `Filter.picks` takes; the empty prefix takes every source), each one's
# frozen shards in ascending number and then its tail; any other name is
# skipped. A file or directory that is not there reads as an empty one
# (`Store.peek`, `Store.names`); one that is there and cannot be read stops
# the command with its path and the reason (`Store.got`,
# laws/UnreadableIsNotMissing.bend).
#
# Why it is trusted: It is IO sequencing over ezsys's `file.read`, `file.save`,
# `file.write` and `dir.list` and Base's `Process.run` (`mkdir -p`, `rm -rf`, `mv -T`,
# `ln -t`),
# which no law reaches; ezsys's own gate trusts the same effects (on its
# src/sys.bend). An input that may be a pipe is read with Base's
# `File.read_bytes`, its pieces decoded by laws/InputBytesDecodeAsOneText.bend.
# `tests/smoke.sh` runs it end to end.
import Base
import ./record.bend as R
import ./shard.bend as S
import ./para.bend as P
import ./filter.bend as F
import ./packed.bend as K
import ./live.bend as L
import ./utf8.bend as U
import ./ids.bend as I
import ./missing.bend as M
import ezsys@0.4.0.0/main.bend as Sys
import ezjson@1.6.0.0/main.bend as Json
import ezjson@1.6.0.0/src/value.bend as Value

# a reader instance: its URL and its slot count
type Slot is Data:  # noqa: L001 IO shell type: no law can import this module (foreign effects)
  Slot{url: String, slots: U32}

# the settings: the shard size in reader tokens, characters per token
# times 100 (255 is 2.55), the reader pool, the budget of the excerpts
# a question prints, in tokens, and how deep a run is sifted, in tokens,
# when config.json says (`depth_tokens`, laws/DepthLimitsARankedRun.bend)
type Config is Data:  # noqa: L001 IO shell type: no law can import this module (foreign effects)
  Config{shard_tokens: U32, chars_per_token: U32, pool: List<&2, Slot>,
    budget_tokens: U32, depth_tokens: Maybe<&2, U32>}

# the data directory: $EPISTEME_HOME, or $HOME/.local/share/episteme
def Store.home() -> IO(String):
  do IO<String>:
    home : String <- Sys.env.or("HOME", "")
    Sys.env.or("EPISTEME_HOME", home ++ "/.local/share/episteme")

# True for the arguments of an ingest run, which takes the lock first
def Store.ingesting(xs: List<&1, String>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{_prog, rest}:
      match rest:
        case Nil{}:
          False{}
        case Con{cmd, _more}:
          String.eq(cmd, "ingest")

# remove the lock; a failure to is ignored, as the run is ending
def Store.unlock() -> IO(Unit):
  do IO<Unit>:
    home : String <- Store.home()
    +path : String = home ++ "/lock"
    _res : Result<&1, &1, U32 & String, U32 & (String & String)> <- Process.run("rmdir", ["--", path], "", 65536, 60000)
    return Unit{}

# remove the lock when this run holds it
def Store.release.if(held: Bool) -> IO(Unit):
  match held:
    case True{}:
      Store.unlock()
    case False{}:
      IO.pure(Unit, Unit{})

# remove the lock when this run is an ingest: an ingest holds it from its
# first step, so no other run removes it
def Store.release() -> IO(Unit):
  do IO<Unit>:
    xs : List<&1, String> <- IO.args()
    Store.release.if(Store.ingesting(xs))

# exit with code, first removing the lock when this run holds it
def Store.exit(code: U32) -> IO(Unit):
  do IO<Unit>:
    Store.release()
    IO.exit(code)

# stop with a message on stderr, first removing the lock when this run
# holds it
def Store.die(-A: Type, msg: String) -> IO(A):
  do IO<A>:
    Store.release()
    IO.die(A, 1, "episteme: " ++ msg)

# what a read got as Missing.read takes it, or stop
def Store.got.of(
  -A: Type,
  res: Result<&1, &1, U32 & String, Maybe<&1, A>>,
  path: String
) -> IO(Maybe<&1, A>):
  match res:
    case Done{got}:
      IO.pure(Maybe<&1, A>, got)
    case Fail{(code, why)}:
      Store.die(Maybe<&1, A>, Sys.err.os(code, why, path))

# what a read of the file or directory at path got, None when there is none
# there; stop when there is one that could not be read
# (laws/UnreadableIsNotMissing.bend)
def Store.got(-A: Type, res: Result<&1, &1, U32 & String, A>, path: String) -> IO(Maybe<&1, A>):
  Store.got.of(A, M.Missing.read(A, res), path)

# a file's text, None when there is no such file, or stop
def Store.may(+path: String) -> IO(Maybe<&1, String>):
  do IO<Maybe<&1, String>>:
    res : Result<&1, &1, U32 & String, String> <- Sys.file.read(path)
    Store.got(String, res, path)

# a file's text, "" when there is no such file, or stop
def Store.peek(path: String) -> IO(String):
  do IO<String>:
    got : Maybe<&1, String> <- Store.may(path)
    return Maybe.default(&1, String, got, "")

# nothing when ok, else stop with msg
def Store.exited(ok: Bool, msg: String) -> IO(Unit):
  match ok:
    case True{}:
      IO.pure(Unit, Unit{})
    case False{}:
      Store.die(Unit, msg)

# a command's result: nothing when it ran and exited 0, else stop
def Store.ran(
  res: Result<&1, &1, U32 & String, U32 & (String & String)>,
  what: String
) -> IO(Unit):
  match res:
    case Fail{(_code, why)}:
      Store.die(Unit, what ++ ": " ++ why)
    case Done{(code, (_out, err))}:
      Store.exited(U32.is_eq(code, 0), what ++ ": " ++ err)

# make a directory and its parents
def Store.mkdir(+path: String) -> IO(Unit):
  do IO<Unit>:
    res : Result<&1, &1, U32 & String, U32 & (String & String)> <- Process.run("mkdir", ["-p", path], "", 65536, 60000)
    Store.ran(res, "mkdir -p " ++ path)

# a save's result: nothing when it worked, else stop
def Store.saved(res: Result<&1, &1, U32 & String, Unit>, +path: String) -> IO(Unit):
  match res:
    case Fail{(code, why)}:
      Store.die(Unit, Sys.err.os(code, why, path))
    case Done{_u}:
      IO.pure(Unit, Unit{})

# save a file atomically, or stop
def Store.save(+path: String, text: String) -> IO(Unit):
  do IO<Unit>:
    res : Result<&1, &1, U32 & String, Unit> <- Sys.file.save(path, text)
    Store.saved(res, path)

# a save's result: nothing when it worked, else the directory made and the
# file saved again
def Store.save.again(
  res: Result<&1, &1, U32 & String, Unit>,
  +dir: String,
  name: String,
  text: String
) -> IO(Unit):
  match res:
    case Done{_u}:
      IO.pure(Unit, Unit{})
    case Fail{_err}:
      do IO<Unit>:
        Store.mkdir(dir)
        Store.save(dir ++ "/" ++ name, text)

# save a file atomically in a directory, which is made when it is not there
# yet: making it first each time would run a program for every file saved
def Store.save.in(+dir: String, +name: String, +text: String) -> IO(Unit):
  do IO<Unit>:
    res : Result<&1, &1, U32 & String, Unit> <- Sys.file.save(dir ++ "/" ++ name, text)
    Store.save.again(res, dir, name, text)

# what writing the file at path came to: nothing, or why it was not written
def Store.wrote(res: Result<&1, &1, U32 & String, Unit>, path: String) -> Result<&2, &2, String, Unit>:
  match res:
    case Fail{(code, why)}:
      Fail{Sys.err.os(code, why, path)}
    case Done{_u}:
      Done{Unit{}}

# write a file that nothing reads before this command names it, or say why
# not: no temporary file, no flush and no rename. A run's files lie in a directory
# the run alone made and are named only once all are written, so no reader
# sees one half written, and a run cut short leaves a directory nothing
# names; saved as the store's own files are, each cost a flush to the disk,
# a second and more of a question that writes thirty
def Store.put(+path: String, text: String) -> IO(Result<&2, &2, String, Unit>):
  do IO<Result<&2, &2, String, Unit>>:
    res : Result<&1, &1, U32 & String, Unit> <- Sys.file.write(path, text)
    return Store.wrote(res, path)

# the exit code of an ingest refused because another holds the lock:
# EX_TEMPFAIL, so a caller can tell it from a failure and try again
def Store.busy() -> U32:
  75

# the end of a run that could not make the lock: refused with exit 75, the
# lock named and left for its holder, when there is one; else what follows
def Store.taken(why: Maybe<&2, String>, path: String, next: String -> IO(Unit)) -> IO(Unit):
  match why:
    case None{}:
      do IO<Unit>:
        IO.print_err("episteme: " ++ path ++ " exists: another ingest is running; if none is, remove it by hand")
        IO.exit(Store.busy())
    case Some{why}:
      next(why)

# nothing when the lock was made; else whether another run has it is asked
# of the directory itself (laws/OnlyWhatIsThereIsTaken.bend)
def Store.locked(made: Result<&2, &2, String, Unit>, +path: String, next: String -> IO(Unit)) -> IO(Unit):
  match made:
    case Done{_u}:
      IO.pure(Unit, Unit{})
    case Fail{+why}:
      do IO<Unit>:
        there : Result<&1, &1, U32 & String, List<&2, String>> <- Sys.dir.list(path)
        Store.taken(M.Missing.taken(there, why), path, next)

# stop a run that has not taken the lock: unlike Store.die it removes none,
# which would be another ingest's
def Store.lock.none(why: String) -> IO(Unit):
  IO.die(Unit, 1, "episteme: " ++ why)

# make the lock at path, tried again while it could not be made and is not
# there, as when its holder ended between the two looks; after the last try
# stop with the reason
def Store.lock.go(tries: Nat, +path: String, why: String) -> IO(Unit):
  match tries:
    case 0n:
      Store.lock.none(why)
    case 1n+more:
      do IO<Unit>:
        res : Result<&1, &1, U32 & String, U32 & (String & String)> <- Process.run("mkdir", ["--", path], "", 65536, 60000)
        Store.locked(M.Missing.made(res), path, why => Store.lock.go(more, path, why))

# make the lock at path in a directory that was made, or stop
def Store.lock.in(home: Result<&2, &2, String, Unit>, path: String) -> IO(Unit):
  match home:
    case Done{_u}:
      Store.lock.go(3n, path, "")
    case Fail{why}:
      Store.lock.none(why)

# take the lock an ingest holds while it writes the log and the shards:
# <home>/lock, made with mkdir without -p, so it fails when the lock exists
def Store.lock() -> IO(Unit):
  do IO<Unit>:
    +home : String <- Store.home()
    res : Result<&1, &1, U32 & String, U32 & (String & String)> <- Process.run("mkdir", ["-p", home], "", 65536, 60000)
    Store.lock.in(M.Missing.made(res), home ++ "/lock")

# a field's value, or stop naming the field
def Store.need(-A: Data, got: Maybe<&2, A>, field: String) -> IO(A):
  match got:
    case None{}:
      Store.die(A, "config.json: \"" ++ field ++ "\" is missing or of the wrong kind")
    case Some{val}:
      IO.pure(A, val)

# a pool entry [url, slots], or None when it is not one
def Store.slot.of(two: Bool, url: Maybe<&2, String>, slots: Maybe<&2, U32>) -> Maybe<&2, Slot>:
  match two url slots:
    case True{} Some{u} Some{n}:
      Some{Slot{u, n}}
    case _ _ _:
      None{}

# a pool entry read from [url, slots], or None
def Store.slot(+js: Value.Json) -> Maybe<&2, Slot>:
  Store.slot.of(Bool.and(Json.is_arr(js), U32.is_eq(Json.len(js), 2)),
    Json.as_str(Json.at(js, 0)), Json.as_u32(Json.at(js, 1)))

# a slot ahead of more, or None when either is missing
def Store.slot.cons(got: Maybe<&2, Slot>, more: Maybe<&2, List<&2, Slot>>) -> Maybe<&2, List<&2, Slot>>:
  match got more:
    case Some{x} Some{xs}:
      Some{x <> xs}
    case _ _:
      None{}

# pool entries, in order, or None when one is not an entry
def Store.slots(js: List<&2, Value.Json>) -> Maybe<&2, List<&2, Slot>>:
  match js:
    case Nil{}:
      Some{[]}
    case Con{head, rest}:
      Store.slot.cons(Store.slot(head), Store.slots(rest))

# the pool read from its JSON array, or None when it is not one
def Store.pool.if(arr: Bool, js: Value.Json) -> Maybe<&2, List<&2, Slot>>:
  match arr:
    case True{}:
      Store.slots(Json.items(js))
    case False{}:
      None{}

# the pool, or None when it is not an array of entries
def Store.pool(+js: Value.Json) -> Maybe<&2, List<&2, Slot>>:
  Store.pool.if(Json.is_arr(js), js)

# a refusal entry [selector, message], or None when it is not one
def Store.refusal.of(two: Bool, text: Maybe<&2, String>, why: Maybe<&2, String>) -> Maybe<&2, F.Refusal>:
  match two text why:
    case True{} Some{t} Some{w}:
      Some{F.Filter.refusal(t, w)}
    case _ _ _:
      None{}

# a refusal read from [selector, message], or None
def Store.refusal(+js: Value.Json) -> Maybe<&2, F.Refusal>:
  Store.refusal.of(Bool.and(Json.is_arr(js), U32.is_eq(Json.len(js), 2)),
    Json.as_str(Json.at(js, 0)), Json.as_str(Json.at(js, 1)))

# a refusal ahead of more, or None when either is missing
def Store.refusal.cons(
  got: Maybe<&2, F.Refusal>,
  more: Maybe<&2, List<&2, F.Refusal>>
) -> Maybe<&2, List<&2, F.Refusal>>:
  match got more:
    case Some{x} Some{xs}:
      Some{x <> xs}
    case _ _:
      None{}

# refusal entries, in order, or None when one is not an entry
def Store.refusals.of(js: List<&2, Value.Json>) -> Maybe<&2, List<&2, F.Refusal>>:
  match js:
    case Nil{}:
      Some{[]}
    case Con{head, rest}:
      Store.refusal.cons(Store.refusal(head), Store.refusals.of(rest))

# the entries of a "refuse" value when it is an array of them, else None
def Store.refusals.arr(arr: Bool, +val: Value.Json) -> Maybe<&2, List<&2, F.Refusal>>:
  match arr:
    case True{}:
      Store.refusals.of(Json.items(val))
    case False{}:
      None{}

# the refusals of config.json's "refuse": none when it is missing, else the
# entries when it is an array of them, else None
def Store.refusals.field(has: Bool, +js: Value.Json) -> Maybe<&2, List<&2, F.Refusal>>:
  match has:
    case False{}:
      Some{[]}
    case True{}:
      Store.refusals.arr(Json.is_arr(Json.get(js, "refuse")), Json.get(js, "refuse"))

# the refusals of a parsed config.json, or stop when "refuse" is of the
# wrong kind; none when config.json is no JSON object (Store.config says so)
def Store.refusals.parsed(got: Maybe<&2, Value.Json>) -> IO(List<&2, F.Refusal>):
  match got:
    case None{}:
      IO.pure(List<&2, F.Refusal>, [])
    case Some{+js}:
      Store.need(List<&2, F.Refusal>, Store.refusals.field(Json.has(js, "refuse"), js), "refuse")

# the refusals of config.json's text: none when there is no such file
def Store.refusals.read(got: Maybe<&1, String>) -> IO(List<&2, F.Refusal>):
  match got:
    case None{}:
      IO.pure(List<&2, F.Refusal>, [])
    case Some{text}:
      Store.refusals.parsed(Json.parse(text))

# the refusals a filter is checked against: config.json's "refuse", each
# [selector, message]; none when config.json or the field is missing
def Store.refusals() -> IO(List<&2, F.Refusal>):
  do IO<List<&2, F.Refusal>>:
    home : String <- Store.home()
    got : Maybe<&1, String> <- Store.may(home ++ "/config.json")
    Store.refusals.read(got)

# the settings read from a parsed config.json, or stop naming the first
# field that is missing or of the wrong kind
def Store.config.of(+js: Value.Json) -> IO(Config):
  do IO<Config>:
    tokens : U32 <- Store.need(U32, Json.as_u32(Json.get(js, "shard_tokens")), "shard_tokens")
    per : U32 <- Store.need(U32, Json.as_u32(Json.get(js, "chars_per_token")), "chars_per_token")
    pool : List<&2, Slot> <- Store.need(List<&2, Slot>, Store.pool(Json.get(js, "pool")), "pool")
    budget : U32 <- Store.need(U32, Json.as_u32(Json.get(js, "budget_tokens")), "budget_tokens")
    return Config{tokens, per, pool, budget, Json.as_u32(Json.get(js, "depth_tokens"))}

# the settings from config.json's text, or stop
def Store.config.parsed(got: Maybe<&2, Value.Json>) -> IO(Config):
  match got:
    case None{}:
      Store.die(Config, "config.json is not JSON")
    case Some{js}:
      Store.config.of(js)

# the config.json written on the first run
def Store.config.default() -> String:
  "{\"shard_tokens\": 16384, \"chars_per_token\": 255, \"pool\": [[\"http://127.0.0.1:18111\", 4]], \"budget_tokens\": 4000}\n"

# the settings from config.json's text; a missing one is written with the
# defaults first
def Store.config.read(got: Maybe<&1, String>, +home: String) -> IO(Config):
  match got:
    case Some{text}:
      Store.config.parsed(Json.parse(text))
    case None{}:
      do IO<Config>:
        Store.mkdir(home)
        Store.save(home ++ "/config.json", Store.config.default())
        Store.config.parsed(Json.parse(Store.config.default()))

# the settings in config.json, written with the defaults on the first run
def Store.config() -> IO(Config):
  do IO<Config>:
    +home : String <- Store.home()
    got : Maybe<&1, String> <- Store.may(home ++ "/config.json")
    Store.config.read(got, home)

# a path under the data directory
def Store.path(rel: String) -> IO(String):
  do IO<String>:
    home : String <- Store.home()
    return home ++ "/" ++ rel

# a number zero-padded to 8 digits
def Store.pad(num: U32) -> String:
  +digits = U32.show(num)
  String.repeat("0", Nat.sub(8n, String.length(digits))) ++ digits

# the shard size when it is big enough and did not overflow, else stop
def Store.cap.if(fits: Bool, big: Bool, +cap: U32) -> IO(U32):
  match fits big:
    case False{} _:
      Store.die(U32, "shard_tokens * chars_per_token overflows 32 bits")
    case True{} True{}:
      IO.pure(U32, cap)
    case True{} False{}:
      Store.die(U32, "the shard size " ++ U32.show(cap)
        ++ " is under 2 * PARA_MAX; raise shard_tokens or chars_per_token")

# True when tokens * per does not overflow 32 bits
def Store.cap.fits(+tokens: U32, +per: U32) -> Bool:
  Bool.or(U32.is_eq(tokens, 0), U32.is_eq(U32.div(U32.mul(tokens, per), tokens), per))

# the shard size in characters, shard_tokens * chars_per_token / 100, or
# stop when that overflows or is under 2 * PARA_MAX
def Store.cap(cfg: Config) -> IO(U32):
  match cfg:
    case Config{+tokens, +per, _pool, _budget, _depth}:
      +cap = U32.div(U32.mul(tokens, per), 100)
      Store.cap.if(Store.cap.fits(tokens, per),
        U32.is_ge(cap, U32.mul(2, P.Para.max())), cap)

# a directory's names, none when there is no such directory, or stop
def Store.names(+path: String) -> IO(List<&2, String>):
  do IO<List<&2, String>>:
    res : Result<&1, &1, U32 & String, List<&2, String>> <- Sys.dir.list(path)
    got : Maybe<&1, List<&2, String>> <- Store.got(List<&2, String>, res, path)
    return Maybe.default(&1, List<&2, String>, got, [])

# records as JSON lines, each ending in a line feed
def Store.lines(recs: List<&2, R.Record>) -> String:
  match recs:
    case Nil{}:
      ""
    case Con{rec, rest}:
      R.Record.to_line(rec) ++ "\n" ++ Store.lines(rest)

# the file of the log batch numbered num
def Store.batch.path(num: U32) -> IO(String):
  Store.path("log/" ++ Store.pad(num) ++ ".jsonl")

# whether an open found the file: not when there is none; stop when there is
# one that cannot be opened
def Store.there.of(res: Result<&1, &1, U32 & String, File>, +path: String) -> IO(Bool):
  match res:
    case Done{file}:
      do IO<Bool>:
        File.close(file)
        return True{}
    case Fail{(+code, +why)}:
      Bool.pick(IO(Bool), U32.is_eq(code, 2), IO.pure(Bool, False{}),
        Store.die(Bool, Sys.err.os(code, why, path)))

# whether there is a log batch numbered num
def Store.there(num: U32) -> IO(Bool):
  do IO<Bool>:
    +path : String <- Store.batch.path(num)
    res : Result<&1, &1, U32 & String, File> <- File.open(path, "r")
    Store.there.of(res, path)

# done when there is no batch numbered num, else what follows
def Store.left.if(there: Bool, +done: U32, next: Unit -> IO(U32)) -> IO(U32):
  match there:
    case False{}:
      IO.pure(U32, done)
    case True{}:
      next(Unit{})

# how many batches there are from the one numbered num on, done of them
# counted already, at most fuel more
def Store.left.go(fuel: Nat, +num: U32, +done: U32) -> IO(U32):
  match fuel:
    case 0n:
      IO.pure(U32, done)
    case 1n+more:
      do IO<U32>:
        there : Bool <- Store.there(num)
        Store.left.if(there, done, _u => Store.left.go(more, U32.inc(num), U32.inc(done)))

# how many log batches there are above the one numbered mark: batches are
# numbered one after the other, so they are looked for by their numbers, and
# the log, which holds a file for every batch ever written, is not listed
def Store.left(mark: U32) -> IO(U32):
  Store.left.go(100000000n, U32.inc(mark), 0)

# stop when the file at path is there, else nothing
def Store.fresh(there: Bool, path: String) -> IO(Unit):
  match there:
    case False{}:
      IO.pure(Unit, Unit{})
    case True{}:
      Store.die(Unit, "refusing to overwrite " ++ path)

# a batch's header line: its connector and that connector's cursor
def Store.header(conn: String, cursor: String) -> String:
  Json.print(Json.obj([("conn", Json.str(conn)), ("cursor", Json.str(cursor))])) ++ "\n"

# append records to the log as the batch numbered num, with conn's cursor
# after them in its header. It never overwrites a batch
def Store.append(+num: U32, conn: String, cursor: String, +recs: List<&2, R.Record>) -> IO(Unit):
  do IO<Unit>:
    there : Bool <- Store.there(num)
    path : String <- Store.batch.path(num)
    Store.fresh(there, path)
    +dir : String <- Store.path("log")
    Store.save.in(dir, Store.pad(num) ++ ".jsonl", Store.header(conn, cursor) ++ Store.lines(recs))

# a read's text, or stop
def Store.text(res: Result<&1, &1, U32 & String, String>, +path: String) -> IO(String):
  match res:
    case Fail{(code, why)}:
      Store.die(String, Sys.err.os(code, why, path))
    case Done{text}:
      IO.pure(String, text)

# a file's text, or stop
def Store.read(+path: String) -> IO(String):
  do IO<String>:
    res : Result<&1, &1, U32 & String, String> <- Sys.file.read(path)
    Store.text(res, path)

# the pieces an input may come in: 64 GB of 64 KiB each
def Store.input.fuel() -> Nat:
  1048576n

# one piece: the next is read when it holds bytes, else the text is whole
def Store.input.piece(
  bytes: List<&2, U32>,
  file: File,
  st: U.Utf8,
  next: File -> U.Utf8 -> IO(Result<&1, &1, U32 & String, String>)
) -> IO(Result<&1, &1, U32 & String, String>):
  match bytes:
    case Nil{}:
      do IO<Result<&1, &1, U32 & String, String>>:
        File.close(file)
        return Done{U.Utf8.text(st)}
    case Con{byte, rest}:
      next(file)(U.Utf8.feed(byte <> rest, st))

# one read of the input: its piece, or the failure and the input closed
def Store.input.got(
  pair: File & Result<&1, &1, U32 & String, List<&2, U32>>,
  st: U.Utf8,
  next: File -> U.Utf8 -> IO(Result<&1, &1, U32 & String, String>)
) -> IO(Result<&1, &1, U32 & String, String>):
  match pair:
    case (file, res):
      match res:
        case Fail{err}:
          do IO<Result<&1, &1, U32 & String, String>>:
            File.close(file)
            return Fail{err}
        case Done{bytes}:
          Store.input.piece(bytes, file, st, next)

# the input's pieces one after another until an empty one, and their text
# (laws/InputBytesDecodeAsOneText.bend)
def Store.input.go(fuel: Nat, file: File, st: U.Utf8) -> IO(Result<&1, &1, U32 & String, String>):
  match fuel:
    case 0n:
      do IO<Result<&1, &1, U32 & String, String>>:
        File.close(file)
        return Fail{(27, "the input did not end")}
    case 1n+rest:
      do IO<Result<&1, &1, U32 & String, String>>:
        pair : File & Result<&1, &1, U32 & String, List<&2, U32>> <- File.read_bytes(file, 65536)
        Store.input.got(pair, st, open => now => Store.input.go(rest, open, now))

# the text of an opened input, or the failed open
def Store.input.open(res: Result<&1, &1, U32 & String, File>) -> IO(Result<&1, &1, U32 & String, String>):
  match res:
    case Fail{err}:
      IO.pure(Result<&1, &1, U32 & String, String>, Fail{err})
    case Done{file}:
      Store.input.go(Store.input.fuel(), file, U.Utf8.none())

# the text of a file or pipe, or stop. Not by `file.read`, which takes a pipe
# in pieces too and decodes each by itself: a character that lay across two
# was two or more U+FFFD
def Store.input(+path: String) -> IO(String):
  do IO<String>:
    file : Result<&1, &1, U32 & String, File> <- File.open(path, "r")
    res : Result<&1, &1, U32 & String, String> <- Store.input.open(file)
    Store.text(res, path)

# a record ahead of more, or None when either is missing
def Store.cons(
  got: Maybe<&2, R.Record>,
  more: Maybe<&2, List<&2, R.Record>>
) -> Maybe<&2, List<&2, R.Record>>:
  match got more:
    case Some{rec} Some{recs}:
      Some{rec <> recs}
    case _ _:
      None{}

# the records of a batch's lines, an empty line skipped, or None when a
# line is no record
def Store.parsed(lines: List<&2, String>) -> Maybe<&2, List<&2, R.Record>>:
  match lines:
    case Nil{}:
      Some{[]}
    case Con{SNil{}, rest}:
      Store.parsed(rest)
    case Con{SCon{head, tail}, rest}:
      Store.cons(R.Record.of_line(SCon{head, tail}), Store.parsed(rest))

# a log batch: the connector that wrote it, its cursor, its records
type Batch is Data:  # noqa: L001 IO shell type: no law can import this module (foreign effects)
  Batch{conn: String, cursor: String, recs: List<&2, R.Record>}

# a batch of its header fields, or None when one is missing
def Store.batch.fields(
  conn: Maybe<&2, String>,
  cursor: Maybe<&2, String>,
  recs: List<&2, R.Record>
) -> Maybe<&2, Batch>:
  match conn cursor:
    case Some{cn} Some{cr}:
      Some{Batch{cn, cr, recs}}
    case _ _:
      None{}

# a batch of a parsed header and the records of its other lines, or None
def Store.batch.of(head: Maybe<&2, Value.Json>, recs: Maybe<&2, List<&2, R.Record>>) -> Maybe<&2, Batch>:
  match head recs:
    case Some{+js} Some{rs}:
      Store.batch.fields(Json.as_str(Json.get(js, "conn")), Json.as_str(Json.get(js, "cursor")), rs)
    case _ _:
      None{}

# a batch read from its lines, or None when it is not one
def Store.batch.lines(lines: List<&2, String>) -> Maybe<&2, Batch>:
  match lines:
    case Nil{}:
      None{}
    case Con{head, rest}:
      Store.batch.of(Json.parse(head), Store.parsed(rest))

# a batch, or stop when its file is not one
def Store.batch.read(got: Maybe<&2, Batch>, +file: String) -> IO(Batch):
  match got:
    case None{}:
      Store.die(Batch, file ++ " is no log batch")
    case Some{b}:
      IO.pure(Batch, b)

# a batch's records
def Store.batch.recs(batch: Batch) -> List<&2, R.Record>:
  match batch:
    case Batch{_conn, _cursor, recs}:
      recs

# the batch in a file of the log
def Store.batch.file(+file: String) -> IO(Batch):
  do IO<Batch>:
    text : String <- Store.read(file)
    Store.batch.read(Store.batch.lines(String.lines(text)), file)

# a log batch's number and records
type Numbered is Data:  # noqa: L001 IO shell type: no law can import this module (foreign effects)
  Numbered{num: U32, recs: List<&2, R.Record>}

# the directory of the shards of one size
def Store.dir(chars: U32) -> IO(String):
  Store.path("shards/" ++ U32.show(chars))

# where a swap of one source's shards of one size writes them first:
# repack/<chars>/<Shard.dir(source)> under the data directory, outside
# shards/, so no read sees a half-written directory
def Store.swap(chars: U32, src: String) -> IO(String):
  Store.path("repack/" ++ U32.show(chars) ++ "/" ++ S.Shard.dir(src))

# the directory of one source's shards of one size
def Store.src(chars: U32, src: String) -> IO(String):
  do IO<String>:
    dir : String <- Store.dir(chars)
    return dir ++ "/" ++ S.Shard.dir(src)

# whether a source has shards of a size: the `sizes` its last batch left
def Store.packed(chars: U32, src: String) -> IO(Bool):
  do IO<Bool>:
    dir : String <- Store.src(chars, src)
    +path : String = dir ++ "/sizes"
    res : Result<&1, &1, U32 & String, File> <- File.open(path, "r")
    Store.there.of(res, path)

# the "covered" of a parsed covered.json, or 0
def Store.mark.json(got: Maybe<&2, Value.Json>) -> U32:
  match got:
    case None{}:
      0
    case Some{js}:
      Maybe.default(&2, U32, Json.as_u32(Json.get(js, "covered")), 0)

# the batch covered.json's text names, or 0 when there is none
def Store.mark.of(got: Maybe<&1, String>) -> U32:
  match got:
    case None{}:
      0
    case Some{text}:
      Store.mark.json(Json.parse(text))

# the last log batch every source of one size is caught up with, 0 when
# covered.json is missing
def Store.mark(chars: U32) -> IO(U32):
  do IO<U32>:
    dir : String <- Store.dir(chars)
    got : Maybe<&1, String> <- Store.may(dir ++ "/covered.json")
    return Store.mark.of(got)

# what a read of the shards of one size does: goes on, knowing how many
# batches of the log are not packed into them yet, or is refused with why
# (Packed.ready). Reads never write the shards
def Store.ready(+chars: U32) -> IO(Result<&2, &2, String, U32>):
  do IO<Result<&2, &2, String, U32>>:
    +mark : U32 <- Store.mark(chars)
    left : U32 <- Store.left(mark)
    return K.Packed.ready(chars, mark, left)

# record that every source of one size is caught up with log batch num
def Store.mark.put(chars: U32, num: U32) -> IO(Unit):
  do IO<Unit>:
    +dir : String <- Store.dir(chars)
    Store.save.in(dir, "covered.json", Json.print(Json.obj([("covered", Json.num(U32.show(num)))])) ++ "\n")

# a parsed shard, or stop
def Store.shard.of(got: Maybe<&2, S.Shard>, +path: String) -> IO(S.Shard):
  match got:
    case None{}:
      Store.die(S.Shard, path ++ " is no shard")
    case Some{sh}:
      IO.pure(S.Shard, sh)

# a shard read from its file, or stop
def Store.shard(+path: String) -> IO(S.Shard):
  do IO<S.Shard>:
    text : String <- Store.read(path)
    Store.shard.of(S.Shard.of_json(text), path)

# a tail and the last log batch packed into its shard size
type Tail is Data:  # noqa: L001 IO shell type: no law can import this module (foreign effects)
  Tail{shard: S.Shard, covered: U32}

# a tail of its parsed parts, or None
def Store.tail.of(shard: Maybe<&2, S.Shard>, covered: Maybe<&2, U32>) -> Maybe<&2, Tail>:
  match shard covered:
    case Some{sh} Some{c}:
      Some{Tail{sh, c}}
    case _ _:
      None{}

# a tail read from tail.json's parsed text, or None
def Store.tail.json(got: Maybe<&2, Value.Json>) -> Maybe<&2, Tail>:
  match got:
    case None{}:
      None{}
    case Some{+js}:
      Store.tail.of(S.Shard.of_value(Json.get(js, "shard")), Json.as_u32(Json.get(js, "covered")))

# a tail, or stop when tail.json is not one
def Store.tail.need(got: Maybe<&2, Tail>, +path: String) -> IO(Tail):
  match got:
    case None{}:
      Store.die(Tail, path ++ " is no tail")
    case Some{t}:
      IO.pure(Tail, t)

# stop when a source directory without a tail.json holds a sizes file: that
# is written after the tail, so its tail is lost, and packing on from an
# empty one would drop records and write over frozen shard 1. A directory
# without either is one whose first shards were not all written yet
def Store.lost(sized: Bool, dir: String) -> IO(Unit):
  match sized:
    case False{}:
      IO.pure(Unit, Unit{})
    case True{}:
      Store.die(Unit, dir ++ " has no tail.json; run episteme ingest --reshard")

# whether a file is among a directory's names
def Store.has(+name: String, names: List<&2, String>) -> Bool:
  match names:
    case Nil{}:
      False{}
    case Con{one, rest}:
      Bool.or(String.eq(one, name), Store.has(name, rest))

# remove a directory and everything under it
def Store.remove(+path: String) -> IO(Unit):
  do IO<Unit>:
    res : Result<&1, &1, U32 & String, U32 & (String & String)> <- Process.run("rm", ["-rf", path], "", 65536, 600000)
    Store.ran(res, "rm -rf " ++ path)

# --- where an id's records are ---

# the directory of the notes
def Store.ids() -> IO(String):
  Store.path("ids")

# the last batch noted and the notes that are on no shelf, none when they
# were never written
def Store.ids.index() -> IO(I.Index):
  do IO<I.Index>:
    dir : String <- Store.ids()
    text : String <- Store.peek(dir ++ "/noted")
    return I.Ids.index(text)

# an opened file, or stop
def Store.opened(res: Result<&1, &1, U32 & String, File>, +path: String) -> IO(File):
  match res:
    case Fail{(code, why)}:
      Store.die(File, Sys.err.os(code, why, path))
    case Done{file}:
      IO.pure(File, file)

# a log batch's file, opened, or stop
def Store.batch.open(num: U32) -> IO(File):
  do IO<File>:
    +path : String <- Store.batch.path(num)
    res : Result<&1, &1, U32 & String, File> <- File.open(path, "r")
    Store.opened(res, path)

# a read of a file's next line: what follows is done with it, and at the
# file's end it is closed and done given
def Store.line(
  -A: Type,
  pair: File & Result<&1, &1, U32 & String, String>,
  done: A,
  next: File -> String -> IO(A)
) -> IO(A):
  match pair:
    case (file, res):
      match res:
        case Fail{(code, why)}:
          Store.die(A, Sys.err.os(code, why, "a log batch"))
        case Done{SNil{}}:
          do IO<A>:
            File.close(file)
            return done
        case Done{SCon{chr, rest}}:
          next(file)(SCon{chr, rest})

# the lines a batch's file may have
def Store.line.fuel() -> Nat:
  4294967295n

# the lines of batch num from an open file on, one in memory at a time, noted
def Store.noted.go(fuel: Nat, file: File, +num: U32, +st: I.Noted) -> IO(I.Noted):
  match fuel:
    case 0n:
      Store.die(I.Noted, "a log batch has too many lines")
    case 1n+more:
      do IO<I.Noted>:
        pair : File & Result<&1, &1, U32 & String, String> <- File.read_line(file, 4294967295)
        Store.line(I.Noted, pair, st, open => line => Store.noted.go(more, open, num, I.Ids.noted(line, num, st)))

# the lines of batch num noted, ahead of the notes there are
def Store.noted(+num: U32, st: I.Noted) -> IO(I.Noted):
  do IO<I.Noted>:
    file : File <- Store.batch.open(num)
    Store.noted.go(Store.line.fuel(), file, num, I.Ids.on(st))

# what a shelf holds, nothing when there are no notes on the shelves yet: a
# file there is left of notes that were given up
def Store.shelf(shelved: Bool, path: String) -> IO(String):
  match shelved:
    case True{}:
      Store.peek(path)
    case False{}:
      IO.pure(String, I.Ids.end())

# notes put on their shelves ahead of what those hold, the last count shelves
def Store.shelves.put(count: Nat, +shelved: Bool, +dir: String, +notes: List<&2, I.Note>) -> IO(Unit):
  match count:
    case 0n:
      IO.pure(Unit, Unit{})
    case 1n+rest:
      +on = rest
      +shelf = U32.from_nat(on)
      do IO<Unit>:
        old : String <- Store.shelf(shelved, dir ++ "/" ++ U32.show(shelf))
        Store.save.in(dir, U32.show(shelf), I.Ids.text(I.Ids.mine(shelf, notes), old))
        Store.shelves.put(on, shelved, dir, notes)

# the notes of the batches up to num: when there are most or more they are
# put on the shelves, and then, last, `ids/noted` says so, and what follows
# goes on without them; else it goes on with them
def Store.ids.put(
  full: Bool,
  +shelved: Bool,
  +num: U32,
  st: I.Noted,
  next: Bool -> I.Noted -> IO(Unit)
) -> IO(Unit):
  match full:
    case False{}:
      next(shelved)(st)
    case True{}:
      match st:
        case I.Noted{_off, _count, notes}:
          do IO<Unit>:
            +dir : String <- Store.ids()
            Store.shelves.put(I.Ids.shelves(), shelved, dir, notes)
            Store.save.in(dir, "noted", I.Ids.index.text(I.Index{num, True{}, []}))
            next(True{})(I.Ids.none())

# the notes of the batches up to num that are on no shelf, written when there
# are any
def Store.ids.rest(shelved: Bool, num: U32, st: I.Noted) -> IO(Unit):
  match st:
    case I.Noted{_off, _count, Nil{}}:
      IO.pure(Unit, Unit{})
    case I.Noted{_off, _count, Con{note, more}}:
      do IO<Unit>:
        dir : String <- Store.ids()
        Store.save.in(dir, "noted", I.Ids.index.text(I.Index{num, shelved, note <> more}))

# left batches noted from the one numbered num on, one line of one batch in
# memory at a time, and the notes written: on the shelves when there are
# 200,000, and at the end when there are 8,000, so that `show` reads few
# that are on none
def Store.ids.go(left: Nat, +num: U32, shelved: Bool, +st: I.Noted) -> IO(Unit):
  match left:
    case 0n:
      +last = U32.sub(num, 1)
      Store.ids.put(I.Ids.full(st, 8000), shelved, last, st, on => kept => Store.ids.rest(on, last, kept))
    case 1n+rest:
      +less = rest
      do IO<Unit>:
        +all : I.Noted <- Store.noted(num, st)
        Store.ids.put(I.Ids.full(all, 200000), shelved, num, all,
          on => kept => Store.ids.go(less, U32.inc(num), on, kept))

# the batches from the one numbered num up to top noted, when there are any,
# said on stderr first when say
def Store.ids.from(more: Bool, say: Bool, +num: U32, +top: U32, shelved: Bool, notes: List<&2, I.Note>) -> IO(Unit):
  match more:
    case False{}:
      IO.pure(Unit, Unit{})
    case True{}:
      do IO<Unit>:
        Bool.pick(IO(Unit), say,
          IO.print_err("episteme: noting the ids of log batches " ++ U32.show(num) ++ " to " ++ U32.show(top)),
          IO.pure(Unit, Unit{}))
        Store.ids.go(U32.to_nat(U32.sub(U32.inc(top), num)), num, shelved, I.Ids.kept_on(notes))

# the log's batches up to top that an index has not noted yet noted
def Store.ids.catch.on(ix: I.Index, +top: U32, say: Bool) -> IO(Unit):
  match ix:
    case I.Index{+covered, shelved, notes}:
      Store.ids.from(U32.is_gt(top, covered), say, U32.inc(covered), top, shelved, notes)

# note the log's batches up to top that are not noted yet
def Store.ids.catch(+top: U32, say: Bool) -> IO(Unit):
  do IO<Unit>:
    ix : I.Index <- Store.ids.index()
    Store.ids.catch.on(I.Ids.within(top, ix), top, say)

# the notes given up: until the next ingest writes them again an id is
# looked for in the log. What is on the shelves is then left of these, and
# written over
def Store.ids.remove() -> IO(Unit):
  do IO<Unit>:
    dir : String <- Store.ids()
    Store.remove(dir ++ "/noted")

# the last bytes read of a file, or stop
def Store.end.got(pair: File & Result<&1, &1, U32 & String, List<&2, U32>>, path: String) -> IO(String):
  match pair:
    case (file, res):
      do IO<String>:
        File.close(file)
        got : Maybe<&1, List<&2, U32>> <- Store.got(List<&2, U32>, res, path)
        return I.Ids.chars(Maybe.default(&1, List<&2, U32>, got, []))

# the last characters of a file of a size, as many as `Ids.end` has
def Store.end.sized(pair: File & Result<&1, &1, U32 & String, U32>, +path: String) -> IO(String):
  match pair:
    case (file, res):
      +size = U32.from_nat(String.length(I.Ids.end()))
      do IO<String>:
        whole : Maybe<&1, U32> <- Store.got(U32, res, path)
        got : File & Result<&1, &1, U32 & String, List<&2, U32>> <- File.read_at(file,
          U32.sub(Maybe.default(&1, U32, whole, 0), size), size)
        Store.end.got(got, path)

# what an opened file ends with, "" when there is none
def Store.end.opened(got: Maybe<&1, File>, +path: String) -> IO(String):
  match got:
    case None{}:
      IO.pure(String, "")
    case Some{file}:
      do IO<String>:
        sized : File & Result<&1, &1, U32 & String, U32> <- File.size(file)
        Store.end.sized(sized, path)

# what the file at path ends with, "" when there is none, or stop
def Store.end(+path: String) -> IO(String):
  do IO<String>:
    res : Result<&1, &1, U32 & String, File> <- File.open(path, "r")
    got : Maybe<&1, File> <- Store.got(File, res, path)
    Store.end.opened(got, path)

# what each of the last count shelves ends with
def Store.ends(count: Nat, +dir: String) -> IO(List<&2, String>):
  match count:
    case 0n:
      IO.pure(List<&2, String>, [])
    case 1n+rest:
      +on = rest
      do IO<List<&2, String>>:
        end : String <- Store.end(dir ++ "/" ++ U32.show(U32.from_nat(on)))
        more : List<&2, String> <- Store.ends(on, dir)
        return end <> more

# the notes given up when a shelf is lost, said on stderr
def Store.ids.mend.if(lost: Bool) -> IO(Unit):
  match lost:
    case False{}:
      IO.pure(Unit, Unit{})
    case True{}:
      do IO<Unit>:
        IO.print_err("episteme: a file under ids/ is lost or cut short, all of them are written again")
        Store.ids.remove()

# the shelves looked at when an index says there are notes on them
def Store.ids.mend.on(ix: I.Index) -> IO(Unit):
  match ix:
    case I.Index{_covered, False{}, _notes}:
      IO.pure(Unit, Unit{})
    case I.Index{_covered, True{}, _notes}:
      do IO<Unit>:
        dir : String <- Store.ids()
        ends : List<&2, String> <- Store.ends(I.Ids.shelves(), dir)
        Store.ids.mend.if(I.Ids.lost(ends))

# the notes given up when one of their shelves is lost, so that noting the
# log goes on from its first batch (laws/LostNotesAreWrittenAgain.bend)
def Store.ids.mend() -> IO(Unit):
  do IO<Unit>:
    ix : I.Index <- Store.ids.index()
    Store.ids.mend.on(ix)

# the last record with the id among a batch's lines from an open file on,
# one line in memory at a time, lead what a line with the id opens with
def Store.seen.go(
  fuel: Nat,
  file: File,
  +id: String,
  +lead: String,
  +kept: Maybe<&2, R.Record>
) -> IO(Maybe<&2, R.Record>):
  match fuel:
    case 0n:
      Store.die(Maybe<&2, R.Record>, "a log batch has too many lines")
    case 1n+more:
      do IO<Maybe<&2, R.Record>>:
        pair : File & Result<&1, &1, U32 & String, String> <- File.read_line(file, 4294967295)
        Store.line(Maybe<&2, R.Record>, pair, kept,
          open => line => Store.seen.go(more, open, id, lead, I.Ids.kept(id, I.Ids.of_line(line, lead), kept)))

# the last record with the id in batch num, or none
def Store.seen(+id: String, num: U32) -> IO(Maybe<&2, R.Record>):
  do IO<Maybe<&2, R.Record>>:
    file : File <- Store.batch.open(num)
    Store.seen.go(Store.line.fuel(), file, id, I.Ids.lead(id), None{})

# the line read when its end was in the bytes, else what follows
def Store.at.line(
  got: Maybe<&2, List<&2, U32>>,
  file: File,
  next: File -> IO(Maybe<&2, R.Record>)
) -> IO(Maybe<&2, R.Record>):
  match got:
    case None{}:
      next(file)
    case Some{line}:
      do IO<Maybe<&2, R.Record>>:
        File.close(file)
        return R.Record.of_line(U.Utf8.text(U.Utf8.feed(line, U.Utf8.none())))

# a read at a place: the record of its line, none when it failed
def Store.at.got(
  pair: File & Result<&1, &1, U32 & String, List<&2, U32>>,
  next: File -> IO(Maybe<&2, R.Record>)
) -> IO(Maybe<&2, R.Record>):
  match pair:
    case (file, res):
      match res:
        case Fail{_err}:
          do IO<Maybe<&2, R.Record>>:
            File.close(file)
            return None{}
        case Done{bytes}:
          Store.at.line(I.Ids.cut(bytes), file, next)

# the record whose line begins at byte off of an open file, read in max bytes
# or, when the line is longer, in sixteen times as many, tries times at most;
# none when no line ends there
def Store.at.go(tries: Nat, file: File, +off: U32, +max: U32) -> IO(Maybe<&2, R.Record>):
  match tries:
    case 0n:
      do IO<Maybe<&2, R.Record>>:
        File.close(file)
        return None{}
    case 1n+more:
      do IO<Maybe<&2, R.Record>>:
        pair : File & Result<&1, &1, U32 & String, List<&2, U32>> <- File.read_at(file, off, max)
        Store.at.got(pair, open => Store.at.go(more, open, off, U32.mul(max, 16)))

# the record whose line begins at byte off of batch num, or none
def Store.at(num: U32, off: U32) -> IO(Maybe<&2, R.Record>):
  do IO<Maybe<&2, R.Record>>:
    file : File <- Store.batch.open(num)
    Store.at.go(5n, file, off, 4096)

# got, else what follows
def Store.asked.or(got: Maybe<&2, R.Record>, next: Unit -> IO(Maybe<&2, R.Record>)) -> IO(Maybe<&2, R.Record>):
  match got:
    case Some{rec}:
      IO.pure(Maybe<&2, R.Record>, Some{rec})
    case None{}:
      next(Unit{})

# the last record with the id in batch num, by what is asked of it: a line
# that turns out to be another id's has the batch read whole
def Store.asked(ask: I.Ask, +id: String, +num: U32) -> IO(Maybe<&2, R.Record>):
  match ask:
    case I.Skip{}:
      IO.pure(Maybe<&2, R.Record>, None{})
    case I.Whole{}:
      Store.seen(id, num)
    case I.At{off}:
      do IO<Maybe<&2, R.Record>>:
        got : Maybe<&2, R.Record> <- Store.at(num, off)
        Store.asked.or(I.Ids.kept(id, got, None{}), _u => Store.seen(id, num))

# the last record with the id in the batches asked, a removal too, or none
def Store.last(asks: List<&2, I.Asked>, +id: String) -> IO(Maybe<&2, R.Record>):
  match asks:
    case Nil{}:
      IO.pure(Maybe<&2, R.Record>, None{})
    case Con{I.Asked{num, ask}, rest}:
      do IO<Maybe<&2, R.Record>>:
        got : Maybe<&2, R.Record> <- Store.asked(ask, id, num)
        Store.asked.or(got, _u => Store.last(rest, id))

# the records with the id among a batch's lines from an open file on, the last
# first, one line in memory at a time, lead what a line with the id opens with
def Store.versions.go(
  fuel: Nat,
  file: File,
  +id: String,
  +lead: String,
  +kept: List<&2, R.Record>
) -> IO(List<&2, R.Record>):
  match fuel:
    case 0n:
      Store.die(List<&2, R.Record>, "a log batch has too many lines")
    case 1n+more:
      do IO<List<&2, R.Record>>:
        pair : File & Result<&1, &1, U32 & String, String> <- File.read_line(file, 4294967295)
        Store.line(List<&2, R.Record>, pair, kept,
          open => line => Store.versions.go(more, open, id, lead, I.Ids.more(id, I.Ids.of_line(line, lead), kept)))

# all the records with the id in the batches asked, removals too, in log
# order: each batch is read whole
def Store.versions(asks: List<&2, I.Asked>, +id: String) -> IO(List<&2, R.Record>):
  match asks:
    case Nil{}:
      IO.pure(List<&2, R.Record>, [])
    case Con{I.Asked{num, _ask}, rest}:
      do IO<List<&2, R.Record>>:
        file : File <- Store.batch.open(num)
        recs : List<&2, R.Record> <- Store.versions.go(Store.line.fuel(), file, id, I.Ids.lead(id), [])
        more : List<&2, R.Record> <- Store.versions(rest, id)
        return List.append(&2, R.Record, more, List.reverse(&2, R.Record, recs))

# what the last record found with the id says is current, else, when it is a
# removal or of another source than the id names, what all its records say
def Store.find.held(+got: Maybe<&2, R.Record>, +asks: List<&2, I.Asked>, +id: String) -> IO(Maybe<&2, R.Record>):
  Store.asked.or(I.Ids.sure(L.Live.source(id), got), _u => do IO<Maybe<&2, R.Record>>:
    recs : List<&2, R.Record> <- Store.versions(I.Ids.again(got, asks), id)
    return L.Live.meant(L.Live.source(id), id, recs))

# what the notes tell of the id. `ids/noted` is read before the shelf: notes put
# on the shelf since are there twice, and none is missed
def Store.told(id: String) -> IO(I.Known):
  do IO<I.Known>:
    ix : I.Index <- Store.ids.index()
    dir : String <- Store.ids()
    shelf : String <- Store.peek(dir ++ "/" ++ U32.show(I.Ids.shelf(I.Ids.key(id))))
    return I.Ids.told(ix, shelf)

# the record meant by the id, by what its notes tell: the one its source holds
# when the id names one that does, else the last that a source holds, or none
def Store.find(known: I.Known, +id: String) -> IO(Maybe<&2, R.Record>):
  match known:
    case I.Known{+covered, notes}:
      do IO<Maybe<&2, R.Record>>:
        left : U32 <- Store.left(covered)
        +asks : List<&2, I.Asked> = I.Ids.asks(U32.to_nat(U32.add(covered, left)), covered,
          I.Ids.places(I.Ids.key(id), notes))
        got : Maybe<&2, R.Record> <- Store.last(asks, id)
        Store.find.held(got, asks, id)

# of the notes on some shelves those of the numbers keys, or None when one of
# the shelves is lost: one shelf in memory at a time
def Store.shelves.sift(shelves: List<&2, U32>, +dir: String, +keys: List<&2, U32>) -> IO(Maybe<&2, List<&2, I.Note>>):
  match shelves:
    case Nil{}:
      IO.pure(Maybe<&2, List<&2, I.Note>>, Some{[]})
    case Con{+shelf, rest}:
      do IO<Maybe<&2, List<&2, I.Note>>>:
        text : String <- Store.peek(dir ++ "/" ++ U32.show(shelf))
        +some : Maybe<&2, List<&2, I.Note>> = I.Ids.sift(text, I.Ids.shelved(shelf, keys))
        more : Maybe<&2, List<&2, I.Note>> <- Store.shelves.sift(rest, dir, keys)
        return I.Ids.join(some, more)

# the notes on the shelves of the numbers keys, none before there are notes
# on them
def Store.shelves.known(shelved: Bool, dir: String, +keys: List<&2, U32>) -> IO(Maybe<&2, List<&2, I.Note>>):
  match shelved:
    case False{}:
      IO.pure(Maybe<&2, List<&2, I.Note>>, Some{[]})
    case True{}:
      Store.shelves.sift(I.Ids.homes(keys), dir, keys)

# what an index and the shelves tell of the numbers keys
def Store.known.on(ix: I.Index, +keys: List<&2, U32>) -> IO(I.Known):
  match ix:
    case I.Index{covered, shelved, notes}:
      do IO<I.Known>:
        dir : String <- Store.ids()
        olds : Maybe<&2, List<&2, I.Note>> <- Store.shelves.known(shelved, dir, keys)
        return I.Ids.with(covered, I.Ids.sift.notes(notes, keys), olds)

# what the notes tell of the ids of the numbers keys: the shelves are gone
# through once, however many ids there are
def Store.known(keys: List<&2, U32>) -> IO(I.Known):
  do IO<I.Known>:
    ix : I.Index <- Store.ids.index()
    Store.known.on(ix, keys)

# the last record the log's first covered batches, all of them noted, have of
# each id, a removal too, notes being those of the ids
def Store.lasts(ids: List<&2, String>, +covered: U32, +notes: List<&2, I.Note>) -> IO(List<&2, Maybe<&2, R.Record>>):
  match ids:
    case Nil{}:
      IO.pure(List<&2, Maybe<&2, R.Record>>, [])
    case Con{+id, rest}:
      do IO<List<&2, Maybe<&2, R.Record>>>:
        got : Maybe<&2, R.Record> <- Store.last(I.Ids.lines(U32.to_nat(covered), covered,
          I.Ids.places(I.Ids.key(id), notes)), id)
        more : List<&2, Maybe<&2, R.Record>> <- Store.lasts(rest, covered, notes)
        return got <> more

# run `mv -T -- from to`
def Store.mv(from: String, to: String) -> IO(Result<&1, &1, U32 & String, U32 & (String & String)>):
  Process.run("mv", ["-T", "--", from, to], "", 65536, 600000)

# rename a directory, or stop
def Store.move(+from: String, +to: String) -> IO(Unit):
  do IO<Unit>:
    res : Result<&1, &1, U32 & String, U32 & (String & String)> <- Store.mv(from, to)
    Store.ran(res, "mv -T " ++ from ++ " " ++ to)

# put a source's old directory back when a swap of it was cut short between
# two renames and left it beside, with none in its place: the batch the swap
# was for is still above the mark, so the ingest that finds it packs it again
def Store.untorn(torn: Bool, +old: String, +dir: String) -> IO(Unit):
  match torn:
    case False{}:
      IO.pure(Unit, Unit{})
    case True{}:
      Store.move(old, dir)

# the tail from tail.json's text, or None when there is none; stop when it is
# lost
def Store.tail.read(got: Maybe<&1, String>, +path: String, +dir: String) -> IO(Maybe<&2, Tail>):
  match got:
    case None{}:
      do IO<Maybe<&2, Tail>>:
        names : List<&2, String> <- Store.names(dir)
        Store.lost(Store.has("sizes", names), dir)
        return None{}
    case Some{text}:
      do IO<Maybe<&2, Tail>>:
        t : Tail <- Store.tail.need(Store.tail.json(Json.parse(text)), path)
        return Some{t}

# the tail of a source directory and the last batch packed into it, or None
def Store.tail.in(+dir: String) -> IO(Maybe<&2, Tail>):
  do IO<Maybe<&2, Tail>>:
    +path : String = dir ++ "/tail.json"
    got : Maybe<&1, String> <- Store.may(path)
    Store.tail.read(got, path, dir)

# a tail that was read; when there was none, the one of the directory a swap
# cut short left beside, put back first
def Store.tail.or(got: Maybe<&2, Tail>, +dir: String, +old: String) -> IO(Maybe<&2, Tail>):
  match got:
    case Some{t}:
      IO.pure(Maybe<&2, Tail>, Some{t})
    case None{}:
      do IO<Maybe<&2, Tail>>:
        names : List<&2, String> <- Store.names(dir)
        olds : List<&2, String> <- Store.names(old)
        Store.untorn(Bool.and(List.is_empty(&2, String, names), Bool.not(List.is_empty(&2, String, olds))), old, dir)
        Store.tail.in(dir)

# the tail of one source's shards of one size and the last batch packed
# into it, or None
def Store.tail(+chars: U32, +src: String) -> IO(Maybe<&2, Tail>):
  do IO<Maybe<&2, Tail>>:
    +dir : String <- Store.src(chars, src)
    +tmp : String <- Store.swap(chars, src)
    got : Maybe<&2, Tail> <- Store.tail.in(dir)
    Store.tail.or(got, dir, tmp ++ ".old")

# a shard's file text by whether it is frozen
def Store.content.if(frozen: Bool, sh: S.Shard, covered: U32) -> String:
  match frozen:
    case True{}:
      S.Shard.to_json(sh) ++ "\n"
    case False{}:
      Json.print(Json.obj([("covered", Json.num(U32.show(covered))),
        ("shard", S.Shard.to_value(sh))])) ++ "\n"

# a shard's file text: a frozen shard's JSON, or for the tail the JSON
# {"covered", "shard"}
def Store.content(+sh: S.Shard, +covered: U32) -> String:
  match sh:
    case S.Shard{_n, _items, _sources, _chars, frozen}:
      Store.content.if(frozen, sh, covered)

# the file a shard is stored in: <n>.json when frozen, tail.json otherwise
def Store.file(sh: S.Shard) -> String:
  match sh:
    case S.Shard{n, _items, _sources, _chars, frozen}:
      match frozen:
        case True{}:
          Store.pad(n) ++ ".json"
        case False{}:
          "tail.json"

# write shards in order into dir
def Store.put.go(ss: List<&2, S.Shard>, +dir: String, +covered: U32) -> IO(Unit):
  match ss:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{+sh, rest}:
      do IO<Unit>:
        Store.save.in(dir, Store.file(sh), Store.content(sh, covered))
        Store.put.go(rest, dir, covered)

# --- files read at once ---

# how many files one question or command reads at once. A hard disk busy with
# other work takes tens of milliseconds for a file that is not in memory, and
# little longer for eight of them, which it may order itself; more gain
# little. A server that answers a hundred questions beside each other so has
# fewer than 1,024 files open, which is all a process may where nobody said
# otherwise
def Store.beside.most() -> U32:
  8

# what a read gives, begun once there is a place for it in places, which
# holds one for each read under way
def Store.beside.one(-A: Type, read: IO(A), +places: Chan(Unit)) -> IO(A):
  do IO<A>:
    _taken : Result<&1, &1, Unit, Unit> <- Chan.send(Unit, places, Unit{})
    got : A <- read
    _left : Maybe<&1, Unit> <- Chan.recv(Unit, places)
    return got

# what the reads give, in order, whichever is done first
def Store.beside.go(-A: Data, reads: List<&1, IO(A)>, +places: Chan(Unit)) -> IO(List<&2, A>):
  match reads:
    case Nil{}:
      IO.pure(List<&2, A>, [])
    case Con{read, rest}:
      do IO<List<&2, A>>:
        chan : Chan(A) <- IO.fork(A, Store.beside.one(A, read, places))
        more : List<&2, A> <- Store.beside.go(A, rest, places)
        got : A <- IO.join(A, chan)
        return got <> more

# what the reads give, in order, Store.beside.most of them under way at once
def Store.beside(-A: Data, reads: List<&1, IO(A)>) -> IO(List<&2, A>):
  do IO<List<&2, A>>:
    places : Chan(Unit) <- Chan.new(Unit, Store.beside.most())
    Store.beside.go(A, reads, places)

# --- which shards a source has ---

# the sizes in a file a source had before its sizes file held its set, none
# when there is no such file
def Store.old(path: String) -> IO(List<&2, K.Sz>):
  do IO<List<&2, K.Sz>>:
    text : String <- Store.peek(path)
    return K.Packed.old(text)

# the set of shards a source directory's sizes file holds, or None
def Store.set.file(dir: String) -> IO(Maybe<&2, K.Held>):
  do IO<Maybe<&2, K.Held>>:
    text : String <- Store.peek(dir ++ "/sizes")
    return K.Packed.read(text)

# the shard in a source directory's file for the number num, or None
def Store.numbered(dir: String, num: U32) -> IO(Maybe<&2, S.Shard>):
  do IO<Maybe<&2, S.Shard>>:
    text : String <- Store.peek(dir ++ "/" ++ Store.pad(num) ++ ".json")
    return S.Shard.of_json(text)

# where a shard is looked for: its source's directory, its number, and
# whether it was frozen when its source's set was read
type Place is Data:  # noqa: L001 IO shell type: no law can import this module (foreign effects)
  Place{dir: String, num: U32, frozen: Bool}

# the text of a source directory's tail.json, "" for a shard that was frozen
def Store.texts.tail(frozen: Bool, dir: String) -> IO(String):
  match frozen:
    case True{}:
      IO.pure(String, "")
    case False{}:
      Store.peek(dir ++ "/tail.json")

# the texts a shard is found in: of its source's tail when it was that, and
# then of the file of its number, which it is in once it froze
def Store.texts.at(place: Place) -> IO(K.Texts):
  match place:
    case Place{+dir, +num, frozen}:
      do IO<K.Texts>:
        tail : String <- Store.texts.tail(frozen, dir)
        file : String <- Store.peek(dir ++ "/" ++ Store.pad(num) ++ ".json")
        return K.Texts{num, tail, file}

# the reads of the texts of the shards at places
def Store.texts.reads(ps: List<&2, Place>) -> List<&1, IO(K.Texts)>:
  match ps:
    case Nil{}:
      []
    case Con{place, rest}:
      Store.texts.at(place) <> Store.texts.reads(rest)

# the texts of the shards at places, in order
def Store.texts(ps: List<&2, Place>) -> IO(List<&2, K.Texts>):
  Store.beside(K.Texts, Store.texts.reads(ps))

# how many shards' texts are held at once
def Store.found.most() -> Nat:
  64n

# the shards at places, in order, each None when it is in neither file: some
# are read and then parsed side by side, then the next, so that the texts of
# a long source are never all held; at most fuel times
def Store.found.go(fuel: Nat, ps: List<&2, Place>) -> IO(List<&2, Maybe<&2, S.Shard>>):
  match fuel ps:
    case 1n+less Con{place, rest}:
      +all = {place <> rest : List<&2, Place>}
      do IO<List<&2, Maybe<&2, S.Shard>>>:
        tss : List<&2, K.Texts> <- Store.texts(List.take(&2, Place, all, Store.found.most()))
        got : List<&2, Maybe<&2, S.Shard>> = K.Packed.fork(5n, tss)
        more : List<&2, Maybe<&2, S.Shard>> <- Store.found.go(less, List.drop(&2, Place, all, Store.found.most()))
        return List.append(&2, Maybe<&2, S.Shard>, got, more)
    case _ _:
      IO.pure(List<&2, Maybe<&2, S.Shard>>, [])

# the shards at places, in order, each None when it is in neither file
def Store.found(+ps: List<&2, Place>) -> IO(List<&2, Maybe<&2, S.Shard>>):
  Store.found.go(List.length(&2, Place, ps), ps)

# a shard, or stop when its source directory lacks it
def Store.shard.need(got: Maybe<&2, S.Shard>, dir: String, num: U32) -> IO(S.Shard):
  match got:
    case None{}:
      Store.die(S.Shard, dir ++ " has no shard " ++ U32.show(num) ++ "; run episteme ingest --reshard")
    case Some{sh}:
      IO.pure(S.Shard, sh)

# the sizes of count frozen shards of a source directory from the one
# numbered num on, read from their files
def Store.szs(count: Nat, +num: U32, +dir: String) -> IO(List<&2, K.Sz>):
  match count:
    case 0n:
      IO.pure(List<&2, K.Sz>, [])
    case 1n+rest:
      do IO<List<&2, K.Sz>>:
        got : Maybe<&2, S.Shard> <- Store.numbered(dir, num)
        sh : S.Shard <- Store.shard.need(got, dir, num)
        more : List<&2, K.Sz> <- Store.szs(rest, U32.inc(num), dir)
        return K.Packed.size(sh) <> more

# the sizes known of a source's frozen shards when there are count of them,
# else those of the shards in its directory
def Store.szs.known(known: List<&2, K.Sz>, fits: Bool, count: Nat, dir: String) -> IO(List<&2, K.Sz>):
  match fits:
    case True{}:
      IO.pure(List<&2, K.Sz>, known)
    case False{}:
      Store.szs(count, 1, dir)

# how many frozen shards come before a tail
def Store.before(tail: S.Shard) -> Nat:
  match tail:
    case S.Shard{n, _items, _sources, _chars, _frozen}:
      Nat.sub(U32.to_nat(n), 1n)

# the set of the shards in a source directory with the tail tail, that of
# before being st, from the sizes known of its frozen shards when they are as
# many as come before the tail
def Store.set.made(tail: Tail, +known: List<&2, K.Sz>, st: K.Held, dir: String) -> IO(K.Held):
  match tail:
    case Tail{+sh, covered}:
      do IO<K.Held>:
        +count : Nat = Store.before(sh)
        szs : List<&2, K.Sz> <- Store.szs.known(known, Nat.is_eq(List.length(&2, K.Sz, known), count), count, dir)
        return K.Packed.mended(st, covered, szs, sh)

# the set read last when the sizes file holds one by now, else the one made
def Store.set.later(got: Maybe<&2, K.Held>, made: K.Held) -> Maybe<&2, K.Held>:
  match got:
    case Some{set}:
      Some{set}
    case None{}:
      Some{made}

# the set of a source whose sizes file holds none: of the sizes old and the
# tail's size tsz when the directory has as many frozen shards as sizes and
# there is one, else from its files. A batch packed meanwhile writes the set
# first, so a sizes file that holds one after the files were read is right
def Store.set.old(tsz: List<&2, K.Sz>, +old: List<&2, K.Sz>, fits: Bool, +dir: String) -> IO(Maybe<&2, K.Held>):
  match tsz fits:
    case Con{sz, _rest} True{}:
      IO.pure(Maybe<&2, K.Held>, Some{K.Held{0, 0, old, sz}})
    case _ _:
      do IO<Maybe<&2, K.Held>>:
        +path : String = dir ++ "/tail.json"
        text : String <- Store.read(path)
        t : Tail <- Store.tail.need(Store.tail.json(Json.parse(text)), path)
        +made : K.Held <- Store.set.made(t, old, K.Packed.none(), dir)
        got : Maybe<&2, K.Held> <- Store.set.file(dir)
        return Store.set.later(got, made)

# how many of a directory's names are of shards
def Store.jsons(names: List<&2, String>) -> Nat:
  List.length(&2, String, List.filter(~String, ~(name => String.ends_with(name, ".json")), names))

# the set of a source whose sizes file holds none, by whether it has a
# tail: none yet without one (stop when the tail is lost)
def Store.set.named(tail: Bool, +names: List<&2, String>, +dir: String) -> IO(Maybe<&2, K.Held>):
  match tail:
    case False{}:
      do IO<Maybe<&2, K.Held>>:
        Store.lost(Store.has("sizes", names), dir)
        return None{}
    case True{}:
      do IO<Maybe<&2, K.Held>>:
        +old : List<&2, K.Sz> <- Store.old(dir ++ "/sizes")
        tsz : List<&2, K.Sz> <- Store.old(dir ++ "/tailsize")
        Store.set.old(tsz, old, Nat.is_eq(1n+List.length(&2, K.Sz, old), Store.jsons(names)), dir)

# the set a source's sizes file held, else what its directory shows
def Store.set.or(got: Maybe<&2, K.Held>, +dir: String) -> IO(Maybe<&2, K.Held>):
  match got:
    case Some{set}:
      IO.pure(Maybe<&2, K.Held>, Some{set})
    case None{}:
      do IO<Maybe<&2, K.Held>>:
        +names : List<&2, String> <- Store.names(dir)
        Store.set.named(Store.has("tail.json", names), names, dir)

# the shards a source directory has, or None when it has none yet
def Store.set(+dir: String) -> IO(Maybe<&2, K.Held>):
  do IO<Maybe<&2, K.Held>>:
    got : Maybe<&2, K.Held> <- Store.set.file(dir)
    Store.set.or(got, dir)

# --- a source's shards read whole ---

# sh ahead of more, or None when either is missing
def Store.shard.cons(got: Maybe<&2, S.Shard>, more: Maybe<&2, List<&2, S.Shard>>) -> Maybe<&2, List<&2, S.Shard>>:
  match got more:
    case Some{sh} Some{rest}:
      Some{sh <> rest}
    case _ _:
      None{}

# the shards of gots, or None when one is missing
def Store.whole(gots: List<&2, Maybe<&2, S.Shard>>) -> Maybe<&2, List<&2, S.Shard>>:
  match gots:
    case Nil{}:
      Some{[]}
    case Con{got, rest}:
      Store.shard.cons(got, Store.whole(rest))

# the places of the frozen shards of a source directory from the one numbered
# num on, count of them, then of its tail
def Store.places(count: Nat, +num: U32, +dir: String) -> List<&2, Place>:
  match count:
    case 0n:
      [Place{dir, num, False{}}]
    case 1n+rest:
      Place{dir, num, True{}} <> Store.places(rest, U32.inc(num), dir)

# the shards read of a set, when no swap came between: their source's sizes
# file still names the swap the set does
def Store.shards.same(same: Bool, got: Maybe<&2, List<&2, S.Shard>>) -> Maybe<&2, List<&2, S.Shard>>:
  match same:
    case True{}:
      got
    case False{}:
      None{}

# the shards of a set, frozen ones in ascending number, then the tail; none
# when there is no set; None when they went while they were read
def Store.shards.of(set: Maybe<&2, K.Held>, +dir: String) -> IO(Maybe<&2, List<&2, S.Shard>>):
  match set:
    case None{}:
      IO.pure(Maybe<&2, List<&2, S.Shard>>, Some{[]})
    case Some{K.Held{_covered, +swap, frozen, _tail}}:
      do IO<Maybe<&2, List<&2, S.Shard>>>:
        gots : List<&2, Maybe<&2, S.Shard>> <- Store.found(Store.places(List.length(&2, K.Sz, frozen), 1, dir))
        now : Maybe<&2, K.Held> <- Store.set.file(dir)
        return Store.shards.same(K.Packed.still(now, swap), Store.whole(gots))

# the shards read, else what follows
def Store.shards.or(
  got: Maybe<&2, List<&2, S.Shard>>,
  next: Unit -> IO(List<&2, S.Shard>)
) -> IO(List<&2, S.Shard>):
  match got:
    case Some{ss}:
      IO.pure(List<&2, S.Shard>, ss)
    case None{}:
      next(Unit{})

# the shards of a source directory, read again when they went meanwhile,
# tries times at most, then stop
def Store.shards.go(tries: Nat, +dir: String) -> IO(List<&2, S.Shard>):
  match tries:
    case 0n:
      Store.die(List<&2, S.Shard>, dir ++ " lacks a shard its sizes file names; run episteme ingest --reshard")
    case 1n+more:
      do IO<List<&2, S.Shard>>:
        set : Maybe<&2, K.Held> <- Store.set(dir)
        got : Maybe<&2, List<&2, S.Shard>> <- Store.shards.of(set, dir)
        Store.shards.or(got, _u => Store.shards.go(more, dir))

# the shards a source directory has, frozen ones in ascending number, then
# the tail; none when it has none yet
def Store.held(dir: String) -> IO(List<&2, S.Shard>):
  Store.shards.go(3n, dir)

# --- writing a source's shards ---

# empty the file a source kept its tail's size in before its sizes file held
# its set, when there is one: nothing keeps it right from here on
def Store.unsized(old: List<&2, K.Sz>, +dir: String) -> IO(Unit):
  match old:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{_sz, _rest}:
      Store.save(dir ++ "/tailsize", "[]\n")

# make and write the set of a source directory with the tail tail, that of
# before being st
def Store.set.write(tail: Tail, known: List<&2, K.Sz>, st: K.Held, +dir: String) -> IO(K.Held):
  do IO<K.Held>:
    +set : K.Held <- Store.set.made(tail, known, st, dir)
    Store.save(dir ++ "/sizes", K.Packed.text(set))
    return set

# whether a set covers the batch a tail does
def Store.covers(set: K.Held, tail: Tail) -> Bool:
  match set tail:
    case K.Held{covered, _swap, _frozen, _tail} Tail{_sh, upto}:
      U32.is_eq(covered, upto)

# the set when right, else the one made of the sizes it has, its swap and
# the files, and written
def Store.mend.if(right: Bool, +set: K.Held, tail: Tail, dir: String) -> IO(K.Held):
  match right:
    case True{}:
      IO.pure(K.Held, set)
    case False{}:
      Store.set.write(tail, K.Packed.sizes(set), set, dir)

# the set got when it covers the batch its directory's tail does, else the
# one made from the files and written
def Store.mend.of(got: Maybe<&2, K.Held>, +tail: Tail, +dir: String) -> IO(K.Held):
  match got:
    case Some{+set}:
      Store.mend.if(Store.covers(set, tail), set, tail, dir)
    case None{}:
      do IO<K.Held>:
        old : List<&2, K.Sz> <- Store.old(dir ++ "/sizes")
        set : K.Held <- Store.set.write(tail, old, K.Packed.none(), dir)
        tsz : List<&2, K.Sz> <- Store.old(dir ++ "/tailsize")
        Store.unsized(tsz, dir)
        return set

# the set of a source directory that has the tail tail, its sizes file
# written first when it does not hold it: an ingest cut short after the tail
# leaves the set of before the batch there, and a source written before
# there were sets has none
def Store.mend(+dir: String, tail: Tail) -> IO(K.Held):
  do IO<K.Held>:
    got : Maybe<&2, K.Held> <- Store.set.file(dir)
    Store.mend.of(got, tail, dir)

# write the shards ss after a source's frozen ones, the set set, covering
# the log batch covered: each frozen one as <n>.json, the tail as tail.json,
# and last the sizes file with the set after them, from which on a question
# reads them
def Store.put_shards(+dir: String, set: K.Held, +ss: List<&2, S.Shard>, +covered: U32) -> IO(Unit):
  do IO<Unit>:
    Store.put.go(ss, dir, covered)
    Store.save(dir ++ "/sizes", K.Packed.text(K.Packed.next(set, covered, ss)))

# --- shards as a question first sees them ---

# a shard that was not read: shard holds its number, its source, its code
# points and no items; paras is its paragraph count, dir its source's
# directory, swap the batch that last packed its source again from shard 1,
# last its latest record ts and recs how many records start in it
type Light is Data:  # noqa: L001 IO shell type: no law can import this module (foreign effects)
  Light{shard: S.Shard, paras: Nat, dir: String, swap: U32, last: String, recs: U32}

# the light of the shard numbered num, from its size
def Store.light.one(sz: K.Sz, num: U32, frozen: Bool, dir: String, src: String, swap: U32) -> Light:
  match sz:
    case K.Sz{chars, paras, last, recs}:
      Light{S.Shard{num, [], [src], chars, frozen}, U32.to_nat(paras), dir, swap, last, recs}

# the lights of the frozen shards of the sizes szs, numbered from num, then
# of the tail
def Store.light.go(
  szs: List<&2, K.Sz>,
  tail: K.Sz,
  +num: U32,
  +dir: String,
  +src: String,
  +swap: U32
) -> List<&2, Light>:
  match szs:
    case Nil{}:
      [Store.light.one(tail, num, False{}, dir, src, swap)]
    case Con{sz, rest}:
      Store.light.one(sz, num, True{}, dir, src, swap)
        <> Store.light.go(rest, tail, U32.inc(num), dir, src, swap)

# the lights of a set, none when there is none
def Store.light.of(set: Maybe<&2, K.Held>, dir: String, src: String) -> List<&2, Light>:
  match set:
    case None{}:
      []
    case Some{K.Held{_covered, swap, frozen, tail}}:
      Store.light.go(frozen, tail, 1, dir, src, swap)

# the lights of the source in the directory name of dir when picked, else
# none
def Store.light.if(picked: Bool, dir: String, +name: String) -> IO(List<&2, Light>):
  match picked:
    case True{}:
      +path = dir ++ "/" ++ name
      do IO<List<&2, Light>>:
        set : Maybe<&2, K.Held> <- Store.set(path)
        return Store.light.of(set, path, Maybe.default(&2, String, S.Shard.undir(name), ""))
    case False{}:
      IO.pure(List<&2, Light>, [])

# the reads of the lights of the named source directories whose source sels
# picks
def Store.light.reads(names: List<&2, String>, +sels: List<&2, F.Sel>, +dir: String) -> List<&1, IO(List<&2, Light>)>:
  match names:
    case Nil{}:
      []
    case Con{+name, rest}:
      Store.light.if(F.Filter.reads(sels, name), dir, name) <> Store.light.reads(rest, sels, dir)

# the lights of the named source directories whose source sels picks, in
# name order
def Store.light.dirs(names: List<&2, String>, sels: List<&2, F.Sel>, dir: String) -> IO(List<&2, Light>):
  do IO<List<&2, Light>>:
    lss : List<&2, List<&2, Light>> <- Store.beside(List<&2, Light>, Store.light.reads(names, sels, dir))
    return List.concat(&2, Light, lss)

# the names of the source directories to look in: those the filter names,
# else every name the store has
def Store.light.names(named: Maybe<&2, List<&2, String>>, dir: String) -> IO(List<&2, String>):
  match named:
    case Some{names}:
      IO.pure(List<&2, String>, names)
    case None{}:
      Store.names(dir)

# the shards of one size of every source a selector of sels picks
# (Filter.reads; the empty prefix picks every source), as lights: source
# directories in name order, each one's frozen shards in ascending number,
# then its tail; a name Shard.undir reads as no source is skipped. The store
# is listed only when a selector is a prefix (Filter.dirs)
def Store.light(chars: U32, +sels: List<&2, F.Sel>) -> IO(List<&2, Light>):
  do IO<List<&2, Light>>:
    +dir : String <- Store.dir(chars)
    names : List<&2, String> <- Store.light.names(F.Filter.dirs(sels), dir)
    Store.light.dirs(names, sels, dir)

# where the shards of lights are looked for
def Store.lits.places(ls: List<&2, Light>) -> List<&2, Place>:
  match ls:
    case Nil{}:
      []
    case Con{Light{S.Shard{n, _items, _sources, _chars, frozen}, _paras, dir, _swap, _last, _recs}, rest}:
      Place{dir, n, frozen} <> Store.lits.places(rest)

# the set of a source directory read now, or was when that is it
def Store.set.again(known: Bool, was: Maybe<&2, K.Held>, dir: String) -> IO(Maybe<&2, K.Held>):
  match known:
    case True{}:
      IO.pure(Maybe<&2, K.Held>, was)
    case False{}:
      Store.set.file(dir)

# the shards gots read of the lights ls, None for those of a source packed
# again meanwhile: the set of each source is read now, once for the lights
# that follow one another; was is that of the directory last
def Store.lits.kept(
  ls: List<&2, Light>,
  gots: List<&2, Maybe<&2, S.Shard>>,
  +last: String,
  was: Maybe<&2, K.Held>
) -> IO(List<&2, Maybe<&2, S.Shard>>):
  match ls gots:
    case Con{Light{_shard, _paras, +dir, swap, _last, _recs}, rest} Con{got, more}:
      do IO<List<&2, Maybe<&2, S.Shard>>>:
        +now : Maybe<&2, K.Held> <- Store.set.again(String.eq(dir, last), was, dir)
        others : List<&2, Maybe<&2, S.Shard>> <- Store.lits.kept(rest, more, dir, now)
        return K.Packed.kept(got, swap, now) <> others
    case _ _:
      IO.pure(List<&2, Maybe<&2, S.Shard>>, [])

# the shards of lights read whole, in order, whatever was packed after they
# were seen: the paragraphs a light counted are the first its shard has now,
# under the same labels (laws/QuestionsRunWhileIngestWrites.bend); None when
# its source was packed again from shard 1 before the last of them was read,
# or its file is gone
def Store.lits(+ls: List<&2, Light>) -> IO(List<&2, Maybe<&2, S.Shard>>):
  do IO<List<&2, Maybe<&2, S.Shard>>>:
    gots : List<&2, Maybe<&2, S.Shard>> <- Store.found(Store.lits.places(ls))
    Store.lits.kept(ls, gots, "", None{})

# every source: the empty prefix
def Store.every() -> List<&2, F.Sel>:
  [F.Prefix{""}]

# how many shards a source directory holds when picked: its .json files
def Store.count.if(picked: Bool, +dir: String) -> IO(Nat):
  match picked:
    case True{}:
      do IO<Nat>:
        names : List<&2, String> <- Store.names(dir)
        return List.length(&2, String,
          List.filter(~String, ~(name => String.ends_with(name, ".json")), names))
    case False{}:
      IO.pure(Nat, 0n)

# how many shards the named source directories hold
def Store.count.dirs(names: List<&2, String>, +dir: String) -> IO(Nat):
  match names:
    case Nil{}:
      IO.pure(Nat, 0n)
    case Con{+name, rest}:
      do IO<Nat>:
        num : Nat <- Store.count.if(F.Filter.reads(Store.every(), name), dir ++ "/" ++ name)
        more : Nat <- Store.count.dirs(rest, dir)
        return Nat.add(num, more)

# how many shards of one size there are, counted by their files, none read:
# as many as Store.shards(chars, Store.every()) reads
def Store.count(chars: U32) -> IO(U32):
  do IO<U32>:
    +dir : String <- Store.dir(chars)
    names : List<&2, String> <- Store.names(dir)
    num : Nat <- Store.count.dirs(names, dir)
    return U32.from_nat(num)

# put the directory tmp in the place of dir: the two exchanged in one step,
# or, where the system or its mv cannot, dir renamed to old and tmp into its
# place, between which there is no directory there
def Store.exchange.if(done: Bool, +tmp: String, +dir: String, +old: String) -> IO(Unit):
  match done:
    case True{}:
      IO.pure(Unit, Unit{})
    case False{}:
      do IO<Unit>:
        Store.remove(old)
        Store.move(dir, old)
        Store.move(tmp, dir)
        Store.remove(old)

# whether a program ran and exited 0
def Store.worked(res: Result<&1, &1, U32 & String, U32 & (String & String)>) -> Bool:
  match res:
    case Fail{_err}:
      False{}
    case Done{(code, _out)}:
      U32.is_eq(code, 0)

# the files of the shards numbered nums of a source directory
def Store.link.files(nums: List<&2, U32>, +dir: String) -> List<&1, String>:
  match nums:
    case Nil{}:
      []
    case Con{num, rest}:
      (dir ++ "/" ++ Store.pad(num) ++ ".json") <> Store.link.files(rest, dir)

# how many files one run of ln links: a program takes only so many arguments
def Store.link.most() -> Nat:
  256n

# what rest gives when ok, else False
def Store.link.next(ok: Bool, rest: Unit -> IO(Bool)) -> IO(Bool):
  match ok:
    case True{}:
      rest(Unit{})
    case False{}:
      IO.pure(Bool, False{})

# the files of the shards numbered nums of the source directory dir linked
# under their names in the directory tmp, some at a time, at most fuel times:
# whether every one is there
def Store.link(fuel: Nat, nums: List<&2, U32>, +dir: String, +tmp: String) -> IO(Bool):
  match fuel nums:
    case _ Nil{}:
      IO.pure(Bool, True{})
    case 0n Con{_num, _rest}:
      IO.pure(Bool, False{})
    case 1n+less Con{num, rest}:
      +all = {num <> rest : List<&2, U32>}
      do IO<Bool>:
        res : Result<&1, &1, U32 & String, U32 & (String & String)> <- Process.run("ln",
          "-t" <> tmp <> "--" <> Store.link.files(List.take(&2, U32, all, Store.link.most()), dir), "", 65536, 600000)
        Store.link.next(Store.worked(res),
          _u => Store.link(less, List.drop(&2, U32, all, Store.link.most()), dir, tmp))

# write to the directory tmp the shards ps says are saved when the others are
# linked there, else all of them, ss
def Store.put.rest(
  linked: Bool,
  ps: List<&2, K.Put>,
  ss: List<&2, S.Shard>,
  +tmp: String,
  +covered: U32
) -> IO(Unit):
  match linked:
    case True{}:
      Store.put.go(K.Packed.saves(ps), tmp, covered)
    case False{}:
      Store.put.go(ss, tmp, covered)

# the shards ss of a source packed again in the directory tmp: those that are
# as they were, olds being its shards in dir, linked, the others saved
def Store.put.all(
  olds: List<&2, S.Shard>,
  +ss: List<&2, S.Shard>,
  +dir: String,
  +tmp: String,
  +covered: U32
) -> IO(Unit):
  +ps = K.Packed.puts.fork(5n, olds, ss)
  +nums = K.Packed.links(ps)
  do IO<Unit>:
    Store.mkdir(tmp)
    linked : Bool <- Store.link(List.length(&2, U32, nums), nums, dir, tmp)
    Store.put.rest(linked, ps, ss, tmp, covered)

# replace all of one source's shards of one size, olds, with ss: they are
# written, with their sizes file, to the swap directory, which is then
# exchanged with the source's, and what was there is removed. A reader sees
# the old shards or the new
def Store.swap_shards(
  +chars: U32,
  +src: String,
  olds: List<&2, S.Shard>,
  +ss: List<&2, S.Shard>,
  +covered: U32
) -> IO(Unit):
  do IO<Unit>:
    +dir : String <- Store.src(chars, src)
    +tmp : String <- Store.swap(chars, src)
    Store.remove(tmp)
    Store.put.all(olds, ss, dir, tmp, covered)
    Store.save(tmp ++ "/sizes", K.Packed.text(K.Packed.again(covered, ss)))
    Store.mkdir(dir)
    res : Result<&1, &1, U32 & String, U32 & (String & String)> <- Process.run("mv",
      ["--exchange", "-T", "--", tmp, dir], "", 65536, 600000)
    Store.exchange.if(Store.worked(res), tmp, dir, tmp ++ ".old")
    Store.remove(tmp)
