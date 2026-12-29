# episteme/src/ask: a question fanned out to the reader pool over the
# shards its filter hits, delivered as verbatim excerpts in time order and
# a footer. IO: the trusted shell around Filter, Read and Excerpt.
#
# Trusted, not proved: `episteme ask [--filter <sources>]... [--since <date>]
# [--author <names>] [--json] <question>` runs `Ask.run`: `Filter.check` of `Store.refusals()` and `Filter.parse` of the
# `--filter` values, refused with the refusal text on stderr and exit 2, and
# `--since` as said below; then the config, `Store.ready(cap)`, which stops
# with exit 1 and names `episteme ingest` when nothing of the log is packed at
# the shard size (src/ingest.bend; ask never syncs), and `Store.light(cap,
# f)`, the shards packed, left unread (see below): the shards
# of the sources the filter picks (each such shard's `sources` is its one
# source, laws/ShardHoldsOneSource.bend, so these are the shards `Filter.hits`
# keeps), source directories in name order and each source's in ascending
# number, renumbered 1, 2, ... in that order for the run so that reads match
# shards, beside each shard's own name `Read.Name{source, n}`. The footer
# names a failed read `failed <source> shard <n> at <url>: <why>`, and each
# `--json` read holds `"shard"`, its place in the run, then `"source"` and
# `"n"`. With none it asks no reader; else it first sends every instance of
# the configured pool the run notice `Read.announce(names, question, who,
# depth)` (the run's shards' own names in run order, and the run's depth when
# `--depth` or the settings' `depth_tokens` says one; `Reader.notice`,
# laws/RunNoticeNamesShards.bend, laws/DepthLimitsARankedRun.bend). When an instance's answer told the run's
# reads (`Read.first` of each answer's `Read.told`,
# laws/NoticeAnswerTellsReads.bend) those are the run's reads, no read is
# asked of any reader, and only the shards whose read named labels are read
# from their files; else `Pool.try` reads them with the
# configured pool, by name on the instances whose answer was ranked
# (laws/RankedReadNamesShard.bend). Each shard's read (`Read.ordered`, shard order,
# laws/EveryShardIsRead.bend) is narrowed to its printed labels
# (`Rank.narrow` of `Rank.items` for `budget_tokens` and `chars_per_token`,
# laws/BestRankedArePrinted.bend) and resolved with `Excerpt.resolve` on them
# (laws/ReplyIsOkOrFailed.bend), and the per-shard lists go to `Excerpt.merge`
# in that order; the reads as they came are resolved and merged the same way,
# and the count of unknown labels is theirs. Without `--json` it prints
# `Excerpt.render` of the narrowed reads' merged excerpts and, when the run
# is not whole (`Rank.whole`), also writes the excerpts of the reads as they
# came, each source's as `Excerpt.lines` (every line names its record, for
# searching) to `runs/<ISO time>/<source with / as _>.md` (the
# directory made with `mkdir` without `-p`, so a name in use is never shared:
# `<ISO time>-1`, `-2`, ... up to 99 are tried next), each page after the
# first that holds an excerpt (`Rank.rest` with 99 pages at most,
# laws/NextBestAreInPages.bend; a page's reads resolved and merged as the
# printed ones are) to `page-<k>.md` beside them, `k` from 2, and `INDEX.md`
# (one line per such page: file, `next-best`, excerpt count, first and last
# ts; then one line per source: file, source, excerpt count, first and last
# ts) under `Store.home()`, and prints `Read.more` of the directory and of
# its name under `runs/`, which says how `episteme show` prints a run file
# (laws/ShowReadsRunFiles.bend); then a blank line
# and `Read.footer`, its wall time from the start of the command, and, when
# the log had batches the shards do not hold yet, the line `Packed.left` of
# how many (laws/QuestionsRunWhileIngestWrites.bend). With
# `--json` it prints one object `{"excerpts": [{"id", "source", "ts",
# "author", "paras": [[n, start, end, text]]}], "reads": [Read...]}` of the
# narrowed reads and their excerpts, and the footer on stderr; it writes no
# run files. It exits with `Read.code` of the reads. The eval and the
# telemetry line take the narrowed reads and their excerpts too: what a
# question printed.
#
# Why it is trusted: It is IO sequencing over
# laws/FilterHitsChosenSources.bend, laws/ChatFilterNamesAProject.bend,
# laws/SinceKeepsRecentShards.bend, laws/SinceDropsOldExcerpts.bend,
# laws/NoSinceChangesNothing.bend, laws/ResolveKeepsNamedParagraphs.bend,
# laws/MergeOrdersByTime.bend, laws/RecalledMeansOverlap.bend,
# laws/RequestAdmitsOnlyLabels.bend, laws/ReplyIsOkOrFailed.bend,
# laws/EveryShardIsRead.bend, laws/FailedReadsListed.bend,
# laws/ExcerptsFitBudget.bend, laws/AskingsArePassedOver.bend,
# laws/BestRankedArePrinted.bend, laws/NextBestAreInPages.bend,
# laws/NoticeAnswerTellsReads.bend, laws/DepthLimitsARankedRun.bend,
# laws/ExcerptsRenderAsText.bend and the store;
# `tests/serve.sh` checks, with a reader that ranks the run, the best ranked
# printed, all of it in the run files, the next best in a page, `show`
# printing a run file, a paragraph that holds the question passed over, a reader that tells its
# reads asked for none and a run's depth said by the flag or the settings, and `tests/smoke.sh` checks the
# refusal, the refusal when nothing is packed, an answer while the log is
# ahead of the shards, and a pool with no healthy instance, and `tests/live.sh` checks a run's excerpts, footer, run
# files and exit codes.
#
# Trusted, not proved: A question does not read a shard's file before the
# reads (`Store.light`): the shard
# stands in the run with its number, source and code points and no items,
# and telemetry takes its paragraph count from its source's sizes file.
# When every instance of the pool ranked the run, each reads by
# name and no request holds a shard's text, so after the reads `Ask.load`
# reads from their files exactly the shards whose read named labels
# (a failed read names none), and `Read.ordered`, `Excerpt.resolve` and the merge run on
# those; a shard that stays unread had no label to resolve, so the excerpts,
# the reads and the telemetry line are those of reading every file first.
# When some instance did not rank the run (it will be sent shard text),
# every shard of the run is read before the reads. An ingest may write while
# a question runs. A shard it goes on packing still begins with the
# paragraphs it had when the question found it, under the same labels, and the
# labels of any after those, of a later batch, are dropped (`Read.seen`); one
# of a source it packed again
# from shard 1 does not, and `Store.lit` answers None for it. Then the whole
# question is asked again, of the new shards, four times at most, and after that
# the read of such a shard is a failed one (`Read.gone`), named in the
# footer (laws/QuestionsRunWhileIngestWrites.bend); so is that of a shard
# whose file is missing or is no shard.
#
# Why it is trusted: It is IO sequencing; a ranked instance's request holds
# no shard text by laws/RankedReadNamesShard.bend, and resolving no labels
# keeps no paragraph (laws/ResolveKeepsNamedParagraphs.bend).
#
# Trusted, not proved: `episteme ask --since <date>` reads the value with
# `Filter.since.arg`, after `Filter.check` passes and before any other step; a
# refusal goes to stderr with exit 2. A since read narrows the run above in
# two places: the shards are those `Filter.recent(since, ...)` would keep of
# the filter's (`Ask.recent` keeps one when the latest record ts its source's
# sizes file holds is at or
# after the since, which is the same test, since some record of a shard is
# at or after a time exactly when its latest is), so
# only those are numbered, read and named, and the merged excerpts are
# `Filter.after(since, ...)` before they are delivered or written. Without
# `--since` the run is the one above (laws/NoSinceChangesNothing.bend), and
# `episteme eval` always runs without one.
#
# Why it is trusted: The latest-ts test equals `Filter.fresh` only because
# string order on `ts` is a total order, which no law here proves. Else it is
# argument passing and IO sequencing over
# laws/SinceKeepsRecentShards.bend, laws/SinceDropsOldExcerpts.bend and
# laws/NoSinceChangesNothing.bend and the run above; `tests/smoke.sh` checks a
# malformed value (exit 2), a since after every record (no shard read, no
# reader asked) and a since before them (the shards are read, and the dead
# pool exits 2).
#
# Trusted, not proved: `episteme ask --author <names>` names authors,
# `Filter.who` of the value, read in main.bend. They narrow the run above in
# two places: the run notice holds them (`Read.notice(names, question, who)`,
# laws/RunNoticeNamesShards.bend), so a reader that ranks the run fills its
# budget from their paragraphs, and the merged excerpts, after the since, are
# `Filter.by(who, ...)` before they are delivered or written, so no excerpt
# by another author is delivered whatever a reader returned
# (laws/AuthorKeepsNamedAuthors.bend). The shards read and the reads are
# those of the question without `--author`, its telemetry line names the
# authors and what it delivered, and without it
# the run is the one above (laws/NoAuthorChangesNothing.bend); `episteme
# eval` always runs without one.
#
# Why it is trusted: It is argument passing over
# laws/AuthorKeepsNamedAuthors.bend, laws/RunNoticeNamesShards.bend and
# laws/NoAuthorChangesNothing.bend and the run above.
#
# Trusted, not proved: `Ask.collect`, and so every question `ask`, `serve`
# and `eval` run (via "ask", "serve" and "eval"), appends one line,
# `Tele.line` of the run (laws/TelemetryLineOfARun.bend), to
# `telemetry.jsonl` under `Store.home()`, opened for append and written in
# one write: its ts is `now_iso` at the start of `Ask.collect`, its ms runs
# from then to the run's excerpts (delivery not counted), its code and
# refusal are the refusal's (exit 1 when nothing of the log is packed,
# with no shards; exit 2 when no reader is healthy, with no reads) or else
# `Read.code` of the reads and "", and its sources are every shard
# `Store.light` answers for the filter, before the since; the line is
# `Tele.line.with`, an unread shard's paragraph count the one its source's
# sizes file holds (laws/TelemetryLineOfARun.bend). A failed open or
# write is said on stderr (`episteme: telemetry: ...`) and the question goes
# on; telemetry never changes what a question answers or its exit code.
#
# Why it is trusted: It is one append over the pure line;
# `tests/smoke.sh` checks a refused question's line.
import Base
import ./shard.bend as S
import ./filter.bend as F
import ./excerpt.bend as E
import ./read.bend as Rd
import ./rank.bend as Rk
import ./echo.bend as Ec
import ./packed.bend as K
import ./store.bend as St
import ./pool.bend as Pl
import ./reader.bend as Rr
import ./telemetry.bend as T
import ezjson@1.5.0.0/src/value.bend as Value
import ezsys@0.4.0.0/main.bend as Sys

# the shards ss numbered num, num + 1, ... in order: one run reads shards
# of several sources, each numbered from 1, and a read names its shard by
# number
def Ask.number(ss: List<&2, S.Shard>, +num: U32) -> List<&2, S.Shard>:
  match ss:
    case Nil{}:
      []
    case Con{s, rest}:
      match s:
        case S.Shard{_n, items, sources, chars, frozen}:
          S.Shard{num, items, sources, chars, frozen} <> Ask.number(rest, U32.inc(num))

# the reader pool of the settings
def Ask.pool(cfg: St.Config) -> List<&2, St.Slot>:
  match cfg:
    case St.Config{_tokens, _per, pool, _budget, _depth}:
      pool

# how deep the settings say a run is sifted, if they say
def Ask.depth(cfg: St.Config) -> Maybe<&2, U32>:
  match cfg:
    case St.Config{_tokens, _per, _pool, _budget, depth}:
      depth

# the settings with the run's depth: the --depth flag's when it gave one,
# else their own (Read.deeper)
def Ask.deep(cfg: St.Config, flag: Maybe<&2, U32>) -> St.Config:
  match cfg:
    case St.Config{tokens, per, pool, budget, depth}:
      St.Config{tokens, per, pool, budget, Rd.Read.deeper(flag, depth)}

# url ahead of urls when it ranked the run
def Ask.ranked(ranked: Bool, url: String, urls: List<&2, String>) -> List<&2, String>:
  match ranked:
    case True{}:
      url <> urls
    case False{}:
      urls

# what a run's notices said: the instances that ranked the run, and what
# each instance told of the run's reads, in pool order
type Said is Data:  # noqa: L001 IO shell type: no law can import this module (foreign effects)
  Said{ranked: List<&2, String>, told: List<&2, Maybe<&2, List<&2, Rd.Read>>>}

# one instance's answer ahead of the others'
def Ask.said(heard: Rr.Heard, url: String, more: Said) -> Said:
  match heard more:
    case Rr.Heard{ranked, told} Said{urls, tolds}:
      Said{Ask.ranked(ranked, url, urls), told <> tolds}

# the run notice sent to every instance of the pool, in order; answers the
# instances that ranked the run and the reads each told
def Ask.notice(insts: List<&2, St.Slot>, +body: Value.Json, +names: List<&2, Rd.Name>) -> IO(Said):
  match insts:
    case Nil{}:
      IO.pure(Said, Said{[], []})
    case Con{inst, rest}:
      match inst:
        case St.Slot{+url, _n}:
          do IO<Said>:
            heard : Rr.Heard <- Rr.Reader.notice(url, body, names)
            more : Said <- Ask.notice(rest, body, names)
            return Ask.said(heard, url, more)

# a shard numbered num
def Ask.renum(sh: S.Shard, num: U32) -> S.Shard:
  match sh:
    case S.Shard{_n, items, sources, chars, frozen}:
      S.Shard{num, items, sources, chars, frozen}

# whether a read named any labels
def Ask.any(labels: List<&2, String>) -> Bool:
  match labels:
    case Nil{}:
      False{}
    case Con{_label, _rest}:
      True{}

# whether a shard is read now: every shard is wanted, or its read named
# labels
def Ask.wanted(every: Bool, labels: List<&2, String>) -> Bool:
  match every:
    case True{}:
      True{}
    case False{}:
      Ask.any(labels)

# a run's shards, and the numbers of those that were gone when they were read
type Loaded is Data:  # noqa: L001 IO shell type: no law can import this module (foreign effects)
  Loaded{hits: List<&2, S.Shard>, gone: List<&2, U32>}

# a shard ahead of the loaded ones
def Ask.load.put(sh: S.Shard, more: Loaded) -> Loaded:
  match more:
    case Loaded{hits, gone}:
      Loaded{sh <> hits, gone}

# the shard read, under its number in the run, ahead of the loaded ones; one
# that is gone stays unread and is counted among those
def Ask.load.got(got: Maybe<&2, S.Shard>, +sh: S.Shard, more: Loaded) -> Loaded:
  match got more:
    case Some{one} more:
      Ask.load.put(Ask.renum(one, Rd.Read.n(sh)), more)
    case None{} Loaded{hits, gone}:
      Loaded{sh <> hits, Rd.Read.n(sh) <> gone}

# the light's shard, the run's sh, read from its file when need, ahead of
# the loaded ones
def Ask.load.if(need: Bool, +sh: S.Shard, light: St.Light, more: Loaded) -> IO(Loaded):
  match need:
    case False{}:
      IO.pure(Loaded, Ask.load.put(sh, more))
    case True{}:
      do IO<Loaded>:
        got : Maybe<&2, S.Shard> <- St.Store.lit(light)
        return Ask.load.got(got, sh, more)

# the run's shards beside their lights, each read from its file now when
# every, else when its read in rs named labels
def Ask.load(
  ss: List<&2, S.Shard>,
  ls: List<&2, St.Light>,
  +every: Bool,
  +rs: List<&2, Rd.Read>
) -> IO(Loaded):
  match ss ls:
    case Con{+sh, rest} Con{light, more}:
      do IO<Loaded>:
        others : Loaded <- Ask.load(rest, more, every, rs)
        Ask.load.if(Ask.wanted(every, Rd.Read.labels(Rd.Read.find(Rd.Read.n(sh), rs))), sh, light, others)
    case _ _:
      IO.pure(Loaded, Loaded{[], []})

# whether every instance of the pool is among the urls that ranked the run
def Ask.every(insts: List<&2, St.Slot>, +ranked: List<&2, String>) -> Bool:
  match insts:
    case Nil{}:
      True{}
    case Con{inst, rest}:
      match inst:
        case St.Slot{url, _n}:
          Bool.and(Pl.Pool.ranked(ranked, url), Ask.every(rest, ranked))

# the reads, none when there are none
def Ask.named(got: Maybe<&2, List<&2, Rd.Read>>) -> List<&2, Rd.Read>:
  match got:
    case None{}:
      []
    case Some{rs}:
      rs

# a run's reads (None when no reader instance is healthy) beside its
# shards, those the excerpts need read from their files, and the numbers of
# those that were gone by then
type Reads is Data:  # noqa: L001 IO shell type: no law can import this module (foreign effects)
  Reads{got: Maybe<&2, List<&2, Rd.Read>>, hits: List<&2, S.Shard>, gone: List<&2, U32>}

# a run's reads beside its loaded shards
def Ask.beside(got: Maybe<&2, List<&2, Rd.Read>>, loaded: Loaded) -> Reads:
  match loaded:
    case Loaded{hits, gone}:
      Reads{got, hits, gone}

# loaded shards
def Ask.loaded(loaded: Loaded) -> List<&2, S.Shard>:
  match loaded:
    case Loaded{hits, _gone}:
      hits

# read the shards with the pool. When every instance ranked the run, each
# reads by name and needs no shard's text, so the unread shards are read
# from their files only afterwards, and only those whose read named labels;
# else every unread shard is read first
def Ask.read.by(
  ranked_all: Bool,
  +ss: List<&2, S.Shard>,
  ls: List<&2, St.Light>,
  +pool: List<&2, St.Slot>,
  +ranked: List<&2, String>,
  +names: List<&2, Rd.Name>,
  +question: String
) -> IO(Reads):
  match ranked_all:
    case True{}:
      do IO<Reads>:
        +got : Maybe<&2, List<&2, Rd.Read>> <- Pl.Pool.try(pool, ranked, names, ss, question)
        loaded : Loaded <- Ask.load(ss, ls, False{}, Ask.named(got))
        return Ask.beside(got, loaded)
    case False{}:
      do IO<Reads>:
        +loaded : Loaded <- Ask.load(ss, ls, True{}, [])
        got : Maybe<&2, List<&2, Rd.Read>> <- Pl.Pool.try(pool, ranked, names, Ask.loaded(loaded), question)
        return Ask.beside(got, loaded)

# a run's reads once its notices are answered: those an instance told there
# (Read.first), with no read asked of any reader and only the shards whose
# read named labels read from their files; else the pool's
def Ask.read.told(
  told: Maybe<&2, List<&2, Rd.Read>>,
  +ss: List<&2, S.Shard>,
  ls: List<&2, St.Light>,
  +pool: List<&2, St.Slot>,
  +ranked: List<&2, String>,
  +names: List<&2, Rd.Name>,
  +question: String
) -> IO(Reads):
  match told:
    case Some{+rs}:
      do IO<Reads>:
        loaded : Loaded <- Ask.load(ss, ls, False{}, rs)
        return Ask.beside(Some{rs}, loaded)
    case None{}:
      Ask.read.by(Ask.every(pool, ranked), ss, ls, pool, ranked, names, question)

# a run's reads by what its notices said
def Ask.read.said(
  said: Said,
  +ss: List<&2, S.Shard>,
  ls: List<&2, St.Light>,
  +pool: List<&2, St.Slot>,
  +names: List<&2, Rd.Name>,
  +question: String
) -> IO(Reads):
  match said:
    case Said{+ranked, told}:
      Ask.read.told(Rd.Read.first(told), ss, ls, pool, ranked, names, question)

# the reads of the shards, beside their lights; no reads,
# and no reader asked, when there are none; None when no reader instance is
# healthy
def Ask.read(
  +ss: List<&2, S.Shard>,
  ls: List<&2, St.Light>,
  +pool: List<&2, St.Slot>,
  +names: List<&2, Rd.Name>,
  +question: String,
  who: List<&2, String>,
  depth: Maybe<&2, U32>
) -> IO(Reads):
  match ss:
    case Nil{}:
      IO.pure(Reads, Reads{Some{[]}, [], []})
    case Con{_s, _rest}:
      do IO<Reads>:
        said : Said <- Ask.notice(pool, Rd.Read.announce(names, question, who, depth), names)
        Ask.read.said(said, ss, ls, pool, names, question)

# the shards of lights, in order
def Ask.shards(ls: List<&2, St.Light>) -> List<&2, S.Shard>:
  match ls:
    case Nil{}:
      []
    case Con{light, rest}:
      match light:
        case St.Light{shard, _paras, _dir, _swap, _last, _recs}:
          shard <> Ask.shards(rest)

# the paragraph counts of lights, in order
def Ask.counts(ls: List<&2, St.Light>) -> List<&2, Nat>:
  match ls:
    case Nil{}:
      []
    case Con{light, rest}:
      match light:
        case St.Light{_shard, paras, _dir, _swap, _last, _recs}:
          paras <> Ask.counts(rest)

# light ahead of rest when keep
def Ask.recent.if(keep: Bool, light: St.Light, rest: List<&2, St.Light>) -> List<&2, St.Light>:
  match keep:
    case True{}:
      light <> rest
    case False{}:
      rest

# the lights, in order, of shards whose latest record is at or after since
def Ask.recent.go(ls: List<&2, St.Light>, +since: String) -> List<&2, St.Light>:
  match ls:
    case Nil{}:
      []
    case Con{light, rest}:
      match light:
        case St.Light{shard, paras, dir, swap, +last, recs}:
          Ask.recent.if(String.is_ge(last, since), St.Light{shard, paras, dir, swap, last, recs},
            Ask.recent.go(rest, since))

# the lights a question with this since reads: all of them without one
def Ask.recent(since: Maybe<&2, String>, ls: List<&2, St.Light>) -> List<&2, St.Light>:
  match since:
    case None{}:
      ls
    case Some{+at}:
      Ask.recent.go(ls, at)

# write each source's excerpts to <source>.md under dir
def Ask.files(srcs: List<&2, String>, +dir: String, +xs: List<&2, E.Ex>) -> IO(Unit):
  match srcs:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{+src, rest}:
      do IO<Unit>:
        St.Store.put(dir ++ "/" ++ Rd.Read.file(src), E.Excerpt.lines(Rd.Read.of_source(src, xs)))
        Ask.files(rest, dir, xs)

# base for idx 0, else base-<idx>
def Ask.name(+base: String, +idx: U32) -> String:
  Bool.pick(String, U32.is_eq(idx, 0), base, base ++ "-" ++ U32.show(idx))

# True when mkdir made the directory
def Ask.made(res: Result<&1, &1, U32 & String, U32 & (String & String)>) -> Bool:
  match res:
    case Fail{_err}:
      False{}
    case Done{(code, _out)}:
      U32.is_eq(code, 0)

# the directory when it was made, else the next name
def Ask.claimed(made: Bool, dir: String, next: Unit -> IO(String)) -> IO(String):
  match made:
    case True{}:
      IO.pure(String, dir)
    case False{}:
      next(Unit{})

# the run directory at base, or base-<idx> for the first idx from 1 that is
# free: mkdir without -p claims it, so two runs in one instant never share
# one; tries at most 100 names
def Ask.claim(tries: Nat, +base: String, +idx: U32) -> IO(String):
  match tries:
    case 0n:
      St.Store.die(String, "no free run directory at " ++ base)
    case 1n+more:
      +dir = Ask.name(base, idx)
      do IO<String>:
        res : Result<&1, &1, U32 & String, U32 & (String & String)> <- Process.run("mkdir", [dir], "", 65536, 60000)
        Ask.claimed(Ask.made(res), dir, _u => Ask.claim(more, base, U32.inc(idx)))

# save a page's excerpts to its file under dir, nothing for a page that
# holds none
def Ask.page(empty: Bool, dir: String, k: Nat, xs: List<&2, E.Ex>) -> IO(Unit):
  match empty:
    case True{}:
      IO.pure(Unit, Unit{})
    case False{}:
      St.Store.put(dir ++ "/" ++ Rd.Read.page.file(k), E.Excerpt.render(xs))

# write the pages k, k + 1, ... to page-<k>.md under dir
def Ask.pages(pages: List<&2, List<&2, E.Ex>>, +dir: String, +k: Nat) -> IO(Unit):
  match pages:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{+xs, rest}:
      do IO<Unit>:
        Ask.page(List.is_empty(&2, E.Ex, xs), dir, k, xs)
        Ask.pages(rest, dir, 1n+k)

# INDEX.md of a run's files: a line per page after the first, then a line
# per source
def Ask.index(+all: List<&2, E.Ex>, pages: List<&2, List<&2, E.Ex>>) -> String:
  Rd.Read.index.pages(pages, 2n) ++ Rd.Read.index(Rd.Read.sources(all, []), all)

# write the excerpts to run files under runs/<now>/: each source's excerpts
# to <source>.md, the pages after the first to page-<k>.md and INDEX.md;
# answers Read.more of the directory. The files are written plainly
# (Store.put): the directory is this run's own and is named only after all
# of them are written
def Ask.spill(+xs: List<&2, E.Ex>, +pages: List<&2, List<&2, E.Ex>>) -> IO(String):
  do IO<String>:
    stamp : String <- Sys.time.now_iso()
    +runs : String <- St.Store.path("runs")
    St.Store.mkdir(runs)
    +dir : String <- Ask.claim(100n, runs ++ "/" ++ stamp, 0)
    St.Store.put(dir ++ "/INDEX.md", Ask.index(xs, pages))
    Ask.files(Rd.Read.sources(xs, []), dir, xs)
    Ask.pages(pages, dir, 2n)
    return Rd.Read.more(dir, String.drop(dir, 1n+String.length(runs)))

# print the excerpts; when the run is not whole, also write all the readers
# named to run files and print where
def Ask.deliver(whole: Bool, text: String, all: List<&2, E.Ex>, pages: List<&2, List<&2, E.Ex>>) -> IO(Unit):
  match whole:
    case True{}:
      IO.write(text)
    case False{}:
      do IO<Unit>:
        IO.write(text)
        more : String <- Ask.spill(all, pages)
        IO.print(more)

# print the run: one JSON object, the footer on stderr; or the excerpts,
# then the footer
def Ask.out(
  json: Bool,
  xs: List<&2, E.Ex>,
  +rs: List<&2, Rd.Read>,
  names: List<&2, Rd.Name>,
  +foot: String,
  all: List<&2, E.Ex>,
  whole: Bool,
  pages: List<&2, List<&2, E.Ex>>
) -> IO(Unit):
  match json:
    case True{}:
      do IO<Unit>:
        IO.print(Rd.Read.report(xs, rs, names))
        IO.print_err(foot)
    case False{}:
      do IO<Unit>:
        Ask.deliver(whole, E.Excerpt.render(xs), all, pages)
        IO.print("\n" ++ foot)

# a question's run before delivery: the excerpts it prints, merged in time
# order, its reads in shard order with only their printed labels, the run's
# shards' own names, how many labels the shards do not have, the excerpts
# of all the readers named, whether the run is whole (it prints them all),
# the excerpts of each page after the first, and how many of the log's
# batches the shards it read missed
type Got is Data:  # noqa: L001 IO shell type: no law can import this module (foreign effects)
  Got{xs: List<&2, E.Ex>, rs: List<&2, Rd.Read>, names: List<&2, Rd.Name>, unknown: U32,
    all: List<&2, E.Ex>, whole: Bool, pages: List<&2, List<&2, E.Ex>>, left: U32}

# excerpts of every shard merged, those before the since dropped and, when
# the question names authors, those by another author
def Ask.merged(
  lists: List<&2, List<&2, E.Ex>>,
  since: Maybe<&2, String>,
  who: List<&2, String>
) -> List<&2, E.Ex>:
  F.Filter.by(who, F.Filter.after(since, E.Excerpt.merge(lists)))

# one page's excerpts: those of its reads, merged
def Ask.paged.one(
  got: List<&2, List<&2, E.Ex>> & U32,
  since: Maybe<&2, String>,
  who: List<&2, String>
) -> List<&2, E.Ex>:
  (lists, _strays) = got
  Ask.merged(lists, since, who)

# each page's excerpts, the pages given as their reads
def Ask.paged(
  pages: List<&2, List<&2, Rd.Read>>,
  +hits: List<&2, S.Shard>,
  +since: Maybe<&2, String>,
  +who: List<&2, String>
) -> List<&2, List<&2, E.Ex>>:
  match pages:
    case Nil{}:
      []
    case Con{rs, rest}:
      Ask.paged.one(Rd.Read.excerpts(hits, rs), since, who) <> Ask.paged(rest, hits, since, who)

# the run of the narrowed reads' excerpts (near) and of the excerpts of the
# reads as they came (full), each merged, beside the narrowed reads, the
# shards' names and the pages after the first
def Ask.got(
  near: List<&2, List<&2, E.Ex>> & U32,
  full: List<&2, List<&2, E.Ex>> & U32,
  whole: Bool,
  +since: Maybe<&2, String>,
  +who: List<&2, String>,
  rs: List<&2, Rd.Read>,
  names: List<&2, Rd.Name>,
  pages: List<&2, List<&2, E.Ex>>
) -> Got:
  (lists, _strays) = near
  (every, unknown) = full
  Got{Ask.merged(lists, since, who), rs, names, unknown, Ask.merged(every, since, who), whole, pages, 0}

# the first source of a shard's sources, or ""
def Ask.source(srcs: List<&2, String>) -> String:
  match srcs:
    case Nil{}:
      ""
    case Con{src, _rest}:
      src

# each shard's own name, its source and number, in order
def Ask.names(ss: List<&2, S.Shard>) -> List<&2, Rd.Name>:
  match ss:
    case Nil{}:
      []
    case Con{s, rest}:
      match s:
        case S.Shard{n, _items, sources, _chars, _frozen}:
          Rd.Name{Ask.source(sources), n} <> Ask.names(rest)

# a line of its own, or nothing when it is ""
def Ask.foot.left(line: String) -> String:
  match line:
    case SNil{}:
      ""
    case SCon{ch, rest}:
      "\n" ++ SCon{ch, rest}

# a run's footer, and a last line saying how many of the log's batches the
# shards it read missed, when they missed any
def Ask.foot(rs: List<&2, Rd.Read>, names: List<&2, Rd.Name>, unknown: U32, ms: Nat, left: U32) -> String:
  Rd.Read.footer(rs, names, unknown, ms) ++ Ask.foot.left(K.Packed.left(left))

# the run after its reads, printed with the footer; answers the exit code
def Ask.done(got: Got, json: Bool, +t0: Nat) -> IO(U32):
  match got:
    case Got{xs, +rs, +names, unknown, all, whole, pages, left}:
      do IO<U32>:
        t1 : Nat <- IO.now()
        Ask.out(json, xs, rs, names, Ask.foot(rs, names, unknown, Nat.sub(t1, t0), left), all, whole, pages)
        return Rd.Read.code(rs)

# why a run did not happen, and the exit code `ask` stops with
type Refusal is Data:  # noqa: L001 IO shell type: no law can import this module (foreign effects)
  Refusal{code: U32, why: String}

# the run of the reads rs: the reads narrowed to their printed labels
# (Rank.narrow, for the budget), their excerpts, those of rs as they came
# and those of each page after the first (Rank.rest, at most 99 pages)
def Ask.cut(
  +hits: List<&2, S.Shard>,
  +rs: List<&2, Rd.Read>,
  +items: List<&2, Rk.Item>,
  +budget: U32,
  +per: U32,
  +since: Maybe<&2, String>,
  +who: List<&2, String>,
  names: List<&2, Rd.Name>
) -> Got:
  +near = Rk.Rank.narrow(rs, items, budget, per)
  Ask.got(Rd.Read.excerpts(hits, near), Rd.Read.excerpts(hits, rs),
    Rk.Rank.whole(items, budget, per), since, who, near, names,
    Ask.paged(Rk.Rank.rest(rs, items, 99n, budget, per), hits, since, who))

# the run when the reads came back, else the refusal and its exit code 2
def Ask.came(
  got: Maybe<&2, List<&2, Rd.Read>>,
  +hits: List<&2, S.Shard>,
  cfg: St.Config,
  since: Maybe<&2, String>,
  who: List<&2, String>,
  names: List<&2, Rd.Name>
) -> Result<&2, &2, Refusal, Got>:
  match got cfg:
    case None{} _:
      Fail{Refusal{2, Pl.Pool.none()}}
    case Some{got} St.Config{_tokens, per, _pool, budget, _depth}:
      +rs = Rd.Read.ordered(hits, got)
      Done{Ask.cut(hits, rs, Rk.Rank.items(hits, rs), budget, per, since, who, names)}

# a question's run or refusal beside what telemetry needs of it: every
# shard the filter hits, the shards it read, numbered for the run, and
# their own names
type Ran is Data:  # noqa: L001 IO shell type: no law can import this module (foreign effects)
  Ran{all: List<&2, S.Shard>, ap: List<&2, Nat>, hits: List<&2, S.Shard>, hp: List<&2, Nat>,
    names: List<&2, Rd.Name>, res: Result<&2, &2, Refusal, Got>}

# the run of reads that came back beside what telemetry needs
def Ask.ran(
  reads: Reads,
  all: List<&2, S.Shard>,
  ap: List<&2, Nat>,
  hp: List<&2, Nat>,
  cfg: St.Config,
  since: Maybe<&2, String>,
  who: List<&2, String>,
  +names: List<&2, Rd.Name>
) -> Ran:
  match reads:
    case Reads{got, +hits, _gone}:
      Ran{all, ap, hits, hp, names, Ask.came(got, hits, cfg, since, who, names)}

# the reads rs of the shards, one per shard in the shards' order, with the
# earlier askings of the question passed over
def Ask.passed.got(
  got: Maybe<&2, List<&2, Rd.Read>>,
  +hits: List<&2, S.Shard>,
  question: String
) -> Maybe<&2, List<&2, Rd.Read>>:
  match got:
    case None{}:
      None{}
    case Some{rs}:
      Some{Ec.Echo.reads(Ec.Echo.words(question), Rd.Read.ordered(hits, rs), hits)}

# a run's reads with the earlier askings of its question passed over
# (laws/AskingsArePassedOver.bend): a label whose paragraph holds the
# question is from here on as if no reader had named it, so it is not
# ranked, printed, filed or counted in the telemetry
def Ask.passed(reads: Reads, question: String) -> Reads:
  match reads:
    case Reads{got, +hits, gone}:
      Reads{Ask.passed.got(got, hits, question), hits, gone}

# a run's reads as of when it began: without the labels of what came into
# its shards since, and those of shards that were gone failed
def Ask.held.got(
  got: Maybe<&2, List<&2, Rd.Read>>,
  grown: List<&2, Rd.Grown>,
  gone: List<&2, U32>
) -> Maybe<&2, List<&2, Rd.Read>>:
  match got:
    case None{}:
      None{}
    case Some{rs}:
      Some{Rd.Read.gone(Rd.Read.seen(rs, grown), gone)}

# a run's reads as of when it began, ps the paragraph counts its shards had
# then (laws/QuestionsRunWhileIngestWrites.bend)
def Ask.held(reads: Reads, ps: List<&2, Nat>) -> Reads:
  match reads:
    case Reads{got, +hits, +gone}:
      Reads{Ask.held.got(got, Rd.Read.grown(hits, ps), gone), hits, gone}

# whether shards were gone when a run went to read them
def Ask.gone(reads: Reads) -> Bool:
  match reads:
    case Reads{_got, _hits, gone}:
      Bool.not(List.is_empty(&2, U32, gone))

# one asking of a question: whether shards of its run were gone, and the run
type Tried is Data:  # noqa: L001 IO shell type: no law can import this module (foreign effects)
  Tried{gone: Bool, ran: Ran}

# a question asked once over the shards the filter hits
def Ask.once(
  +cap: U32,
  +cfg: St.Config,
  +filter: List<&2, F.Sel>,
  +since: Maybe<&2, String>,
  +who: List<&2, String>,
  +question: String
) -> IO(Tried):
  do IO<Tried>:
    +ls : List<&2, St.Light> <- St.Store.light(cap, filter)
    +kept : List<&2, St.Light> = Ask.recent(since, ls)
    +ss : List<&2, S.Shard> = Ask.shards(kept)
    +names : List<&2, Rd.Name> = Ask.names(ss)
    +reads : Reads <- Ask.read(Ask.number(ss, 1), kept, Ask.pool(cfg), names, question, who, Ask.depth(cfg))
    +ps : List<&2, Nat> = Ask.counts(kept)
    return Tried{Ask.gone(reads), Ask.ran(Ask.passed(Ask.held(reads, ps), question), Ask.shards(ls), Ask.counts(ls),
      ps, cfg, since, who, names)}

# the run of an asking
def Ask.ran.of(tried: Tried) -> Ran:
  match tried:
    case Tried{_gone, ran}:
      ran

# the run of an asking, or what follows when shards of it were gone
def Ask.kept(tried: Tried, next: Unit -> IO(Ran)) -> IO(Ran):
  match tried:
    case Tried{gone, ran}:
      match gone:
        case False{}:
          IO.pure(Ran, ran)
        case True{}:
          next(Unit{})

# a question asked again from the start when a source it read was packed
# again from shard 1 before its paragraphs were read
# (laws/QuestionsRunWhileIngestWrites.bend), again times at most; after
# that the reads of those shards are failed ones
def Ask.reads(
  again: Nat,
  +cap: U32,
  +cfg: St.Config,
  +filter: List<&2, F.Sel>,
  +since: Maybe<&2, String>,
  +who: List<&2, String>,
  +question: String
) -> IO(Ran):
  match again:
    case 0n:
      do IO<Ran>:
        tried : Tried <- Ask.once(cap, cfg, filter, since, who, question)
        return Ask.ran.of(tried)
    case 1n+more:
      do IO<Ran>:
        tried : Tried <- Ask.once(cap, cfg, filter, since, who, question)
        Ask.kept(tried, _u => Ask.reads(more, cap, cfg, filter, since, who, question))

# the run of a question, or its refusal with exit 1 when nothing of the log
# is packed at the shard size
def Ask.reads.if(
  ready: Result<&2, &2, String, U32>,
  +cap: U32,
  +cfg: St.Config,
  +filter: List<&2, F.Sel>,
  +since: Maybe<&2, String>,
  +who: List<&2, String>,
  +question: String
) -> IO(Ran):
  match ready:
    case Fail{why}:
      IO.pure(Ran, Ran{[], [], [], [], [], Fail{Refusal{1, why}}})
    case Done{_left}:
      Ask.reads(4n, cap, cfg, filter, since, who, question)

# how many of the log's batches a read that goes on misses
def Ask.left(ready: Result<&2, &2, String, U32>) -> U32:
  match ready:
    case Fail{_why}:
      0
    case Done{left}:
      left

# a run that missed the log's last left batches
def Ask.missing(res: Result<&2, &2, Refusal, Got>, left: U32) -> Result<&2, &2, Refusal, Got>:
  match res:
    case Fail{r}:
      Fail{r}
    case Done{Got{xs, rs, names, unknown, all, whole, pages, _left}}:
      Done{Got{xs, rs, names, unknown, all, whole, pages, left}}

# a result's exit code: its refusal's, else Read.code of its reads
def Ask.code(res: Result<&2, &2, Refusal, Got>) -> U32:
  match res:
    case Fail{Refusal{code, _why}}:
      code
    case Done{Got{_xs, rs, _names, _unknown, _all, _whole, _pages, _left}}:
      Rd.Read.code(rs)

# a result's refusal, or ""
def Ask.why(res: Result<&2, &2, Refusal, Got>) -> String:
  match res:
    case Fail{Refusal{_code, why}}:
      why
    case Done{_got}:
      ""

# a result's reads, or none
def Ask.rs(res: Result<&2, &2, Refusal, Got>) -> List<&2, Rd.Read>:
  match res:
    case Fail{_r}:
      []
    case Done{Got{_xs, rs, _names, _unknown, _all, _whole, _pages, _left}}:
      rs

# a result's excerpts, or none
def Ask.xs(res: Result<&2, &2, Refusal, Got>) -> List<&2, E.Ex>:
  match res:
    case Fail{_r}:
      []
    case Done{Got{xs, _rs, _names, _unknown, _all, _whole, _pages, _left}}:
      xs

# a failed telemetry write on stderr
def Ask.tele.err(res: Result<&1, &1, U32 & String, Unit>, +path: String) -> IO(Unit):
  match res:
    case Fail{(code, why)}:
      IO.print_err("episteme: telemetry: " ++ Sys.err.os(code, why, path))
    case Done{_x}:
      IO.pure(Unit, Unit{})

# a write of a telemetry line, closed; a failure is said on stderr and
# never stops the question
def Ask.wrote(pair: File & Result<&1, &1, U32 & String, Unit>, +path: String) -> IO(Unit):
  match pair:
    case (handle, res):
      do IO<Unit>:
        File.close(handle)
        Ask.tele.err(res, path)

# the line appended to the open telemetry file, or the failed open said
def Ask.opened(res: Result<&1, &1, U32 & String, File>, +line: String, +path: String) -> IO(Unit):
  match res:
    case Fail{(code, why)}:
      IO.print_err("episteme: telemetry: " ++ Sys.err.os(code, why, path))
    case Done{handle}:
      do IO<Unit>:
        pair : File & Result<&1, &1, U32 & String, Unit> <- File.write(handle, line ++ "\n")
        Ask.wrote(pair, path)

# append a line to telemetry.jsonl under the store, in one write
def Ask.tele(+line: String) -> IO(Unit):
  do IO<Unit>:
    +path : String <- St.Store.path("telemetry.jsonl")
    res : Result<&1, &1, U32 & String, File> <- File.open(path, "a")
    Ask.opened(res, line, path)

# the run's result after its telemetry line
def Ask.logged(
  ran: Ran,
  ts: String,
  via: String,
  question: String,
  filter: List<&2, F.Sel>,
  since: Maybe<&2, String>,
  who: List<&2, String>,
  ms: Nat
) -> IO(Result<&2, &2, Refusal, Got>):
  match ran:
    case Ran{all, ap, hits, hp, names, +res}:
      do IO<Result<&2, &2, Refusal, Got>>:
        Ask.tele(T.Tele.line.with(
          T.Asked{ts, via, question, filter, since, who, ms, Ask.code(res), Ask.why(res)},
          all, ap, hits, hp, names, Ask.rs(res), Ask.xs(res)))
        return res

# a question over the shards a passed filter hits, with the settings cfg:
# refused (exit 1) when nothing of the log is packed (reads never write),
# else read the shards the filter hits that hold a record at or after the
# since with the pool, refused (exit 2) when no reader instance is healthy,
# resolve each read, merge and drop the excerpts before the since; delivers
# nothing, so `ask`, `serve` and the eval share it, each naming itself as
# via in the telemetry line every question appends
def Ask.collect(
  +via: String,
  +cfg: St.Config,
  +filter: List<&2, F.Sel>,
  +since: Maybe<&2, String>,
  +who: List<&2, String>,
  +question: String
) -> IO(Result<&2, &2, Refusal, Got>):
  do IO<Result<&2, &2, Refusal, Got>>:
    ts : String <- Sys.time.now_iso()
    t0 : Nat <- IO.now()
    +cap : U32 <- St.Store.cap(cfg)
    +ready : Result<&2, &2, String, U32> <- St.Store.ready(cap)
    ran : Ran <- Ask.reads.if(ready, cap, cfg, filter, since, who, question)
    t1 : Nat <- IO.now()
    res : Result<&2, &2, Refusal, Got> <- Ask.logged(ran, ts, via, question, filter, since, who, Nat.sub(t1, t0))
    return Ask.missing(res, Ask.left(ready))

# the run, or stop with its refusal: exit 1 through the store (which frees
# an ingest's lock), else with its code
def Ask.gathered(res: Result<&2, &2, Refusal, Got>) -> IO(Got):
  match res:
    case Done{got}:
      IO.pure(Got, got)
    case Fail{Refusal{+code, +why}}:
      Bool.pick(IO(Got), U32.is_eq(code, 1), St.Store.die(Got, why),
        IO.die(Got, code, "episteme: " ++ why))

# Ask.collect, stopping with its refusal
def Ask.gather(
  +via: String,
  +cfg: St.Config,
  +filter: List<&2, F.Sel>,
  +since: Maybe<&2, String>,
  +who: List<&2, String>,
  +question: String
) -> IO(Got):
  do IO<Got>:
    res : Result<&2, &2, Refusal, Got> <- Ask.collect(via, cfg, filter, since, who, question)
    Ask.gathered(res)

# a question over the shards a passed filter hits, from the since on, by
# the authors named
def Ask.go(
  +filter: List<&2, F.Sel>,
  +since: Maybe<&2, String>,
  +who: List<&2, String>,
  +question: String,
  +json: Bool,
  depth: Maybe<&2, U32>
) -> IO(U32):
  do IO<U32>:
    +t0 : Nat <- IO.now()
    cfg : St.Config <- St.Store.config()
    got : Got <- Ask.gather("ask", Ask.deep(cfg, depth), filter, since, who, question)
    Ask.done(got, json, t0)

# the refusal on stderr and exit 2
def Ask.refuse(why: String) -> IO(U32):
  do IO<U32>:
    IO.print_err("episteme: " ++ why)
    return 2

# the question asked when the --depth value read, else its refusal
def Ask.sized(
  res: Result<&2, &2, String, Maybe<&2, U32>>,
  +filter: List<&2, F.Sel>,
  +since: Maybe<&2, String>,
  +who: List<&2, String>,
  +question: String,
  +json: Bool
) -> IO(U32):
  match res:
    case Fail{why}:
      Ask.refuse(why)
    case Done{depth}:
      Ask.go(filter, since, who, question, json, depth)

# the question asked when the --since value read, else its refusal
def Ask.dated(
  res: Result<&2, &2, String, Maybe<&2, String>>,
  +filter: List<&2, F.Sel>,
  +who: List<&2, String>,
  +question: String,
  +json: Bool,
  depth: Maybe<&2, String>
) -> IO(U32):
  match res:
    case Fail{why}:
      Ask.refuse(why)
    case Done{+since}:
      Ask.sized(Rd.Read.depth.arg(depth), filter, since, who, question, json)

# the --since value read when the check passed, else the refusal and exit 2
def Ask.checked(
  res: Result<&2, &2, String, Unit>,
  +filter: List<&2, F.Sel>,
  since: Maybe<&2, String>,
  +who: List<&2, String>,
  +question: String,
  +json: Bool,
  depth: Maybe<&2, String>
) -> IO(U32):
  match res:
    case Fail{why}:
      Ask.refuse(why)
    case Done{_u}:
      Ask.dated(F.Filter.since.arg(since), filter, who, question, json, depth)

# ask a question: refused with exit 2 when the filter, the --since value or
# the --depth value is, else read every shard the filter hits that holds a
# record at or after the since, and deliver the excerpts by the authors named
# (by any author when none is); the readers are told the run's depth when the
# flag or the settings say one (laws/DepthLimitsARankedRun.bend); answers the
# exit code, 1 when a read failed
def Ask.run(
  +refs: List<&2, F.Refusal>,
  +filter: List<&2, F.Sel>,
  since: Maybe<&2, String>,
  +who: List<&2, String>,
  +question: String,
  +json: Bool,
  depth: Maybe<&2, String>
) -> IO(U32):
  Ask.checked(F.Filter.check(refs, filter), filter, since, who, question, json, depth)

# --- for the server ---

# the excerpts; when the run is not whole, also where all the readers named
# were written, and their INDEX.md
def Ask.text(
  whole: Bool,
  text: String,
  +all: List<&2, E.Ex>,
  +pages: List<&2, List<&2, E.Ex>>
) -> IO(String):
  match whole:
    case True{}:
      IO.pure(String, text)
    case False{}:
      do IO<String>:
        more : String <- Ask.spill(all, pages)
        return String.concat([text, more, "\n\n", Ask.index(all, pages)])

# a run delivered as text: the excerpts (or where they were written), a
# blank line and the footer
def Ask.told(got: Got, +t0: Nat) -> IO(String):
  match got:
    case Got{xs, +rs, +names, unknown, all, whole, pages, left}:
      do IO<String>:
        body : String <- Ask.text(whole, E.Excerpt.render(xs), all, pages)
        t1 : Nat <- IO.now()
        return body ++ "\n" ++ Ask.foot(rs, names, unknown, Nat.sub(t1, t0), left)

# the run as text, or its refusal
def Ask.reply(res: Result<&2, &2, Refusal, Got>, +t0: Nat) -> IO(Result<&2, &2, String, String>):
  match res:
    case Fail{Refusal{_code, why}}:
      IO.pure(Result<&2, &2, String, String>, Fail{why})
    case Done{got}:
      do IO<Result<&2, &2, String, String>>:
        text : String <- Ask.told(got, t0)
        return Done{text}

# a question whose since and depth values read, from the since on and to
# the depth
def Ask.answer.sized(
  res: Result<&2, &2, String, Maybe<&2, U32>>,
  +filter: List<&2, F.Sel>,
  +since: Maybe<&2, String>,
  +who: List<&2, String>,
  +question: String
) -> IO(Result<&2, &2, String, String>):
  match res:
    case Fail{why}:
      IO.pure(Result<&2, &2, String, String>, Fail{why})
    case Done{depth}:
      do IO<Result<&2, &2, String, String>>:
        +t0 : Nat <- IO.now()
        cfg : St.Config <- St.Store.config()
        got : Result<&2, &2, Refusal, Got> <- Ask.collect("serve", Ask.deep(cfg, depth), filter, since, who,
          question)
        Ask.reply(got, t0)

# a question whose since value read, once its depth value is read
def Ask.answer.dated(
  res: Result<&2, &2, String, Maybe<&2, String>>,
  +filter: List<&2, F.Sel>,
  +who: List<&2, String>,
  +question: String,
  depth: Maybe<&2, String>
) -> IO(Result<&2, &2, String, String>):
  match res:
    case Fail{why}:
      IO.pure(Result<&2, &2, String, String>, Fail{why})
    case Done{+since}:
      Ask.answer.sized(Rd.Read.depth.arg(depth), filter, since, who, question)

# a question over a filter that passed its check, answered as text rather
# than printed: the excerpts and footer `ask` prints, or a refusal (a
# malformed since or depth, nothing packed, no healthy reader) that
# `ask` would stop with; the readers are told the run's depth as `ask`
# tells them (laws/DepthLimitsARankedRun.bend)
def Ask.answer(
  +filter: List<&2, F.Sel>,
  since: Maybe<&2, String>,
  +who: List<&2, String>,
  +question: String,
  depth: Maybe<&2, String>
) -> IO(Result<&2, &2, String, String>):
  Ask.answer.dated(F.Filter.since.arg(since), filter, who, question, depth)
