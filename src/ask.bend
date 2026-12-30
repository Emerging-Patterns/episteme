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
# the configured pool the run notice `Read.dated(names, question, who,
# depth, since)` (the run's shards' own names in run order, the authors the
# question names, the run's depth when `--depth` or the settings'
# `depth_tokens` says one, and the since; `Reader.notice`,
# laws/RunNoticeNamesShards.bend, laws/DepthLimitsARankedRun.bend,
# laws/FilterComesBeforeTheBudget.bend). When an instance's answer told the run's
# reads (`Read.first` of each answer's `Read.told`,
# laws/NoticeAnswerTellsReads.bend) those are the run's reads, no read is
# asked of any reader, and only the shards whose read named labels are read
# from their files; else `Pool.try` reads them with the
# instances of the pool that did not say they could not rank the run
# (`Read.heard`, laws/UnrankedRunIsSaid.bend), by name on those whose answer
# was ranked
# (laws/RankedReadNamesShard.bend). Each shard's read (`Read.ordered`, shard order,
# laws/EveryShardIsRead.bend) is narrowed (`Answer.of`) to the labels the
# since and the authors ask for (`Answer.only`,
# laws/FilterComesBeforeTheBudget.bend), and those to its printed ones
# (`Rank.narrow` of `Rank.items` for `budget_tokens` and `chars_per_token`,
# laws/BestRankedArePrinted.bend), and resolved with `Excerpt.resolve` on them
# (laws/ReplyIsOkOrFailed.bend), and the per-shard lists go to `Excerpt.merge`
# in that order; the reads before the budget are resolved and merged the same
# way, and the count of unknown labels is theirs. Without `--json` it prints
# `Excerpt.render` of the narrowed reads' merged excerpts and, when the run
# is not whole (`Rank.whole`), also writes the excerpts of the reads before
# the budget, each source's as `Excerpt.lines` (every line names its record, for
# searching) to `runs/<ISO time>/<source with / as _>.md`, sources whose names
# are then one in one file (laws/RunFilesHoldEverySource.bend; the
# directory made with `mkdir` without `-p`, so a name in use is never shared:
# `<ISO time>-1`, `-2`, ... up to 99 are tried next; when they can't be
# written the answer is printed all the same, with why in their place, and
# the exit code is 1, laws/AnswerOutlivesItsRunFiles.bend), each page after the
# first that holds an excerpt (`Rank.rest` with 99 pages at most,
# laws/NextBestAreInPages.bend; a page's reads resolved and merged as the
# printed ones are) to `page-<k>.md` beside them, `k` from 2, and `INDEX.md`
# (one line per such page: file, `next-best`, excerpt count, first and last
# ts; then one line per source: file, source, excerpt count, first and last
# ts) under `Store.home()`, and prints `Read.more` of the directory and of
# its name under `runs/`, which says how `episteme show` prints a run file
# (laws/ShowReadsRunFiles.bend); then a blank line
# and `Read.footer`, its wall time from the start of the command, the line
# `Answer.left` of how many labels the since and the authors left out, when
# some were, the line `Filter.unmet.line` of the parts of the filter that
# select no source, when some do not (laws/FilterSaysWhatItMissed.bend), and,
# when the log had batches the shards do not hold yet, the line `Packed.left`
# of how many (laws/QuestionsRunWhileIngestWrites.bend). With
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
# laws/FilterComesBeforeTheBudget.bend, laws/NoSinceChangesNothing.bend,
# laws/ResolveKeepsNamedParagraphs.bend,
# laws/MergeOrdersByTime.bend, laws/RecalledMeansOverlap.bend,
# laws/RequestAdmitsOnlyLabels.bend, laws/ReplyIsOkOrFailed.bend,
# laws/EveryShardIsRead.bend, laws/FailedReadsListed.bend,
# laws/ExcerptsFitBudget.bend, laws/AskingsArePassedOver.bend,
# laws/BestRankedArePrinted.bend, laws/NextBestAreInPages.bend,
# laws/NoticeAnswerTellsReads.bend, laws/DepthLimitsARankedRun.bend,
# laws/UnrankedRunIsSaid.bend, laws/ExcerptsRenderAsText.bend and the store;
# `tests/serve.sh` checks, with a reader that ranks the run, the best ranked
# printed, all of it in the run files, the next best in a page, `show`
# printing a run file, a paragraph that holds the question passed over, a reader that tells its
# reads asked for none, a run's depth said by the flag or the settings, a
# reader that cannot rank the run asked again and refused, one that ranks no
# run and names too much, and a reader's note, and `tests/smoke.sh` checks the
# refusal, the refusal when nothing is packed, an answer while the log is
# ahead of the shards, and a pool with no healthy instance, and `tests/live.sh` checks a run's excerpts, footer, run
# files and exit codes.
#
# Trusted, not proved: no read is asked of an instance whose answer to the
# notice was `Broke`. When the instances left give no reads, those that
# broke are asked for their health: with one of them up the question is
# asked once more from the start (`Ask.kept`), and when it ends so again it
# is refused, `Read.refusal`, exit 2; with none up it is refused at once.
#
# Why it is trusted: It is IO sequencing over laws/UnrankedRunIsSaid.bend.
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
# labels of any after those, of a later batch, are dropped (`Read.without`); one
# of a source it packed again
# from shard 1 does not, and `Store.lits` answers None for it. Then the whole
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
# only those are numbered, read and named; and of the labels their readers
# name those of a record before the since are left out before the budget is
# spent (`Answer.only`, laws/FilterComesBeforeTheBudget.bend). The run
# notice holds the since, so that a reader that ranks the run spends its own
# depth on what is asked for too; one that does not know the field names the
# others as well, and the footer says how many were left out. Without
# `--since` the run is the one above (laws/NoSinceChangesNothing.bend), and
# `episteme eval` always runs without one.
#
# Why it is trusted: The latest-ts test equals `Filter.fresh` only because
# string order on `ts` is a total order, which no law here proves. Else it is
# argument passing and IO sequencing over
# laws/SinceKeepsRecentShards.bend, laws/SinceDropsOldExcerpts.bend,
# laws/FilterComesBeforeTheBudget.bend and
# laws/NoSinceChangesNothing.bend and the run above; `tests/serve.sh` checks a
# since that a reader is told, and one a reader does not know; `tests/smoke.sh` checks a
# malformed value (exit 2), a since after every record (no shard read, no
# reader asked) and a since before them (the shards are read, and the dead
# pool exits 2).
#
# Trusted, not proved: `episteme ask --author <names>` names authors,
# `Filter.who` of the value, read in main.bend. They narrow the run above in
# two places: the run notice holds them (`Read.notice(names, question, who)`,
# laws/RunNoticeNamesShards.bend), so a reader that ranks the run fills its
# budget from their paragraphs, and of the labels the readers name those of
# another author's record are left out before the budget is spent, with those
# the since leaves out, so no excerpt
# by another author is delivered whatever a reader returned
# (laws/AuthorKeepsNamedAuthors.bend). The shards read are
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
# one write, a line feed ahead when the file does not end with one
# (`Tele.gap`: a power loss in a write leaves half a line): its ts is
# `now_iso` at the start of `Ask.collect`, its ms runs from then to the
# run's excerpts (delivery not counted), its code and refusal are the
# refusal's (exit 1 when nothing of the log is packed,
# with no shards; exit 2 when no reader is healthy or none could rank the
# run, with no reads) or else
# `Read.code` of the reads and "", and its sources are every shard
# `Store.light` answers for the filter, before the since; the line is
# `Tele.line.with`, an unread shard's paragraph count the one its source's
# sizes file holds (laws/TelemetryLineOfARun.bend). A failed open or
# write is said on stderr (`episteme: telemetry: ...`) and the question goes
# on; telemetry never changes what a question answers or its exit code.
#
# Why it is trusted: It is one append over the pure line;
# `tests/smoke.sh` checks a refused question's line, and those of
# questions asked after a line that was cut short.
import Base
import ./shard.bend as S
import ./filter.bend as F
import ./excerpt.bend as E
import ./read.bend as Rd
import ./answer.bend as An
import ./echo.bend as Ec
import ./missing.bend as M
import ./packed.bend as K
import ./store.bend as St
import ./pool.bend as Pl
import ./reader.bend as Rr
import ./telemetry.bend as T
import ezjson@1.6.0.0/src/value.bend as Value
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

# what a run's notices said: the instances its shards are read with when no
# reads were told (all but those that could not rank the run), the urls of
# those that ranked it, the ones that could not and why, the reads each told,
# and what was said beside them (Read.aside.first)
type Said is Data:  # noqa: L001 IO shell type: no law can import this module (foreign effects)
  Said{pool: List<&2, St.Slot>, ranked: List<&2, String>, broke: List<&2, Rd.Unread>,
    told: List<&2, Maybe<&2, List<&2, Rd.Read>>>, aside: Rd.Aside}

# one instance's answer ahead of the others' (laws/UnrankedRunIsSaid.bend)
def Ask.said(heard: Rd.Heard, inst: St.Slot, +url: String, more: Said) -> Said:
  match heard more:
    case Rd.Ranked{+told, aside} Said{pool, urls, broke, +tolds, later}:
      Said{inst <> pool, url <> urls, broke, told <> tolds, Rd.Read.aside.first(told, tolds, aside, later)}
    case Rd.Alone{} Said{pool, urls, broke, tolds, later}:
      Said{inst <> pool, urls, broke, tolds, later}
    case Rd.Broke{why} Said{pool, urls, broke, tolds, later}:
      Said{pool, urls, Rd.Unread{url, why} <> broke, tolds, later}

# the run notice sent to every instance of the pool, in order; answers what
# they said
def Ask.notice(insts: List<&2, St.Slot>, +body: Value.Json, +names: List<&2, Rd.Name>) -> IO(Said):
  match insts:
    case Nil{}:
      IO.pure(Said, Said{[], [], [], [], Rd.Read.aside.none()})
    case Con{+inst, rest}:
      match inst:
        case St.Slot{+url, _n}:
          do IO<Said>:
            heard : Rd.Heard <- Rr.Reader.notice(url, body, names)
            more : Said <- Ask.notice(rest, body, names)
            return Ask.said(heard, inst, url, more)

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

# whether each shard of the run, beside its read, is read from its file:
# every one, or those whose read named labels
def Ask.load.wants(xs: List<&2, Rd.Read.Beside()>, +every: Bool) -> List<&2, Bool>:
  match xs:
    case Nil{}:
      []
    case Con{(_sh, got), rest}:
      Ask.wanted(every, Rd.Read.labels(got)) <> Ask.load.wants(rest, every)

# the lights of the shards that are read
def Ask.load.lights(wants: List<&2, Bool>, ls: List<&2, St.Light>) -> List<&2, St.Light>:
  match wants ls:
    case Con{True{}, more} Con{light, rest}:
      light <> Ask.load.lights(more, rest)
    case Con{False{}, more} Con{_light, rest}:
      Ask.load.lights(more, rest)
    case _ _:
      []

# the run's shards, those that are read with what gots, theirs in order, holds
def Ask.load.all(
  wants: List<&2, Bool>,
  ss: List<&2, S.Shard>,
  gots: List<&2, Maybe<&2, S.Shard>>
) -> Loaded:
  match wants ss gots:
    case Con{True{}, more} Con{sh, rest} Con{got, others}:
      Ask.load.got(got, sh, Ask.load.all(more, rest, others))
    case Con{False{}, more} Con{sh, rest} gots:
      Ask.load.put(sh, Ask.load.all(more, rest, gots))
    case _ _ _:
      Loaded{[], []}

# the run's shards beside their lights, read from their files now when
# every, else those whose read in rs named labels
def Ask.load(
  +ss: List<&2, S.Shard>,
  ls: List<&2, St.Light>,
  every: Bool,
  rs: List<&2, Rd.Read>
) -> IO(Loaded):
  +wants = Ask.load.wants(Rd.Read.beside(ss, rs), every)
  do IO<Loaded>:
    gots : List<&2, Maybe<&2, S.Shard>> <- St.Store.lits(Ask.load.lights(wants, ls))
    return Ask.load.all(wants, ss, gots)

# whether every instance of the pool is among the urls that ranked the run
def Ask.every(insts: List<&2, St.Slot>, +ranked: List<&2, String>) -> Bool:
  match insts:
    case Nil{}:
      True{}
    case Con{inst, rest}:
      match inst:
        case St.Slot{url, _n}:
          Bool.and(Pl.Pool.ranked(ranked, url), Ask.every(rest, ranked))

# a run's reads, or the readers that are up and could not rank it (none
# when no reader is up)
def Ask.Came() -> Data:
  Result<&2, &2, List<&2, Rd.Unread>, List<&2, Rd.Read>>

# the reads, none when there are none
def Ask.named(got: Ask.Came()) -> List<&2, Rd.Read>:
  match got:
    case Fail{_up}:
      []
    case Done{rs}:
      rs

# a run's reads beside its shards, those the excerpts need read from their
# files, the numbers of those that were gone by then, and what a reader said
# beside the reads
type Reads is Data:  # noqa: L001 IO shell type: no law can import this module (foreign effects)
  Reads{got: Ask.Came(), hits: List<&2, S.Shard>, gone: List<&2, U32>, aside: Rd.Aside}

# a run's reads beside its loaded shards
def Ask.beside(got: Ask.Came(), loaded: Loaded) -> Reads:
  match loaded:
    case Loaded{hits, gone}:
      Reads{got, hits, gone, Rd.Read.aside.none()}

# one that could not rank the run ahead of the others when it is up, else
# skipped with a line on stderr
def Ask.up.keep(
  down: Maybe<&2, String>,
  one: Rd.Unread,
  +url: String,
  more: List<&2, Rd.Unread>
) -> IO(List<&2, Rd.Unread>):
  match down:
    case None{}:
      IO.pure(List<&2, Rd.Unread>, one <> more)
    case Some{why}:
      do IO<List<&2, Rd.Unread>>:
        IO.print_err(String.concat(["skipping ", url, ": ", why]))
        return more

# those of the readers that could not rank the run that are up
def Ask.up(broke: List<&2, Rd.Unread>) -> IO(List<&2, Rd.Unread>):
  match broke:
    case Nil{}:
      IO.pure(List<&2, Rd.Unread>, [])
    case Con{+one, rest}:
      match one:
        case Rd.Unread{+url, _why}:
          do IO<List<&2, Rd.Unread>>:
            down : Maybe<&2, String> <- Rr.Reader.health(url)
            more : List<&2, Rd.Unread> <- Ask.up(rest)
            Ask.up.keep(down, one, url, more)

# the pool's reads, or, when no instance it was given is up, which of the
# readers that could not rank the run are
def Ask.tried(got: Maybe<&2, List<&2, Rd.Read>>, broke: List<&2, Rd.Unread>) -> IO(Ask.Came()):
  match got:
    case Some{rs}:
      IO.pure(Ask.Came(), Done{rs})
    case None{}:
      do IO<Ask.Came()>:
        up : List<&2, Rd.Unread> <- Ask.up(broke)
        return Fail{up}

# loaded shards
def Ask.loaded(loaded: Loaded) -> List<&2, S.Shard>:
  match loaded:
    case Loaded{hits, _gone}:
      hits

# read the shards with the instances of the pool that did not say they could
# not. When every one ranked the run, each reads by name and needs no
# shard's text, so the unread shards are read from their files only
# afterwards, and only those whose read named labels; else every unread
# shard is read first
def Ask.read.by(
  ranked_all: Bool,
  +ss: List<&2, S.Shard>,
  ls: List<&2, St.Light>,
  +pool: List<&2, St.Slot>,
  +ranked: List<&2, String>,
  broke: List<&2, Rd.Unread>,
  +names: List<&2, Rd.Name>,
  +question: String
) -> IO(Reads):
  match ranked_all:
    case True{}:
      do IO<Reads>:
        got : Maybe<&2, List<&2, Rd.Read>> <- Pl.Pool.try(pool, ranked, names, ss, question)
        +came : Ask.Came() <- Ask.tried(got, broke)
        loaded : Loaded <- Ask.load(ss, ls, False{}, Ask.named(came))
        return Ask.beside(came, loaded)
    case False{}:
      do IO<Reads>:
        +loaded : Loaded <- Ask.load(ss, ls, True{}, [])
        got : Maybe<&2, List<&2, Rd.Read>> <- Pl.Pool.try(pool, ranked, names, Ask.loaded(loaded), question)
        came : Ask.Came() <- Ask.tried(got, broke)
        return Ask.beside(came, loaded)

# a run's reads once its notices are answered: those an instance told there
# (Read.first), with no read asked of any reader and only the shards whose
# read named labels read from their files; else the pool's
def Ask.read.told(
  told: Maybe<&2, List<&2, Rd.Read>>,
  +ss: List<&2, S.Shard>,
  ls: List<&2, St.Light>,
  +pool: List<&2, St.Slot>,
  +ranked: List<&2, String>,
  broke: List<&2, Rd.Unread>,
  +names: List<&2, Rd.Name>,
  +question: String
) -> IO(Reads):
  match told:
    case Some{+rs}:
      do IO<Reads>:
        loaded : Loaded <- Ask.load(ss, ls, False{}, rs)
        return Ask.beside(Done{rs}, loaded)
    case None{}:
      Ask.read.by(Ask.every(pool, ranked), ss, ls, pool, ranked, broke, names, question)

# a run's reads with what a reader said beside them
def Ask.noted(reads: Reads, aside: Rd.Aside) -> Reads:
  match reads:
    case Reads{got, hits, gone, _none}:
      Reads{got, hits, gone, aside}

# a run's reads by what its notices said
def Ask.read.said(
  said: Said,
  +ss: List<&2, S.Shard>,
  ls: List<&2, St.Light>,
  +names: List<&2, Rd.Name>,
  +question: String
) -> IO(Reads):
  match said:
    case Said{+pool, +ranked, broke, told, aside}:
      do IO<Reads>:
        reads : Reads <- Ask.read.told(Rd.Read.first(told), ss, ls, pool, ranked, broke, names, question)
        return Ask.noted(reads, aside)

# the reads of the shards, beside their lights; no reads,
# and no reader asked, when there are none
def Ask.read(
  +ss: List<&2, S.Shard>,
  ls: List<&2, St.Light>,
  pool: List<&2, St.Slot>,
  +names: List<&2, Rd.Name>,
  +question: String,
  who: List<&2, String>,
  depth: Maybe<&2, U32>,
  since: Maybe<&2, String>
) -> IO(Reads):
  match ss:
    case Nil{}:
      IO.pure(Reads, Reads{Done{[]}, [], [], Rd.Read.aside.none()})
    case Con{_s, _rest}:
      do IO<Reads>:
        said : Said <- Ask.notice(pool, Rd.Read.dated(names, question, who, depth, since), names)
        Ask.read.said(said, ss, ls, names, question)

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

# the next step of writing a run's files when the one before it worked, else
# why it did not
def Ask.next(
  -A: Data,
  -B: Data,
  res: Result<&2, &2, String, A>,
  next: A -> IO(Result<&2, &2, String, B>)
) -> IO(Result<&2, &2, String, B>):
  match res:
    case Fail{why}:
      IO.pure(Result<&2, &2, String, B>, Fail{why})
    case Done{got}:
      next(got)

# write the run files named, each its sources' excerpts, under dir
def Ask.files(names: List<&2, String>, +dir: String, +fs: List<&2, Rd.Filed>) -> IO(Result<&2, &2, String, Unit>):
  match names:
    case Nil{}:
      IO.pure(Result<&2, &2, String, Unit>, Done{Unit{}})
    case Con{+name, rest}:
      do IO<Result<&2, &2, String, Unit>>:
        res : Result<&2, &2, String, Unit> <- St.Store.put(dir ++ "/" ++ name,
          E.Excerpt.lines(Rd.Read.of_file(name, fs)))
        Ask.next(Unit, Unit, res, _u => Ask.files(rest, dir, fs))

# base for idx 0, else base-<idx>
def Ask.name(+base: String, +idx: U32) -> String:
  Bool.pick(String, U32.is_eq(idx, 0), base, base ++ "-" ++ U32.show(idx))

# make a directory with mkdir and these arguments
def Ask.mkdir(args: List<&1, String>) -> IO(Result<&2, &2, String, Unit>):
  do IO<Result<&2, &2, String, Unit>>:
    res : Result<&1, &1, U32 & String, U32 & (String & String)> <- Process.run("mkdir", args, "", 65536, 60000)
    return M.Missing.made(res)

# the next name, or why there is none
def Ask.further(
  stop: Maybe<&2, String>,
  next: Unit -> IO(Result<&2, &2, String, String>)
) -> IO(Result<&2, &2, String, String>):
  match stop:
    case None{}:
      next(Unit{})
    case Some{why}:
      IO.pure(Result<&2, &2, String, String>, Fail{why})

# the directory when it was made, else the next name when another run has
# this one
def Ask.claimed(
  made: Result<&2, &2, String, Unit>,
  +dir: String,
  next: Unit -> IO(Result<&2, &2, String, String>)
) -> IO(Result<&2, &2, String, String>):
  match made:
    case Done{_u}:
      IO.pure(Result<&2, &2, String, String>, Done{dir})
    case Fail{+why}:
      do IO<Result<&2, &2, String, String>>:
        there : Result<&1, &1, U32 & String, List<&2, String>> <- Sys.dir.list(dir)
        Ask.further(M.Missing.taken(there, why), next)

# the run directory at base, or base-<idx> for the first idx from 1 that is
# free: mkdir without -p claims it, so two runs in one instant never share
# one; tries at most 100 names, and none after one that no other run has and
# that could not be made (laws/OnlyWhatIsThereIsTaken.bend)
def Ask.claim(tries: Nat, +base: String, +idx: U32) -> IO(Result<&2, &2, String, String>):
  match tries:
    case 0n:
      IO.pure(Result<&2, &2, String, String>, Fail{"no free run directory at " ++ base})
    case 1n+more:
      +dir = Ask.name(base, idx)
      do IO<Result<&2, &2, String, String>>:
        made : Result<&2, &2, String, Unit> <- Ask.mkdir([dir])
        Ask.claimed(made, dir, _u => Ask.claim(more, base, U32.inc(idx)))

# save a page's excerpts to its file under dir, nothing for a page that
# holds none
def Ask.page(empty: Bool, dir: String, k: Nat, xs: List<&2, E.Ex>) -> IO(Result<&2, &2, String, Unit>):
  match empty:
    case True{}:
      IO.pure(Result<&2, &2, String, Unit>, Done{Unit{}})
    case False{}:
      St.Store.put(dir ++ "/" ++ Rd.Read.page.file(k), E.Excerpt.render(xs))

# write the pages k, k + 1, ... to page-<k>.md under dir
def Ask.pages(pages: List<&2, List<&2, E.Ex>>, +dir: String, +k: Nat) -> IO(Result<&2, &2, String, Unit>):
  match pages:
    case Nil{}:
      IO.pure(Result<&2, &2, String, Unit>, Done{Unit{}})
    case Con{+xs, rest}:
      do IO<Result<&2, &2, String, Unit>>:
        res : Result<&2, &2, String, Unit> <- Ask.page(List.is_empty(&2, E.Ex, xs), dir, k, xs)
        Ask.next(Unit, Unit, res, _u => Ask.pages(rest, dir, 1n+k))

# INDEX.md of a run's files: a line per page after the first, then a line
# per source
def Ask.index(+all: List<&2, E.Ex>, pages: List<&2, List<&2, E.Ex>>) -> String:
  Rd.Read.index.pages(pages, 2n) ++ Rd.Read.index(Rd.Read.sources(all, []), all)

# write a run's files under its directory: each source's excerpts to its
# file (Read.file), the pages after the first to page-<k>.md and INDEX.md.
# They are written plainly (Store.put): the directory is this run's own and
# is named only after all of them are written
def Ask.fill(+dir: String, +xs: List<&2, E.Ex>, +pages: List<&2, List<&2, E.Ex>>) -> IO(Result<&2, &2, String, Unit>):
  do IO<Result<&2, &2, String, Unit>>:
    index : Result<&2, &2, String, Unit> <- St.Store.put(dir ++ "/INDEX.md", Ask.index(xs, pages))
    +fs : List<&2, Rd.Filed> = Rd.Read.filed(xs)
    files : Result<&2, &2, String, Unit> <- Ask.next(Unit, Unit, index, _u => Ask.files(Rd.Read.files(fs), dir, fs))
    Ask.next(Unit, Unit, files, _u => Ask.pages(pages, dir, 2n))

# write the excerpts to run files under runs/<now>/ (Ask.fill): Read.more of
# the directory, some whether any excerpt is printed, or why they could not
# be written
def Ask.spill(+some: Bool, +xs: List<&2, E.Ex>, +pages: List<&2, List<&2, E.Ex>>) -> IO(Result<&2, &2, String, String>):
  do IO<Result<&2, &2, String, String>>:
    stamp : String <- Sys.time.now_iso()
    +runs : String <- St.Store.path("runs")
    under : Result<&2, &2, String, Unit> <- Ask.mkdir(["-p", runs])
    got : Result<&2, &2, String, String> <- Ask.next(Unit, String, under, _u =>
      Ask.claim(100n, runs ++ "/" ++ stamp, 0))
    Ask.next(String, String, got, +dir => do IO<Result<&2, &2, String, String>>:
      res : Result<&2, &2, String, Unit> <- Ask.fill(dir, xs, pages)
      Ask.next(Unit, String, res, _u => IO.pure(Result<&2, &2, String, String>,
        Done{Rd.Read.more(some, dir, String.drop(dir, 1n+String.length(runs)))})))

# the line after the excerpts of a run that is not whole, some whether any
# is printed: where the run files are, or why there are none; and whether
# they are written
def Ask.line(some: Bool, got: Result<&2, &2, String, String>) -> String & Bool:
  match got:
    case Done{more}:
      (more, True{})
    case Fail{why}:
      (Rd.Read.unwritten(some, why), False{})

# whether there are any excerpts
def Ask.some(xs: List<&2, E.Ex>) -> Bool:
  Bool.not(List.is_empty(&2, E.Ex, xs))

# print a line and answer what is beside it
def Ask.lined(line: String & Bool) -> IO(Bool):
  match line:
    case (text, written):
      do IO<Bool>:
        IO.print(text)
        return written

# print the excerpts; when the run is not whole, also write all the readers
# named to run files and print where, or why they could not be written;
# answers whether nothing is left unwritten
def Ask.deliver(whole: Bool, +xs: List<&2, E.Ex>, all: List<&2, E.Ex>, pages: List<&2, List<&2, E.Ex>>) -> IO(Bool):
  match whole:
    case True{}:
      do IO<Bool>:
        IO.write(E.Excerpt.render(xs))
        return True{}
    case False{}:
      do IO<Bool>:
        IO.write(E.Excerpt.render(xs))
        got : Result<&2, &2, String, String> <- Ask.spill(Ask.some(xs), all, pages)
        Ask.lined(Ask.line(Ask.some(xs), got))

# print the run: one JSON object, the footer on stderr; or the excerpts,
# then the footer; answers whether nothing is left unwritten
def Ask.out(
  json: Bool,
  xs: List<&2, E.Ex>,
  +rs: List<&2, Rd.Read>,
  names: List<&2, Rd.Name>,
  +foot: String,
  all: List<&2, E.Ex>,
  whole: Bool,
  pages: List<&2, List<&2, E.Ex>>
) -> IO(Bool):
  match json:
    case True{}:
      do IO<Bool>:
        IO.print(Rd.Read.report(xs, rs, names))
        IO.print_err(foot)
        return True{}
    case False{}:
      do IO<Bool>:
        written : Bool <- Ask.deliver(whole, xs, all, pages)
        IO.print("\n" ++ foot)
        return written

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
def Ask.foot.line(line: String) -> String:
  match line:
    case SNil{}:
      ""
    case SCon{ch, rest}:
      "\n" ++ SCon{ch, rest}

# lines, each its own, but for those that are ""
def Ask.foot.ends(ends: List<&2, String>) -> String:
  match ends:
    case Nil{}:
      ""
    case Con{line, rest}:
      Ask.foot.line(line) ++ Ask.foot.ends(rest)

# a run's footer and the lines it ends with: that nothing the readers named
# is printed, what a reader said of the run, how many of the log's batches
# the shards it read missed, each when it is so
def Ask.foot(
  rs: List<&2, Rd.Read>,
  names: List<&2, Rd.Name>,
  unknown: U32,
  ms: Nat,
  ends: List<&2, String>
) -> String:
  Rd.Read.footer(rs, names, unknown, ms) ++ Ask.foot.ends(ends)

# the run after its reads, printed with the footer; answers the exit code
def Ask.done(got: An.Got, json: Bool, +t0: Nat) -> IO(U32):
  match got:
    case An.Got{xs, +rs, +names, unknown, all, whole, pages, ends}:
      do IO<U32>:
        t1 : Nat <- IO.now()
        written : Bool <- Ask.out(json, xs, rs, names, Ask.foot(rs, names, unknown, Nat.sub(t1, t0), ends),
          all, whole, pages)
        return Rd.Read.code.told(written, rs)

# why a run did not happen, and the exit code `ask` stops with
type Refusal is Data:  # noqa: L001 IO shell type: no law can import this module (foreign effects)
  Refusal{code: U32, why: String}

# a run whose footer ends with one more line
def Ask.ended(res: Result<&2, &2, Refusal, An.Got>, line: String) -> Result<&2, &2, Refusal, An.Got>:
  match res:
    case Fail{r}:
      Fail{r}
    case Done{An.Got{xs, rs, names, unknown, all, whole, pages, ends}}:
      Done{An.Got{xs, rs, names, unknown, all, whole, pages, List.append(&2, String, ends, [line])}}

# the run when the reads came back, else the refusal and its exit code 2
def Ask.came(
  got: Ask.Came(),
  +hits: List<&2, S.Shard>,
  cfg: St.Config,
  since: Maybe<&2, String>,
  who: List<&2, String>,
  names: List<&2, Rd.Name>
) -> Result<&2, &2, Refusal, An.Got>:
  match got cfg:
    case Fail{up} _:
      Fail{Refusal{2, Rd.Read.refusal(up)}}
    case Done{got} St.Config{_tokens, per, _pool, budget, _depth}:
      +rs = Rd.Read.ordered(hits, got)
      Done{An.Answer.of(hits, rs, since, who, names, budget, per)}

# a question's run or refusal beside what telemetry needs of it: what its
# reader said it had to do for the shards, every shard the filter hits, the shards it read, numbered for the run, and
# their own names
type Ran is Data:  # noqa: L001 IO shell type: no law can import this module (foreign effects)
  Ran{states: Maybe<&2, Value.Json>, all: List<&2, S.Shard>, ap: List<&2, Nat>, hits: List<&2, S.Shard>,
    hp: List<&2, Nat>, names: List<&2, Rd.Name>, res: Result<&2, &2, Refusal, An.Got>}

# the sources of each shard
def Ask.sources(ss: List<&2, S.Shard>) -> List<&2, List<&2, String>>:
  match ss:
    case Nil{}:
      []
    case Con{S.Shard{_n, _items, sources, _chars, _frozen}, rest}:
      sources <> Ask.sources(rest)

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
    case Reads{got, +hits, _gone, Rd.Aside{note, states}}:
      Ran{states, all, ap, hits, hp, names, Ask.ended(Ask.came(got, hits, cfg, since, who, names), note)}

# a run whose footer names the parts of its filter that select no source
def Ask.unmet(ran: Ran, filter: List<&2, F.Sel>) -> Ran:
  match ran:
    case Ran{states, +all, ap, hits, hp, names, res}:
      Ran{states, all, ap, hits, hp, names,
        Ask.ended(res, F.Filter.unmet.line(F.Filter.unmet(filter, Ask.sources(all))))}

# the reads rs of the shards, one per shard in the shards' order, with the
# earlier askings of the question passed over
def Ask.passed.got(
  got: Ask.Came(),
  +hits: List<&2, S.Shard>,
  question: String
) -> Ask.Came():
  match got:
    case Fail{up}:
      Fail{up}
    case Done{rs}:
      Done{Ec.Echo.reads(Ec.Echo.words(question), Rd.Read.ordered(hits, rs), hits)}

# a run's reads with the earlier askings of its question passed over
# (laws/AskingsArePassedOver.bend): a label whose paragraph holds the
# question is from here on as if no reader had named it, so it is not
# ranked, printed, filed or counted in the telemetry
def Ask.passed(reads: Reads, question: String) -> Reads:
  match reads:
    case Reads{got, +hits, gone, aside}:
      Reads{Ask.passed.got(got, hits, question), hits, gone, aside}

# a run's reads as of when it began: without the labels of what came into
# its shards since, and those of shards that were gone failed
def Ask.held.got(
  got: Ask.Came(),
  grown: List<&2, Rd.Out>,
  gone: List<&2, U32>
) -> Ask.Came():
  match got:
    case Fail{up}:
      Fail{up}
    case Done{rs}:
      Done{Rd.Read.gone(Rd.Read.without(rs, grown), gone)}

# a run's reads as of when it began, ps the paragraph counts its shards had
# then (laws/QuestionsRunWhileIngestWrites.bend)
def Ask.held(reads: Reads, ps: List<&2, Nat>) -> Reads:
  match reads:
    case Reads{got, +hits, +gone, aside}:
      Reads{Ask.held.got(got, Rd.Read.grown(hits, ps), gone), hits, gone, aside}

# whether shards were gone when a run went to read them
def Ask.gone(reads: Reads) -> Bool:
  match reads:
    case Reads{_got, _hits, gone, _aside}:
      Bool.not(List.is_empty(&2, U32, gone))

# whether readers that are up could not rank a run, and none else read it
def Ask.broke(reads: Reads) -> Bool:
  match reads:
    case Reads{got, _hits, _gone, _aside}:
      match got:
        case Fail{up}:
          Bool.not(List.is_empty(&2, Rd.Unread, up))
        case Done{_rs}:
          False{}

# one asking of a question: whether shards of its run were gone, whether no
# reader could rank it, and the run
type Tried is Data:  # noqa: L001 IO shell type: no law can import this module (foreign effects)
  Tried{gone: Bool, broke: Bool, ran: Ran}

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
    +reads : Reads <- Ask.read(Ask.number(ss, 1), kept, Ask.pool(cfg), names, question, who, Ask.depth(cfg),
      since)
    +ps : List<&2, Nat> = Ask.counts(kept)
    return Tried{Ask.gone(reads), Ask.broke(reads), Ask.unmet(Ask.ran(Ask.passed(Ask.held(reads, ps), question),
      Ask.shards(ls), Ask.counts(ls), ps, cfg, since, who, names), filter)}

# the run of an asking
def Ask.ran.of(tried: Tried) -> Ran:
  match tried:
    case Tried{_gone, _broke, ran}:
      ran

# the run of an asking, or what follows: again when shards of it were
# gone, and last when no reader could rank it
def Ask.kept(tried: Tried, again: Unit -> IO(Ran), last: Unit -> IO(Ran)) -> IO(Ran):
  match tried:
    case Tried{gone, broke, ran}:
      match gone broke:
        case True{} _:
          again(Unit{})
        case False{} True{}:
          last(Unit{})
        case False{} False{}:
          IO.pure(Ran, ran)

# a question asked for the last time: the reads of shards gone by then are
# failed ones
def Ask.last(
  +cap: U32,
  +cfg: St.Config,
  +filter: List<&2, F.Sel>,
  +since: Maybe<&2, String>,
  +who: List<&2, String>,
  +question: String
) -> IO(Ran):
  do IO<Ran>:
    tried : Tried <- Ask.once(cap, cfg, filter, since, who, question)
    return Ask.ran.of(tried)

# a question asked again from the start when a source it read was packed
# again from shard 1 before its paragraphs were read
# (laws/QuestionsRunWhileIngestWrites.bend), again times at most, and once
# more when the readers that are up could not rank it: one that was stopped
# or was without a shard may have another in its place by then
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
      Ask.last(cap, cfg, filter, since, who, question)
    case 1n+more:
      do IO<Ran>:
        tried : Tried <- Ask.once(cap, cfg, filter, since, who, question)
        Ask.kept(tried, _u => Ask.reads(more, cap, cfg, filter, since, who, question),
          _u => Ask.last(cap, cfg, filter, since, who, question))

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
      IO.pure(Ran, Ran{None{}, [], [], [], [], [], Fail{Refusal{1, why}}})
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
def Ask.missing(res: Result<&2, &2, Refusal, An.Got>, left: U32) -> Result<&2, &2, Refusal, An.Got>:
  Ask.ended(res, K.Packed.left(left))

# a result's exit code: its refusal's, else Read.code of its reads
def Ask.code(res: Result<&2, &2, Refusal, An.Got>) -> U32:
  match res:
    case Fail{Refusal{code, _why}}:
      code
    case Done{An.Got{_xs, rs, _names, _unknown, _all, _whole, _pages, _ends}}:
      Rd.Read.code(rs)

# a result's refusal, or ""
def Ask.why(res: Result<&2, &2, Refusal, An.Got>) -> String:
  match res:
    case Fail{Refusal{_code, why}}:
      why
    case Done{_got}:
      ""

# a result's reads, or none
def Ask.rs(res: Result<&2, &2, Refusal, An.Got>) -> List<&2, Rd.Read>:
  match res:
    case Fail{_r}:
      []
    case Done{An.Got{_xs, rs, _names, _unknown, _all, _whole, _pages, _ends}}:
      rs

# a result's excerpts, or none
def Ask.xs(res: Result<&2, &2, Refusal, An.Got>) -> List<&2, E.Ex>:
  match res:
    case Fail{_r}:
      []
    case Done{An.Got{xs, _rs, _names, _unknown, _all, _whole, _pages, _ends}}:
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

# the text appended to the open telemetry file, or the failed open said
def Ask.opened(res: Result<&1, &1, U32 & String, File>, text: String, +path: String) -> IO(Unit):
  match res:
    case Fail{(code, why)}:
      IO.print_err("episteme: telemetry: " ++ Sys.err.os(code, why, path))
    case Done{handle}:
      do IO<Unit>:
        pair : File & Result<&1, &1, U32 & String, Unit> <- File.write(handle, text)
        Ask.wrote(pair, path)

# the octets read of a file, closed; none when they were not read
def Ask.octets(pair: File & Result<&1, &1, U32 & String, List<&2, U32>>) -> IO(List<&2, U32>):
  match pair:
    case (handle, res):
      do IO<List<&2, U32>>:
        File.close(handle)
        return Result.default(&1, &1, U32 & String, List<&2, U32>, res, [])

# the last octet of an open file by its size, none of an empty one or when
# its size was not read
def Ask.end.at(handle: File, res: Result<&1, &1, U32 & String, U32>) -> IO(List<&2, U32>):
  match res:
    case Fail{_why}:
      do IO<List<&2, U32>>:
        File.close(handle)
        return []
    case Done{size}:
      do IO<List<&2, U32>>:
        got : File & Result<&1, &1, U32 & String, List<&2, U32>> <-
          File.read_at(handle, U32.sub(U32.max(size, 1), 1), 1)
        Ask.octets(got)

# the last octet of an open file beside its size
def Ask.end.pair(pair: File & Result<&1, &1, U32 & String, U32>) -> IO(List<&2, U32>):
  match pair:
    case (handle, res):
      Ask.end.at(handle, res)

# the last octet of a file that was opened, none when it was not
def Ask.end.of(res: Result<&1, &1, U32 & String, File>) -> IO(List<&2, U32>):
  match res:
    case Fail{_why}:
      IO.pure(List<&2, U32>, [])
    case Done{handle}:
      do IO<List<&2, U32>>:
        sized : File & Result<&1, &1, U32 & String, U32> <- File.size(handle)
        Ask.end.pair(sized)

# append a line to telemetry.jsonl under the store, in one write, on a line
# of its own (T.Tele.gap)
def Ask.tele(+line: String) -> IO(Unit):
  do IO<Unit>:
    +path : String <- St.Store.path("telemetry.jsonl")
    old : Result<&1, &1, U32 & String, File> <- File.open(path, "r")
    end : List<&2, U32> <- Ask.end.of(old)
    res : Result<&1, &1, U32 & String, File> <- File.open(path, "a")
    Ask.opened(res, String.concat([T.Tele.gap(end), line, "\n"]), path)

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
) -> IO(Result<&2, &2, Refusal, An.Got>):
  match ran:
    case Ran{states, all, ap, hits, hp, names, +res}:
      do IO<Result<&2, &2, Refusal, An.Got>>:
        Ask.tele(T.Tele.line.with(
          T.Asked{ts, via, question, filter, since, who, ms, Ask.code(res), Ask.why(res), states},
          all, ap, hits, hp, names, Ask.rs(res), Ask.xs(res)))
        return res

# a question over the shards a passed filter hits, with the settings cfg:
# refused (exit 1) when nothing of the log is packed (reads never write),
# else read the shards the filter hits that hold a record at or after the
# since with the pool, refused (exit 2) when no reader instance is healthy
# or none could rank the run,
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
) -> IO(Result<&2, &2, Refusal, An.Got>):
  do IO<Result<&2, &2, Refusal, An.Got>>:
    ts : String <- Sys.time.now_iso()
    t0 : Nat <- IO.now()
    +cap : U32 <- St.Store.cap(cfg)
    +ready : Result<&2, &2, String, U32> <- St.Store.ready(cap)
    ran : Ran <- Ask.reads.if(ready, cap, cfg, filter, since, who, question)
    t1 : Nat <- IO.now()
    res : Result<&2, &2, Refusal, An.Got> <- Ask.logged(ran, ts, via, question, filter, since, who, Nat.sub(t1, t0))
    return Ask.missing(res, Ask.left(ready))

# the run, or stop with its refusal: exit 1 through the store (which frees
# an ingest's lock), else with its code
def Ask.gathered(res: Result<&2, &2, Refusal, An.Got>) -> IO(An.Got):
  match res:
    case Done{got}:
      IO.pure(An.Got, got)
    case Fail{Refusal{+code, +why}}:
      Bool.pick(IO(An.Got), U32.is_eq(code, 1), St.Store.die(An.Got, why),
        IO.die(An.Got, code, "episteme: " ++ why))

# Ask.collect, stopping with its refusal
def Ask.gather(
  +via: String,
  +cfg: St.Config,
  +filter: List<&2, F.Sel>,
  +since: Maybe<&2, String>,
  +who: List<&2, String>,
  +question: String
) -> IO(An.Got):
  do IO<An.Got>:
    res : Result<&2, &2, Refusal, An.Got> <- Ask.collect(via, cfg, filter, since, who, question)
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
    got : An.Got <- Ask.gather("ask", Ask.deep(cfg, depth), filter, since, who, question)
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

# the line that says where the run files are, then their INDEX.md; or the
# line that says why there are none
def Ask.where(line: String & Bool, index: Unit -> String) -> String:
  match line:
    case (text, True{}):
      String.concat([text, "\n\n", index(Unit{})])
    case (text, False{}):
      text ++ "\n"

# the excerpts; when the run is not whole, also where all the readers named
# were written, and their INDEX.md, or why they were not
def Ask.text(
  whole: Bool,
  +xs: List<&2, E.Ex>,
  +all: List<&2, E.Ex>,
  +pages: List<&2, List<&2, E.Ex>>
) -> IO(String):
  match whole:
    case True{}:
      IO.pure(String, E.Excerpt.render(xs))
    case False{}:
      do IO<String>:
        got : Result<&2, &2, String, String> <- Ask.spill(Ask.some(xs), all, pages)
        return E.Excerpt.render(xs) ++ Ask.where(Ask.line(Ask.some(xs), got), _u => Ask.index(all, pages))

# a run delivered as text: the excerpts (or where they were written), a
# blank line and the footer
def Ask.told(got: An.Got, +t0: Nat) -> IO(String):
  match got:
    case An.Got{xs, +rs, +names, unknown, all, whole, pages, ends}:
      do IO<String>:
        body : String <- Ask.text(whole, xs, all, pages)
        t1 : Nat <- IO.now()
        return body ++ "\n" ++ Ask.foot(rs, names, unknown, Nat.sub(t1, t0), ends)

# the run as text, or its refusal
def Ask.reply(res: Result<&2, &2, Refusal, An.Got>, +t0: Nat) -> IO(Result<&2, &2, String, String>):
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
        got : Result<&2, &2, Refusal, An.Got> <- Ask.collect("serve", Ask.deep(cfg, depth), filter, since, who,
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
# malformed since or depth, nothing packed, no reader for it) that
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
