# episteme: primary-source Q&A over raw records, in Bend 2
#
# Trusted, not proved: `episteme sources` stops as `Store.ready` says when
# nothing of the log is packed at the configured shard size
# (src/ingest.bend), else prints the line `source
# records paragraphs shards`, then one line per source of the shards of that
# size, in source order, and on stderr how many log batches they do not hold
# yet, if any (`Packed.left`, laws/QuestionsRunWhileIngestWrites.bend): its records (items holding their record's
# paragraph 1), its paragraphs (the items' paragraphs) and the shards whose
# `sources` hold it. `episteme show <id>[#<n>]` prints the last record with the
# id that a source holds, and none when no source does
# (laws/ShowFindsWhatASourceHolds.bend). `<id>#<n>` is the record whose id is
# all of that, when there is one, else paragraph `n`
# (laws/ShowWantsIdAndParagraph.bend). It reads the line of the log an ingest
# noted for the id, and the batches not noted yet (`Store.find`,
# laws/ShowFindsAnyId.bend), and, when that line removes the id from its
# source or is of another source than the id names (`Live.source`), the
# batches that have the id. Only while the notes are behind the shards, as
# when they are lost (`Ids.behind`), it first looks for an id that names a
# source in that one's shards of the configured size and the log's batches
# they do not hold yet, and takes `Live.latest` of their records
# (laws/ShowReadsOneSource.bend). It
# prints the record as `Excerpt.render` writes one excerpt, with all its
# paragraphs or paragraph `n`; then, for a `ptr` of `file:<path>:<line>`, that
# line of the file, one line of it in memory at a time, and for
# `git:<repo>@<hash>`, what `git --no-lazy-fetch -C <repo> show --stat
# --patch --end-of-options <hash>` prints. Commands run
# with Base's `Process.run`, which finds the program on PATH. An argument
# that names a run file (`Cli.run`, laws/ShowReadsRunFiles.bend) is read
# first: `episteme show runs/<run>/<file>` prints the file at that path under
# `Store.home()`, a file `ask` wrote there, or refuses with `no run file
# <arg>` when there is none (`Missing.read`), and with the path and the
# reason when it cannot be read. That no link under `runs/` leads out of it
# is assumed: episteme makes none.
#
# Why it is trusted: They read the store and run `git`, which no law reaches.
# `tests/smoke.sh` checks both on the fixture, and `sources` answering while
# the log is ahead of the shards and refusing when nothing is packed.
#
# Trusted, not proved: `episteme serve [--host H] [--port P]` (default
# 127.0.0.1:18113) serves the tools `ask`, `show` and `sources` as MCP over
# streamable HTTP at /mcp with ezmcp, until the process stops. Each call does
# what its command does and answers its text as the tool result: `ask` reads
# its arguments with `Tool.ask` (laws/ToolQueryIsCliQuery.bend) and runs
# `Ask.answer`, whose text is what `ask` prints, with the run files'
# `INDEX.md` after `Read.more`'s line when the run is not whole; `show` and
# `sources` run `show.text` and `sources.text`, the functions their commands
# print, what those put on stderr after it. A refusal the command would stop with (no
# filter, no question, a malformed since, nothing packed, no healthy
# reader, no such record) is a tool result with isError; a show without an id
# is refused as invalid params.
#
# Each call runs in a process of its own, for a Bend process gets slower with
# all it has allocated: one server had its 40th question take three times as
# long as its first. The process is this program, run with Base's
# `Process.run` as `serve-call <tool> -` (laws/ServeCallIsNoCommand.bend) in
# the environment and the working directory of the server, the call's
# arguments as JSON on its standard input, which ezjson reads back as they
# were (its guarantee). The server answers what it says
# (laws/CallAnswersAsItsProcess.bend) and does nothing else for a call, so
# calls run beside each other, and one that crashes, is killed for the memory
# it takes or stops at a store it cannot read (`Store.die`) is refused alone.
# The connection of a caller stays open meanwhile, and one that has gone away
# leaves what it always did, the question's telemetry line and run files.
# Which file to run is settled once, before the server listens: the first of
# `Call.paths` (laws/ServeRunsOneProgram.bend) that `serve-call ready` finds
# to be episteme of the same version, or `serve` stops with exit 1. A file
# replaced later is run as it then is. Options of Bend's runtime given to
# `serve` (`+RTS`) are not passed on.
#
# Why it is trusted: It is ezmcp's transport and Base's processes over the
# same IO as the commands; `tests/serve.sh` checks every tool, each refusal,
# both filter shapes and the server answering after a refused ask, a call
# whose process is killed, one held up beside another, and a server started
# by its name alone.
import Base
import ./src/para.bend as P
import ./src/record.bend as R
import ./src/shard.bend as S
import ./src/excerpt.bend as E
import ./src/live.bend as L
import ./src/ids.bend as I
import ./src/missing.bend as M
import ./src/packed.bend as K
import ./src/store.bend as St
import ./src/ingest.bend as In
import ./src/conn/records.bend as Recs
import ./src/filter.bend as F
import ./src/ask.bend as A
import ./src/gold.bend as G
import ./src/eval.bend as Ev
import ./src/tool.bend as T
import ./src/call.bend as C
import ./src/cli.bend as Cl
import ezjson@1.6.0.0/main.bend as Json
import ezjson@1.6.0.0/src/value.bend as Value
import ezmcp@0.13.0.0/main.bend as Mcp
import ezmcp@0.13.0.0/src/rpc.bend as Rpc
import ezmcp@0.13.0.0/src/server.bend as Server
import ezsys@0.4.0.0/main.bend as Sys
import shake@0.10.0.0/main.bend as Shake

# the counts of lights added
def stat.lights(ls: List<&2, St.Light>, sts: List<&2, Cl.Stat>) -> List<&2, Cl.Stat>:
  match ls:
    case Nil{}:
      sts
    case Con{light, rest}:
      match light:
        case St.Light{shard, paras, _dir, _swap, _last, recs}:
          stat.lights(rest, Cl.Cli.stat.light(Some{paras}, shard, recs, sts))

# the table of sources, and the line saying what is not packed yet, or the
# refusal when nothing is. The lights come in source order, and a count goes
# to its source's place from the front of the table: counted last first, each
# is at the front.
def sources.of(ready: Result<&2, &2, String, U32>, +cap: U32) -> IO(Result<&2, &2, String, Cl.Shown>):
  match ready:
    case Fail{why}:
      IO.pure(Result<&2, &2, String, Cl.Shown>, Fail{why})
    case Done{+left}:
      do IO<Result<&2, &2, String, Cl.Shown>>:
        ls : List<&2, St.Light> <- St.Store.light(cap, St.Store.every())
        return Done{Cl.Shown{"source records paragraphs shards\n" ++ Cl.Cli.stat.lines(
          stat.lights(List.reverse(&2, St.Light, ls), [])), K.Packed.left(left)}}

# each source with its records, paragraphs and shards, and what of the log
# is not packed yet; or the refusal when nothing of it is
def sources.text() -> IO(Result<&2, &2, String, Cl.Shown>):
  do IO<Result<&2, &2, String, Cl.Shown>>:
    cfg : St.Config <- St.Store.config()
    +cap : U32 <- St.Store.cap(cfg)
    ready : Result<&2, &2, String, U32> <- St.Store.ready(cap)
    sources.of(ready, cap)

# text with a line feed at its end, its own or one more
def show.fed(fed: Bool, text: String) -> String:
  match fed:
    case True{}:
      text
    case False{}:
      text ++ "\n"

# a read of the next line of the file at path: what follows is done with it;
# past the file's end the line is empty, and a failed read says why
def show.read(
  pair: File & Result<&1, &1, U32 & String, String>,
  +path: String,
  next: File -> String -> IO(Cl.Shown)
) -> IO(Cl.Shown):
  match pair:
    case (file, res):
      match res:
        case Fail{(code, why)}:
          do IO<Cl.Shown>:
            File.close(file)
            return Cl.Shown{"", "episteme: " ++ Sys.err.os(code, why, path)}
        case Done{SNil{}}:
          do IO<Cl.Shown>:
            File.close(file)
            return Cl.Shown{"\n", ""}
        case Done{SCon{chr, rest}}:
          next(file)(SCon{chr, rest})

# the line num lines on, the next being 1, of a file open at path. The lines
# before it are read one at a time and dropped: a transcript a record points
# into has a hundred megabytes and more
def show.line(num: Nat, file: File, +path: String) -> IO(Cl.Shown):
  match num:
    case 0n:
      do IO<Cl.Shown>:
        File.close(file)
        return Cl.Shown{"\n", ""}
    case 1n:
      do IO<Cl.Shown>:
        pair : File & Result<&1, &1, U32 & String, String> <- File.read_line(file, 4294967295)
        show.read(pair, path, open => line => do IO<Cl.Shown>:
          File.close(open)
          +text : String = line
          return Cl.Shown{show.fed(String.ends_with(text, "\n"), text), ""})
    case 2n+more:
      do IO<Cl.Shown>:
        pair : File & Result<&1, &1, U32 & String, String> <- File.read_line(file, 4294967295)
        show.read(pair, path, open => _line => show.line(1n+more, open, path))

# the numbered line of a file opened, or why it was not
def show.opened(res: Result<&1, &1, U32 & String, File>, num: Nat, +path: String) -> IO(Cl.Shown):
  match res:
    case Fail{(code, why)}:
      IO.pure(Cl.Shown, Cl.Shown{"", "episteme: " ++ Sys.err.os(code, why, path)})
    case Done{file}:
      show.line(num, file, path)

# the line of file:<path>:<line>
def show.file(got: Maybe<&2, Cl.Cut>) -> IO(Cl.Shown):
  match got:
    case None{}:
      IO.pure(Cl.Shown, Cl.Shown{"", "episteme: a file pointer is file:<path>:<line>"})
    case Some{Cl.Cut{+path, num}}:
      do IO<Cl.Shown>:
        res : Result<&1, &1, U32 & String, File> <- File.open(path, "r")
        show.opened(res, U32.to_nat(Maybe.default(&2, U32, U32.read(num), 0)), path)

# run `git --no-lazy-fetch -C <repo> show --stat <more> --end-of-options
# <hash>`, so a hash is never read as an option and a partial clone never
# fetches, for up to a minute and as much output as show has room for
def git.show(repo: String, more: String, hash: String) -> IO(Result<&1, &1, U32 & String, U32 & (String & String)>):
  Process.run("git", ["--no-lazy-fetch", "-C", repo, "show", "--stat", more, "--end-of-options", hash], "",
    Cl.Cli.room(), 60000)

# a commit's files and its patch; or its files alone, when the patch had no
# room
def show.patch(got: Maybe<&2, Cl.Shown>, +repo: String, +hash: String) -> IO(Cl.Shown):
  match got:
    case Some{shown}:
      IO.pure(Cl.Shown, shown)
    case None{}:
      do IO<Cl.Shown>:
        res : Result<&1, &1, U32 & String, U32 & (String & String)> <- git.show(repo, "--stat", hash)
        return Cl.Cli.files(Cl.Cli.ran(res), repo, hash)

# `git show --stat --patch` of git:<repo>@<hash>
def show.git(got: Maybe<&2, Cl.Cut>) -> IO(Cl.Shown):
  match got:
    case None{}:
      IO.pure(Cl.Shown, Cl.Shown{"", "episteme: a git pointer is git:<repo>@<hash>"})
    case Some{Cl.Cut{+repo, +hash}}:
      do IO<Cl.Shown>:
        res : Result<&1, &1, U32 & String, U32 & (String & String)> <- git.show(repo, "--patch", hash)
        show.patch(Cl.Cli.fits(res), repo, hash)

# the pointer by its kind
def show.ptr.if(file: Bool, git: Bool, +ptr: String) -> IO(Cl.Shown):
  match file git:
    case True{} _:
      show.file(Cl.Cli.cut.last(String.drop(ptr, 5n), ':'))
    case False{} True{}:
      show.git(Cl.Cli.cut.last(String.drop(ptr, 4n), '@'))
    case False{} False{}:
      IO.pure(Cl.Shown, Cl.Shown{"", ""})

# what a pointer points at: a file's line or a commit
def show.ptr(+ptr: String) -> IO(Cl.Shown):
  show.ptr.if(String.starts_with(ptr, "file:"), String.starts_with(ptr, "git:"), ptr)

# the excerpt ahead of what the pointer shows
def show.ahead(+text: String, sh: Cl.Shown) -> Cl.Shown:
  match sh:
    case Cl.Shown{out, err}:
      Cl.Shown{text ++ out, err}

# the paragraphs of a record, then what its pointer points at
def show.rec(ps: List<&2, P.Para>, +rec: R.Record, +arg: String) -> IO(Result<&2, &2, String, Cl.Shown>):
  match ps:
    case Nil{}:
      IO.pure(Result<&2, &2, String, Cl.Shown>, Fail{"no paragraph " ++ arg})
    case Con{pa, rest}:
      match rec:
        case R.Record{_id, _ts, _source, _author, _thread, _parent, _paras, +ptr}:
          do IO<Result<&2, &2, String, Cl.Shown>>:
            sh : Cl.Shown <- show.ptr(ptr)
            return Done{show.ahead(E.Excerpt.render([E.Ex{rec, pa <> rest}]), sh)}

# the wanted record or paragraph
def show.found(got: Maybe<&2, Cl.Got>, +arg: String) -> IO(Result<&2, &2, String, Cl.Shown>):
  match got:
    case None{}:
      IO.pure(Result<&2, &2, String, Cl.Shown>, Fail{"no record " ++ arg})
    case Some{Cl.Got{+rec, num}}:
      match rec:
        case R.Record{_id, _ts, _source, _author, _thread, _parent, paras, _ptr}:
          show.rec(Cl.Cli.picked(num, paras), rec, arg)

# what the notes tell of each of the ids wanted
def show.told(wants: List<&2, Cl.Want>) -> IO(List<&2, I.Known>):
  match wants:
    case Nil{}:
      IO.pure(List<&2, I.Known>, [])
    case Con{Cl.Want{id, _num}, rest}:
      do IO<List<&2, I.Known>>:
        known : I.Known <- St.Store.told(id)
        more : List<&2, I.Known> <- show.told(rest)
        return known <> more

# the record the log has for each of the ids wanted, by what is told of it
def show.finds(wants: List<&2, Cl.Want>, knowns: List<&2, I.Known>) -> IO(List<&2, Maybe<&2, R.Record>>):
  match wants knowns:
    case Con{Cl.Want{id, _num}, rest} Con{known, others}:
      do IO<List<&2, Maybe<&2, R.Record>>>:
        got : Maybe<&2, R.Record> <- St.Store.find(known, id)
        more : List<&2, Maybe<&2, R.Record>> <- show.finds(rest, others)
        return got <> more
    case _ _:
      IO.pure(List<&2, Maybe<&2, R.Record>>, [])

# the first of the wanted that the log has
def show.find(+wants: List<&2, Cl.Want>, knowns: List<&2, I.Known>) -> IO(Maybe<&2, Cl.Got>):
  do IO<Maybe<&2, Cl.Got>>:
    finds : List<&2, Maybe<&2, R.Record>> <- show.finds(wants, knowns)
    return Cl.Cli.chosen(wants, finds)

# the record the source named has for each of the ids wanted, among those its
# shards hold and the ones of the log's batches not packed yet, which are asked
# for the id one line in memory at a time: they may be most of the log
def show.near(
  wants: List<&2, Cl.Want>,
  +named: String,
  +waiting: List<&2, I.Asked>,
  +held: List<&2, R.Record>
) -> IO(List<&2, Maybe<&2, R.Record>>):
  match wants:
    case Nil{}:
      IO.pure(List<&2, Maybe<&2, R.Record>>, [])
    case Con{Cl.Want{+id, _num}, rest}:
      do IO<List<&2, Maybe<&2, R.Record>>>:
        recs : List<&2, R.Record> <- St.Store.versions(waiting, id)
        more : List<&2, Maybe<&2, R.Record>> <- show.near(rest, named, waiting, held)
        return L.Live.latest(id, S.Shard.only(named, recs), held) <> more

# got, else the first of the wanted that the log has
def show.or(got: Maybe<&2, Cl.Got>, wants: List<&2, Cl.Want>, knowns: List<&2, I.Known>) -> IO(Maybe<&2, Cl.Got>):
  match got:
    case Some{one}:
      IO.pure(Maybe<&2, Cl.Got>, Some{one})
    case None{}:
      show.find(wants, knowns)

# the first of the wanted, where the log has it; when the notes are behind the
# shards, from those of the source named first, and the log's batches they
# lack, since without notes the log is read whole
def show.by(
  behind: Bool,
  +named: String,
  +cap: U32,
  +mark: U32,
  +wants: List<&2, Cl.Want>,
  knowns: List<&2, I.Known>
) -> IO(Maybe<&2, Cl.Got>):
  match behind:
    case False{}:
      show.find(wants, knowns)
    case True{}:
      do IO<Maybe<&2, Cl.Got>>:
        left : U32 <- St.Store.left(mark)
        dir : String <- St.Store.src(cap, named)
        ss : List<&2, S.Shard> <- St.Store.held(dir)
        near : List<&2, Maybe<&2, R.Record>> <- show.near(wants, named,
          I.Ids.asks(U32.to_nat(U32.add(mark, left)), mark, []), L.Live.held(ss))
        show.or(Cl.Cli.chosen(wants, near), wants, knowns)

# the first of the wanted, their ids naming the source src or none
def show.lookup(src: Maybe<&2, String>, wants: List<&2, Cl.Want>, +knowns: List<&2, I.Known>) -> IO(Maybe<&2, Cl.Got>):
  match src:
    case None{}:
      show.find(wants, knowns)
    case Some{named}:
      do IO<Maybe<&2, Cl.Got>>:
        cfg : St.Config <- St.Store.config()
        +cap : U32 <- St.Store.cap(cfg)
        +mark : U32 <- St.Store.mark(cap)
        show.by(I.Ids.behind(knowns, mark), named, cap, mark, wants, knowns)

# the first of the wanted, or the refusal when an argument wants nothing
def show.want(wants: List<&2, Cl.Want>, +arg: String) -> IO(Result<&2, &2, String, Cl.Shown>):
  match wants:
    case Nil{}:
      IO.pure(Result<&2, &2, String, Cl.Shown>, Fail{"show needs an id"})
    case Con{want, rest}:
      do IO<Result<&2, &2, String, Cl.Shown>>:
        +wants : List<&2, Cl.Want> = want <> rest
        knowns : List<&2, I.Known> <- show.told(wants)
        got : Maybe<&2, Cl.Got> <- show.lookup(L.Live.source(arg), wants, knowns)
        show.found(got, arg)

# a record, or one paragraph of it, and what its pointer points at; or the
# refusal when there is none
def show.record(+arg: String) -> IO(Result<&2, &2, String, Cl.Shown>):
  show.want(Cl.Cli.wants(arg), arg)

# a run file's text, or the refusal: that there is none of that name, or why
# the one there could not be read (laws/UnreadableIsNotMissing.bend)
def show.ran(
  res: Result<&1, &1, U32 & String, Maybe<&1, String>>,
  path: String,
  arg: String
) -> Result<&2, &2, String, Cl.Shown>:
  match res:
    case Fail{(code, why)}:
      Fail{Sys.err.os(code, why, path)}
    case Done{None{}}:
      Fail{"no run file " ++ arg}
    case Done{Some{text}}:
      Done{Cl.Shown{text, ""}}

# the run file at a path under the home
def show.run(path: String, +arg: String) -> IO(Result<&2, &2, String, Cl.Shown>):
  do IO<Result<&2, &2, String, Cl.Shown>>:
    +full : String <- St.Store.path(path)
    res : Result<&1, &1, U32 & String, String> <- Sys.file.read(full)
    return show.ran(M.Missing.read(String, res), full, arg)

# the run file the argument names, else the record
def show.pick(got: Maybe<&2, String>, +arg: String) -> IO(Result<&2, &2, String, Cl.Shown>):
  match got:
    case Some{path}:
      show.run(path, arg)
    case None{}:
      show.record(arg)

# a run file; or a record, or one paragraph of it, and what its pointer
# points at; or the refusal when there is none
def show.text(+arg: String) -> IO(Result<&2, &2, String, Cl.Shown>):
  show.pick(Cl.Cli.run(arg), arg)

# stderr's text, when there is any
def show.err(+err: String) -> IO(Unit):
  Bool.pick(IO(Unit), String.is_empty(err), IO.pure(Unit, Unit{}), IO.print_err(err))

# print a text and what goes to stderr, or stop with the refusal
def show.out(res: Result<&2, &2, String, Cl.Shown>) -> IO(Unit):
  match res:
    case Fail{why}:
      St.Store.die(Unit, why)
    case Done{Cl.Shown{out, +err}}:
      do IO<Unit>:
        IO.write(out)
        show.err(err)

# print each source with its records, paragraphs and shards
def run.sources() -> IO(Unit):
  do IO<Unit>:
    res : Result<&2, &2, String, Cl.Shown> <- sources.text()
    show.out(res)

# print a record, or one paragraph of it
def show(+arg: String) -> IO(Unit):  # noqa: L001 IO command: reads the log and the pointed-at file or repo
  do IO<Unit>:
    res : Result<&2, &2, String, Cl.Shown> <- show.text(arg)
    show.out(res)

# --- serve ---

# what the server tells a client about its tools
def serve.instructions() -> String:
  String.concat([
    "episteme returns verbatim, cited excerpts of the primary record: the records ingested ",
    "into it, one source each. Readers only ",
    "pick paragraphs; nothing is summarized, so answer from the excerpts and cite every ",
    "claim as <record id>#<n>: the id is on the excerpt's ### line, the number on the ",
    "paragraph's. Later excerpts are the current state. Call sources first ",
    "when unsure what to filter on; pass the narrowest filter that can hold the answer, ",
    "and since for recent work. A footer naming failed shards means those ",
    "shards were not read: report it, and never read their gap as the record saying nothing."])

# the tools episteme serves
def serve.srv() -> Server.Server:
  Mcp.server("episteme", Cl.Cli.version(), serve.instructions(), [
    Mcp.tool("ask",
      "Read every shard the filter hits for a question and return verbatim excerpts in time order, then a footer of the reads. Cost is the shards read: keep the filter narrow.",
      Cl.Cli.schema([Cl.Cli.prop("question", "The question, in plain words, with the names and terms the record would use"),
          Cl.Cli.prop("filter", "Sources to read, comma-separated: exact sources and prefixes ending in /, e.g. <kind>:<name> or <kind>:<prefix>/. Required; a filter the store refuses as too wide is refused with what to name instead"),
          Cl.Cli.prop("since", "Read only records at or after this UTC date or time: YYYY-MM-DD or YYYY-MM-DDTHH:MM:SS.mmmZ"),
          Cl.Cli.prop("author", "Return only excerpts by these authors, comma-separated, each a record's author as an excerpt header shows it (one that holds a comma, given alone). Set it whenever the question is about what one speaker said: the user's name for the user's own typed lines"),
          Cl.Cli.prop("depth", "Sift the run no deeper than this many tokens of paragraphs, returned and in run files: give the print budget when only what is returned will be used. Leave it out when the next page may be wanted")],
        ["question", "filter"])),
    Mcp.tool("show",
      "Return a whole record, or one paragraph of it, and what its pointer points at (a file line or a git patch).",
      Cl.Cli.schema([Cl.Cli.prop("id", "<record id> or <record id>#<n>, as cited in an excerpt; or runs/<run>/<file>, a run file an ask named")], ["id"])),
    Mcp.tool("sources",
      "List each source with its records, paragraphs and shards.",
      Cl.Cli.schema([], []))])

# an ask call: refused as its arguments read, else answered
def tool.ask(query: Result<&2, &2, String, T.Query>) -> IO(Result<&2, &2, String, String>):
  match query:
    case Fail{why}:
      IO.pure(Result<&2, &2, String, String>, Fail{why})
    case Done{T.Query{filter, since, who, question, depth}}:
      A.Ask.answer(filter, since, who, question, depth)

# a show or the sources as one text: the output, then what goes to stderr
def tool.shown(res: Result<&2, &2, String, Cl.Shown>) -> Result<&2, &2, String, String>:
  match res:
    case Fail{why}:
      Fail{why}
    case Done{Cl.Shown{+out, +err}}:
      Done{Bool.pick(String, String.is_empty(err), out, out ++ "\n" ++ err)}

# a tool call by name; ezmcp calls only the tools the table names
def tool.if(ask: Bool, shw: Bool, +args: Value.Json) -> IO(Result<&2, &2, String, String>):
  match ask shw:
    case True{} _:
      do IO<Result<&2, &2, String, String>>:
        refs : List<&2, F.Refusal> <- St.Store.refusals()
        tool.ask(T.Tool.ask(refs, args))
    case False{} True{}:
      do IO<Result<&2, &2, String, String>>:
        +id : String = Maybe.default(&2, String, Json.as_str(Json.get(args, "id")), "")
        res : Result<&2, &2, String, Cl.Shown> <- show.text(id)
        return tool.shown(res)
    case False{} False{}:
      do IO<Result<&2, &2, String, String>>:
        res : Result<&2, &2, String, Cl.Shown> <- sources.text()
        return tool.shown(res)

# end the process of a call: its text on stdout, and its status
def called.end(said: U32 & String) -> IO(Unit):
  (code, text) = said
  do IO<Unit>:
    IO.write(text)
    IO.exit(code)

# the arguments of a call, or stop
def called.args(got: Maybe<&2, Value.Json>) -> IO(Value.Json):
  match got:
    case None{}:
      St.Store.die(Value.Json, "a tool call's arguments are one JSON value")
    case Some{val}:
      IO.pure(Value.Json, val)

# the process of one tool call: its arguments from stdin, its answer or
# refusal to stdout
def called(+name: String) -> IO(Unit):  # noqa: L001 IO: the process of one tool call
  do IO<Unit>:
    text : String <- St.Store.input("/dev/stdin")
    args : Value.Json <- called.args(Json.parse(text))
    res : Result<&2, &2, String, String> <- tool.if(String.eq(name, "ask"), String.eq(name, "show"), args)
    called.end(C.Call.said(res))

# a text or the refusal, as a tool result
def serve.result(res: Result<&2, &2, String, String>) -> Rpc.Out:
  match res:
    case Fail{why}:
      Mcp.ok(Mcp.result.error(why))
    case Done{text}:
      Mcp.ok(Mcp.result.text(text))

# a call as it was heard, once what goes to stderr is there
def serve.heard(heard: C.Heard) -> IO(Rpc.Out):
  match heard:
    case C.Heard{res, err}:
      do IO<Rpc.Out>:
        show.err(String.trim_end(err))
        return serve.result(res)

# words as Process.run takes them
def serve.words(xs: List<&2, String>) -> List<String>:
  match xs:
    case Nil{}:
      []
    case Con{word, rest}:
      word <> serve.words(rest)

# a tool call in a process of its own, which is self with the words of a
# call; one of 49 days is given up
def serve.process(self: String, name: String, args: Value.Json) -> IO(Rpc.Out):
  do IO<Rpc.Out>:
    res : Result<&1, &1, U32 & String, U32 & (String & String)> <- Process.run(self,
      serve.words(C.Call.argv(name)), Json.print(args), C.Call.room(), 4294967295)
    serve.heard(C.Call.heard(res))

# a tool call, given whether it lacks what its tool cannot do without
def serve.if(lacks: Bool, self: String, name: String, args: Value.Json) -> IO(Rpc.Out):
  match lacks:
    case True{}:
      IO.pure(Rpc.Out, Mcp.refuse.params("show needs an id"))
    case False{}:
      serve.process(self, name, args)

# a tool call by its name: a show without an id is refused
def serve.named(self: String, +name: String, +args: Value.Json) -> IO(Rpc.Out):
  serve.if(Bool.and(String.eq(name, "show"), Maybe.is_none(&2, String, Json.as_str(Json.get(args, "id")))), self, name, args)

# the runner: one tool call
def serve.run(self: String, name: String, args: Value.Json) -> IO(Rpc.Out):
  serve.named(self, name, args)

# the path asked last, once it has answered as this episteme does; else the
# first of the rest that does, or stop
def serve.first(rest: List<&2, String>, last: String, own: Bool, +name: String) -> IO(String):
  match rest own:
    case _ True{}:
      IO.pure(String, last)
    case Nil{} False{}:
      St.Store.die(String, "serve runs itself anew for each call, and no episteme of this version answers at "
        ++ name ++ ": start it by its path")
    case Con{+path, more} False{}:
      do IO<String>:
        res : Result<&1, &1, U32 & String, U32 & (String & String)> <- Process.run(path,
          serve.words(C.Call.asks()), "", 65536, 60000)
        serve.first(more, path, C.Call.own(res, Cl.Cli.version()), name)

# the text a command printed, or none
def serve.printed(res: Result<&1, &1, U32 & String, U32 & (String & String)>) -> String:
  match res:
    case Fail{_why}:
      ""
    case Done{(_code, (out, _err))}:
      Maybe.default(&2, String, List.head(&2, String, String.lines(out)), "")

# this program's path, from the name it was started by
def serve.self(+name: String) -> IO(String):
  do IO<String>:
    cwd : Result<&1, &1, U32 & String, U32 & (String & String)> <- Process.run("/bin/sh", ["-c", "pwd"], "", 65536, 10000)
    dirs : String <- Sys.env.or("PATH", "")
    serve.first(C.Call.paths(serve.printed(cwd), dirs, name), "", False{}, name)

# the name this program was started by
def serve.name(words: List<String>) -> String:
  match words:
    case Nil{}:
      ""
    case Con{name, _rest}:
      name

# serve the tools as MCP over streamable HTTP at /mcp on host:port until the
# process stops (4294967295 connections), each connection on its own fork
def serve(+host: String, +port: U32) -> IO(Unit):  # noqa: L001 IO: serves MCP over HTTP until the process stops
  do IO<Unit>:
    words : List<String> <- IO.args()
    self : String <- serve.self(serve.name(words))
    IO.print_err("episteme: serving MCP at http://" ++ host ++ ":" ++ U32.show(port) ++ "/mcp")
    Mcp.http.serve_with(~String, ~serve.run, ~serve.srv(), ~"/mcp", ~[], self, (host, port), 4294967295, 0)

# store the records input, when there is one; a bare ingest only catches
# the shards up with the log
def ingest.pick(records: Maybe<&2, Shake.Matched>) -> IO(Unit):
  match records:
    case Some{+rm}:
      Recs.Records.run(Maybe.default(&2, String, Shake.get(rm, "input"), "-"), Shake.on(rm, "complete"))
    case None{}:
      IO.pure(Unit, Unit{})

# a reshard; else the notes given up if some were lost, the shards and the
# notes caught up with the log, then the records input
def ingest.locked(reshard: Bool, +found: Shake.Matched) -> IO(Unit):
  match reshard:
    case True{}:
      do IO<Unit>:
        n : U32 <- In.Ingest.reshard()
        IO.print("reshard: " ++ U32.show(n) ++ " shards")
    case False{}:
      do IO<Unit>:
        St.Store.ids.mend()
        In.Ingest.caught(True{})
        ingest.pick(Shake.sub_of(found, "records"))

# run ingest with what it bound, holding the lock from its first step to
# its last (Store.die and Store.exit remove it on a failure)
def ingest(+found: Shake.Matched) -> IO(Unit):  # noqa: L001 IO command: holds the store lock around the ingest
  do IO<Unit>:
    St.Store.lock()
    ingest.locked(Shake.on(found, "reshard"), found)
    St.Store.unlock()

# help when it was asked for, else the error and exit 2
def failed.help(path: Maybe<&2, List<&2, String>>, +err: Shake.ParseErr) -> IO(Unit):
  match path:
    case Some{p}:
      IO.write(Shake.help(Cl.Cli.spec(), p))
    case None{}:
      do IO<Unit>:
        IO.print_err(Shake.err_text(Cl.Cli.spec(), err))
        IO.exit(2)

# report a failed parse: help on stdout, anything else on stderr
def failed(+err: Shake.ParseErr) -> IO(Unit):  # noqa: L001 IO: prints help or the parse error and exits 2
  failed.help(Shake.help_path(err), err)

# ingest with its own bindings
def ingest.at(got: Maybe<&2, Shake.Matched>) -> IO(Unit):
  match got:
    case None{}:
      IO.pure(Unit, Unit{})
    case Some{m}:
      ingest(m)

# show with its own bindings
def show.at(got: Maybe<&2, Shake.Matched>) -> IO(Unit):
  match got:
    case None{}:
      IO.pure(Unit, Unit{})
    case Some{m}:
      show(Maybe.default(&2, String, Shake.get(m, "id"), ""))

# ask with its own bindings, exiting with its code
def ask.at(got: Maybe<&2, Shake.Matched>) -> IO(Unit):
  match got:
    case None{}:
      IO.pure(Unit, Unit{})
    case Some{+m}:
      do IO<Unit>:
        refs : List<&2, F.Refusal> <- St.Store.refusals()
        code : U32 <- A.Ask.run(refs, F.Filter.parse(Shake.get_all(m, "filter")),
          Shake.get(m, "since"), F.Filter.who(Shake.get(m, "author")),
          Maybe.default(&2, String, Shake.get(m, "question"), ""), Shake.on(m, "json"),
          Shake.get(m, "depth"))
        IO.exit(code)

# serve on the port when it read, else stop with exit 2
def serve.port(got: Maybe<&2, U32>, +host: String) -> IO(Unit):
  match got:
    case None{}:
      IO.die(Unit, 2, "episteme: --port must be a number")
    case Some{port}:
      serve(host, port)

# serve with its own bindings; a port that does not read is refused
def serve.at(got: Maybe<&2, Shake.Matched>) -> IO(Unit):
  match got:
    case None{}:
      IO.pure(Unit, Unit{})
    case Some{+m}:
      serve.port(U32.read(Maybe.default(&2, String, Shake.get(m, "port"), "18113")),
        Maybe.default(&2, String, Shake.get(m, "host"), "127.0.0.1"))

# eval-import with its own bindings
def import.at(got: Maybe<&2, Shake.Matched>) -> IO(Unit):
  match got:
    case None{}:
      IO.pure(Unit, Unit{})
    case Some{+m}:
      G.Gold.run(Maybe.default(&2, String, Shake.get(m, "dir"), ""),
        Maybe.default(&2, String, Shake.get(m, "questions"), ""),
        Maybe.default(&2, String, Shake.get(m, "corpus"), ""))

# eval with its own bindings, exiting with its code
def eval.at(got: Maybe<&2, Shake.Matched>) -> IO(Unit):
  match got:
    case None{}:
      IO.pure(Unit, Unit{})
    case Some{+m}:
      do IO<Unit>:
        code : U32 <- Ev.Eval.run(Maybe.default(&2, String, Shake.get(m, "questions"), ""),
          Maybe.default(&2, String, Shake.get(m, "label"), ""))
        IO.exit(code)

# the other commands by name: serve, eval-import, else eval
def command.eval(srv: Bool, imp: Bool, +found: Shake.Matched) -> IO(Unit):
  match srv imp:
    case True{} _:
      serve.at(Shake.sub_of(found, "serve"))
    case False{} True{}:
      import.at(Shake.sub_of(found, "eval-import"))
    case False{} False{}:
      eval.at(Shake.sub_of(found, "eval"))

# the command by name: ingest, sources, ask, show, else serve or an eval
# command
def command.if(ing: Bool, src: Bool, ask: Bool, shw: Bool, +name: String, +found: Shake.Matched) -> IO(Unit):
  match ing src ask shw:
    case True{} _ _ _:
      ingest.at(Shake.sub_of(found, "ingest"))
    case False{} True{} _ _:
      run.sources()
    case False{} False{} True{} _:
      ask.at(Shake.sub_of(found, "ask"))
    case False{} False{} False{} True{}:
      show.at(Shake.sub_of(found, "show"))
    case False{} False{} False{} False{}:
      command.eval(String.eq(name, "serve"), String.eq(name, "eval-import"), found)

# run the selected command
def command(+name: String, +found: Shake.Matched) -> IO(Unit):  # noqa: L001 IO: runs the selected command
  command.if(String.eq(name, "ingest"), String.eq(name, "sources"),
    String.eq(name, "ask"), String.eq(name, "show"), name, found)

# run a parse's command, or the top help when none was named
def run.matched(name: Maybe<&2, String>, +found: Shake.Matched) -> IO(Unit):
  match name:
    case None{}:
      IO.write(Shake.help(Cl.Cli.spec(), []))
    case Some{n}:
      command(n, found)

# run what the command line asks
def run(got: Result<&2, &2, Shake.ParseErr, Shake.Matched>) -> IO(Unit):  # noqa: L001 IO entry point
  match got:
    case Fail{err}:
      failed(err)
    case Done{+found}:
      run.matched(Shake.sub_name(found), found)

# run what the words after the program's name want: the process of a tool
# call, or a command
def main.of(want: C.Want, words: List<&2, String>) -> IO(Unit):
  match want:
    case C.Usual{}:
      run(Shake.parse(Cl.Cli.spec(), words))
    case C.Probe{}:
      IO.write(C.Call.ready(Cl.Cli.version()))
    case C.Called{name}:
      called(name)
    case C.Stray{}:
      IO.die(Unit, 2, "episteme: serve-call is how `episteme serve` runs a tool call, and not for people: use `episteme ask` or `episteme show`")

# the entry point
def main() -> IO(Unit):  # noqa: L001 IO entry point
  do IO<Unit>:
    +av : List<&2, String> <- Shake.argv()
    main.of(C.Call.want(av), av)
