# episteme/src/filter: a question's source filter, since and authors, which
# shards it reads, which records it asks for and whether it may be asked at all.
# Pure: no IO.
import Base
import ./record.bend as R
import ./shard.bend as S
import ./excerpt.bend as E

# one selector: a source value to equal, or a prefix to start with
type Sel is Data:
  Exact{text: String}
  Prefix{text: String}

# a non-empty piece as a selector: a prefix when it ends in /, else exact
def Filter.sel.if(piece: String, slash: Bool) -> Sel:
  match slash:
    case True{}:
      Prefix{piece}
    case False{}:
      Exact{piece}

# the selector of a piece ahead of rest, or rest when the piece is empty
def Filter.piece(+piece: String, rest: List<&2, Sel>) -> List<&2, Sel>:
  match piece:
    case SNil{}:
      rest
    case SCon{_h, _t}:
      Filter.sel.if(piece, String.ends_with(piece, "/")) <> rest

# the selectors of pieces ahead of rest, each with its surrounding
# whitespace trimmed
def Filter.pieces(ps: List<&2, String>, rest: List<&2, Sel>) -> List<&2, Sel>:
  match ps:
    case Nil{}:
      rest
    case Con{p, more}:
      Filter.piece(String.trim(p), Filter.pieces(more, rest))

# the --filter values as selectors: each split at commas, pieces trimmed,
# empty pieces dropped
def Filter.parse(args: List<&2, String>) -> List<&2, Sel>:
  match args:
    case Nil{}:
      []
    case Con{arg, more}:
      Filter.pieces(String.split(arg, ','), Filter.parse(more))

# True when sel selects the source src
def Filter.selects(sel: Sel, +src: String) -> Bool:
  match sel:
    case Exact{text}:
      String.eq(src, text)
    case Prefix{text}:
      String.starts_with(src, text)

# True when some selector of sels selects the source src
def Filter.picks(+sels: List<&2, Sel>, +src: String) -> Bool:
  match sels:
    case Nil{}:
      False{}
    case Con{sel, rest}:
      List.any.if(_u => Filter.picks(rest, src), Filter.selects(sel, src))

# True when a source directory is read: its name reads back
# (Shard.undir) as a source some selector of sels selects; a name that is
# no source's is never read
def Filter.reads.of(+sels: List<&2, Sel>, got: Maybe<&2, String>) -> Bool:
  match got:
    case None{}:
      False{}
    case Some{+src}:
      Filter.picks(sels, src)

# True when ask reads the source directory named name
def Filter.reads(+sels: List<&2, Sel>, +name: String) -> Bool:
  Filter.reads.of(sels, S.Shard.undir(name))

# the directory of the source sel names among those of the others, or None
# when sel is a prefix or one of the others is
def Filter.dirs.put(sel: Sel, more: Maybe<&2, List<&2, String>>) -> Maybe<&2, List<&2, String>>:
  match sel more:
    case Exact{text} Some{names}:
      Some{S.Shard.insert(names, S.Shard.dir(text))}
    case _ _:
      None{}

# the directories of the sources sels names, in name order, each once, or
# None when a selector is a prefix: which sources it selects only a listing
# says (laws/NamedSourcesNeedNoListing.bend)
def Filter.dirs(sels: List<&2, Sel>) -> Maybe<&2, List<&2, String>>:
  match sels:
    case Nil{}:
      Some{[]}
    case Con{sel, rest}:
      Filter.dirs.put(sel, Filter.dirs(rest))

# True when a shard with these sources is read: some selector of sels selects
# one of them
def Filter.hits(+sels: List<&2, Sel>, sources: List<&2, String>) -> Bool:
  match sources:
    case Nil{}:
      False{}
    case Con{src, rest}:
      List.any.if(_u => Filter.hits(sels, rest), Filter.picks(sels, src))

# --- selectors that select nothing ---

# a selector as a filter spells it
def Filter.text(sel: Sel) -> String:
  match sel:
    case Exact{text}:
      text
    case Prefix{text}:
      text

# True when a selector selects a source of some shard, each given by its
# sources
def Filter.met(+sel: Sel, shards: List<&2, List<&2, String>>) -> Bool:
  match shards:
    case Nil{}:
      False{}
    case Con{srcs, rest}:
      List.any.if(_u => Filter.met(sel, rest), Filter.hits([sel], srcs))

# a selector's text ahead of rest, or rest when it was met
def Filter.unmet.if(met: Bool, text: String, rest: List<&2, String>) -> List<&2, String>:
  match met:
    case True{}:
      rest
    case False{}:
      text <> rest

# the selectors of a filter that select no source of the shards it hits
def Filter.unmet(sels: List<&2, Sel>, +shards: List<&2, List<&2, String>>) -> List<&2, String>:
  match sels:
    case Nil{}:
      []
    case Con{+sel, rest}:
      Filter.unmet.if(Filter.met(sel, shards), Filter.text(sel), Filter.unmet(rest, shards))

# the line that says which selectors select no source, "" when all do
def Filter.unmet.line(texts: List<&2, String>) -> String:
  match texts:
    case Nil{}:
      ""
    case Con{text, rest}:
      String.concat(["no source matches ", String.join(text <> rest, ", "),
        "; run \"episteme sources\" to list them"])

# --- refusals ---

# a selector the store refuses, and the message a filter holding it is
# refused with
type Refusal is Data:
  Refusal{sel: Sel, why: String}

# the refusal of a selector's text and its message: a prefix when the text
# ends in /, else exact, as Filter.parse reads a piece
def Filter.refusal(+text: String, why: String) -> Refusal:
  Refusal{Filter.sel.if(text, String.ends_with(text, "/")), why}

# the refusal of a filter that names no source
def Filter.required() -> String:
  "a filter is required; run \"episteme sources\" to list them"

# True when sel selects every source the refused selector r selects: the
# same exact source, or a prefix of r's text
def Filter.covers(r: Sel, sel: Sel) -> Bool:
  match r sel:
    case Exact{t} Exact{s}:
      String.eq(s, t)
    case Exact{t} Prefix{p}:
      String.starts_with(t, p)
    case Prefix{t} Prefix{p}:
      String.starts_with(t, p)
    case Prefix{_t} Exact{_s}:
      False{}

# Some{why} when hit, else what the rest says
def Filter.why.if(hit: Bool, why: String, more: Unit -> Maybe<&2, String>) -> Maybe<&2, String>:
  match hit:
    case True{}:
      Some{why}
    case False{}:
      more(Unit{})

# the message of the first refusal of refs whose selector sel covers, or
# None
def Filter.why(refs: List<&2, Refusal>, +sel: Sel) -> Maybe<&2, String>:
  match refs:
    case Nil{}:
      None{}
    case Con{ref, rest}:
      match ref:
        case Refusal{r, why}:
          Filter.why.if(Filter.covers(r, sel), why, _u => Filter.why(rest, sel))

# the message of the first selector of sels that some refusal of refs
# covers, or None
def Filter.whys(+refs: List<&2, Refusal>, sels: List<&2, Sel>) -> Maybe<&2, String>:
  match sels:
    case Nil{}:
      None{}
    case Con{+sel, rest}:
      Maybe.or(&2, String, Filter.why(refs, sel), Filter.whys(refs, rest))

# Fail with the message when there is one, else Done
def Filter.check.if(got: Maybe<&2, String>) -> Result<&2, &2, String, Unit>:
  match got:
    case Some{why}:
      Fail{why}
    case None{}:
      Done{Unit{}}

# Done, or Fail: with Filter.required() when sels is empty, else with the
# message of the first selector a refusal of refs covers
def Filter.check(+refs: List<&2, Refusal>, sels: List<&2, Sel>) -> Result<&2, &2, String, Unit>:
  match sels:
    case Nil{}:
      Fail{Filter.required()}
    case Con{sel, rest}:
      Filter.check.if(Filter.whys(refs, sel <> rest))

# --- since ---

# True when ch fits the pattern code point pc: a digit for d, else pc itself
def Filter.fits.if(digit: Bool, ch: Char, pc: Char) -> Bool:
  match digit:
    case True{}:
      Char.is_digit(ch)
    case False{}:
      Char.is_eq(ch, pc)

# True when the text fits the pattern code point by code point
def Filter.shaped(text: String, pat: String) -> Bool:
  match text pat:
    case SNil{} SNil{}:
      True{}
    case SCon{ch, rest} SCon{+pc, more}:
      List.all.if(_u => Filter.shaped(rest, more), Filter.fits.if(Char.is_eq(pc, 'd'), ch, pc))
    case _ _:
      False{}

# True when the text is a full time, YYYY-MM-DDTHH:MM:SS.mmmZ
def Filter.full(text: String) -> Bool:
  Filter.shaped(text, "dddd-dd-ddTdd:dd:dd.dddZ")

# the since of a date at midnight UTC, of a full time as it is, else None
def Filter.since.if(day: Bool, full: Bool, +text: String) -> Maybe<&2, String>:
  match day full:
    case True{} _:
      Some{text ++ "T00:00:00.000Z"}
    case False{} True{}:
      Some{text}
    case False{} False{}:
      None{}

# a --since value as a time to compare records' ts with: YYYY-MM-DD is its
# midnight UTC, YYYY-MM-DDTHH:MM:SS.mmmZ is kept, anything else is None
def Filter.since(+text: String) -> Maybe<&2, String>:
  Filter.since.if(Filter.shaped(text, "dddd-dd-dd"),
    Filter.full(text), text)

# the since read from a given value, or the refusal naming it
def Filter.since.at(got: Maybe<&2, String>, +arg: String) -> Result<&2, &2, String, Maybe<&2, String>>:
  match got:
    case None{}:
      Fail{"--since takes YYYY-MM-DD or YYYY-MM-DDTHH:MM:SS.mmmZ, not " ++ arg}
    case Some{since}:
      Done{Some{since}}

# the --since value read: no since when none was given
def Filter.since.arg(arg: Maybe<&2, String>) -> Result<&2, &2, String, Maybe<&2, String>>:
  match arg:
    case None{}:
      Done{None{}}
    case Some{+text}:
      Filter.since.at(Filter.since(text), text)

# True when some item of its holds a record at or after since
def Filter.newer(its: List<&2, S.Item>, +since: String) -> Bool:
  match its:
    case Nil{}:
      False{}
    case Con{it, rest}:
      match it:
        case S.Item{rec, _from, _upto}:
          List.any.if(_u => Filter.newer(rest, since),
            String.is_ge(E.Excerpt.ts(rec), since))

# True when the shard holds a record at or after since
def Filter.fresh(sh: S.Shard, +since: String) -> Bool:
  match sh:
    case S.Shard{_n, items, _sources, _chars, _frozen}:
      Filter.newer(items, since)

# the shards of ss, in order, that hold a record at or after since
def Filter.recent.go(ss: List<&2, S.Shard>, +since: String) -> List<&2, S.Shard>:
  match ss:
    case Nil{}:
      []
    case Con{+sh, rest}:
      List.filter.put(S.Shard, sh, Filter.recent.go(rest, since), Filter.fresh(sh, since))

# the shards a question with this since reads: all of ss without one
def Filter.recent(since: Maybe<&2, String>, ss: List<&2, S.Shard>) -> List<&2, S.Shard>:
  match since:
    case None{}:
      ss
    case Some{+t}:
      Filter.recent.go(ss, t)

# --- the authors ---

# a non-empty piece ahead of rest, or rest when the piece is empty
def Filter.who.piece(+piece: String, rest: List<&2, String>) -> List<&2, String>:
  match piece:
    case SNil{}:
      rest
    case SCon{_h, _t}:
      piece <> rest

# the pieces, each with its surrounding whitespace trimmed, the empty ones
# dropped, in order
def Filter.who.pieces(ps: List<&2, String>) -> List<&2, String>:
  match ps:
    case Nil{}:
      []
    case Con{p, more}:
      Filter.who.piece(String.trim(p), Filter.who.pieces(more))

# True when the author is one of who
def Filter.named(who: List<&2, String>, +author: String) -> Bool:
  match who:
    case Nil{}:
      False{}
    case Con{name, rest}:
      List.any.if(_u => Filter.named(rest, author), String.eq(author, name))

# the pieces' names, and behind them the whole value unless it is one of
# them: a name may hold a comma. None when there are no pieces
def Filter.who.whole(+names: List<&2, String>, +whole: String) -> List<&2, String>:
  match names:
    case Nil{}:
      []
    case Con{+name, +rest}:
      Bool.pick(List<&2, String>, Filter.named(name <> rest, whole), name <> rest,
        List.append(&2, String, name <> rest, [whole]))

# the authors an --author value names: split at commas, pieces trimmed,
# empty pieces dropped, and the whole of a value that holds a comma, for it
# may be one name; none without the value
def Filter.who(arg: Maybe<&2, String>) -> List<&2, String>:
  match arg:
    case None{}:
      []
    case Some{+text}:
      Filter.who.whole(Filter.who.pieces(String.split(text, ',')), String.trim(text))

# --- the records asked for ---

# True when a record's ts is at or after the since, or there is none
def Filter.timely(since: Maybe<&2, String>, ts: String) -> Bool:
  match since:
    case None{}:
      True{}
    case Some{at}:
      String.is_ge(ts, at)

# True when a record's author is one of who, or who names none
def Filter.spoken(who: List<&2, String>, author: String) -> Bool:
  match who:
    case Nil{}:
      True{}
    case Con{name, rest}:
      Filter.named(name <> rest, author)

# True when a question with this since and these authors asks for the record
def Filter.fits(since: Maybe<&2, String>, who: List<&2, String>, +rec: R.Record) -> Bool:
  Bool.and(Filter.timely(since, E.Excerpt.ts(rec)), Filter.spoken(who, E.Excerpt.author(rec)))

# lab ahead of rest unless its record is asked for
def Filter.others.put(fits: Bool, lab: S.Shard.Label(), rest: List<&2, S.Shard.Label()>) -> List<&2, S.Shard.Label()>:
  match fits:
    case True{}:
      rest
    case False{}:
      lab <> rest

# the labels, from p<idx> on, of the paragraphs of ps whose record a question
# with this since and these authors does not ask for
def Filter.others.go(
  ps: List<&2, S.Shard.Line()>,
  +idx: U32,
  +since: Maybe<&2, String>,
  +who: List<&2, String>
) -> List<&2, S.Shard.Label()>:
  match ps:
    case Nil{}:
      []
    case Con{line, rest}:
      match line:
        case (+rec, pa):
          Filter.others.put(Filter.fits(since, who, rec),
            (S.Shard.label(idx), (E.Excerpt.id(rec), E.Excerpt.n(pa))),
            Filter.others.go(rest, U32.inc(idx), since, who))

# a shard's labels of the paragraphs whose record a question with this since
# and these authors does not ask for
def Filter.others(sh: S.Shard, +since: Maybe<&2, String>, +who: List<&2, String>) -> List<&2, S.Shard.Label()>:
  match sh:
    case S.Shard{_n, items, _sources, _chars, _frozen}:
      Filter.others.go(S.Shard.lines(items), 1, since, who)
