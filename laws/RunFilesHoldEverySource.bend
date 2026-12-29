# Every excerpt of a run that is not printed whole is in the run file
# INDEX.md names for its source, whatever the sources are called.
#
# `ask` writes what a run's readers named to files of its own directory
# (laws/NextBestAreInPages.bend says when): INDEX.md, the pages, and the
# excerpts of each source to `Read.file(source)`, the source's name with
# every / as _, then .md. INDEX.md has a line for each source, that file
# first. Names that differ can give one file (n:a/b and n:a_b), and a name
# can be INDEX or page-2, so the files are written by file and not by source:
# `Read.files(Read.filed(xs))` is the distinct files of the excerpts `xs`,
# each written once, with `Read.of_file(file, Read.filed(xs))`, every excerpt
# of every source whose file it is.
#
# So the file of each excerpt's source is among those written
# (`file_written`) and holds the excerpt (`file_holds`); no source's file is
# INDEX.md or a page, since none starts as they do (`file_apart`,
# `page_starts`); and it is a name in the run's own directory, without a /,
# that a file system takes, at most 255 octets (`file_plain`): a source's
# directory name may be 255 octets by itself
# (laws/IngestKeepsRecordsThatFit.bend), so a name too long for a file is cut
# to 60 code points.
import Base
import ../src/excerpt.bend as E
import ../src/read.bend as Rd
import ./defs/FileNames.bend as D1
import ./defs/ListMembership.bend as D2
import ./defs/Specification.bend as D3

# True when no code point of a text is /
def no_slash(str: String) -> Bool:
  match str:
    case SNil{}:
      True{}
    case SCon{chr, rest}:
      Bool.and(Bool.not(Char.is_eq(chr, '/')), no_slash(rest))

# an excerpt's source
def source(+ex: E.Ex) -> String:
  D3.rec.source(D3.ex.rec(ex))

# LAW: the run file of an excerpt's source is among those written
law file_written:
  for +xs: List<&2, E.Ex>
  for +x: E.Ex
  for h: D2.Elem(E.Ex, x, xs)
  {D3.mem(Rd.Read.file(source(x)), Rd.Read.files(Rd.Read.filed(xs))) == True{} : Bool}

# LAW: and it holds the excerpt
law file_holds:
  for +xs: List<&2, E.Ex>
  for +x: E.Ex
  for h: D2.Elem(E.Ex, x, xs)
  D2.Elem(E.Ex, x, Rd.Read.of_file(Rd.Read.file(source(x)), Rd.Read.filed(xs)))

# LAW: no source's run file starts as INDEX.md or a page's does
law file_apart:
  for +src: String
  Pair({String.starts_with(Rd.Read.file(src), "INDEX") == False{} : Bool},
    {String.starts_with(Rd.Read.file(src), "page-") == False{} : Bool})

# LAW: a page's run file starts with page-
law page_starts:
  for k: Nat
  {String.starts_with(Rd.Read.page.file(k), "page-") == True{} : Bool}

# LAW: a source's run file has no / in its name, and is at most 255 octets
law file_plain:
  for +src: String
  Pair({no_slash(Rd.Read.file(src)) == True{} : Bool},
    {Nat.is_le(D1.octets(Rd.Read.file(src)), 255n) == True{} : Bool})

# LAW: an example: sources whose names fall together, or on the index or a
# page, and one that does not
law file_example:
  for u: Unit
  {[Rd.Read.file("n:a/b"), Rd.Read.file("n:a_b"), Rd.Read.file("INDEX"), Rd.Read.file("page-2")]
    == ["n:a_b.md", "n:a_b.md", "_INDEX.md", "_page-2.md"] : List<&2, String>}
