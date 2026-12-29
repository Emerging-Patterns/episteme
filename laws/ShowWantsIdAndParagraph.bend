# `episteme show <arg>` (and the `show` tool) shows the record whose id is the
# whole of `arg`, if there is one; else, when `arg` is `<id>#<n>`, paragraph
# `n` of the record with the id before the last `#`.
#
# A record may have any id but "", one that ends in `#<n>` too, and `ask`
# cites a paragraph as `<id>#<n>`. So `A5#2` can be the record `A5#2` or
# paragraph 2 of `A5`. `Cli.wants(arg)` names both, the record first, and
# `Cli.chosen` takes the first of them that is found: when both are there the
# record with the whole id wins (`whole_wins`), and paragraph 2 of `A5` is
# read in `show A5`. Where the whole id won nothing the paragraph is shown
# (`else_paragraph`). Only the last `#` can name a paragraph, and only a
# number after it with an id before it does: `a#b`, and `#3`, name a record
# alone. "" names nothing, and is refused before the store is read: every
# record has an id (laws/EmptyIdLineIsNoRecord.bend).
#
# Trusted, not proved: main.bend looks up each of what is wanted, in the
# source it names first and then in the log (laws/ShowFindsAnyId.bend), and
# gives `Cli.chosen` what it found of each, in order.
import Base
import ../src/record.bend as R
import ../src/cli.bend as Cl

# LAW: a number after the last `#` names the paragraph of the id before it,
# after the record with the whole id
law want_numbered:
  for +arg: String
  for chr: Char
  for rest: String
  for +num: String
  for +n: U32
  for cut: {Cl.Cli.cut.last(arg, '#') == Some{Cl.Cut{SCon{chr, rest}, num}} : Maybe<&2, Cl.Cut>}
  for read: {U32.read(num) == Some{n} : Maybe<&2, U32>}
  {Cl.Cli.wants(arg) == [Cl.Want{arg, None{}}, Cl.Want{SCon{chr, rest}, Some{n}}] : List<&2, Cl.Want>}

# LAW: text after the last `#` that is no number leaves the record alone
law want_unnumbered:
  for +arg: String
  for id: String
  for +num: String
  for cut: {Cl.Cli.cut.last(arg, '#') == Some{Cl.Cut{id, num}} : Maybe<&2, Cl.Cut>}
  for read: {U32.read(num) == None{} : Maybe<&2, U32>}
  {Cl.Cli.wants(arg) == [Cl.Want{arg, None{}}] : List<&2, Cl.Want>}

# LAW: and so does a number with no id before it
law want_unnamed:
  for +arg: String
  for +num: String
  for cut: {Cl.Cli.cut.last(arg, '#') == Some{Cl.Cut{"", num}} : Maybe<&2, Cl.Cut>}
  {Cl.Cli.wants(arg) == [Cl.Want{arg, None{}}] : List<&2, Cl.Want>}

# LAW: an argument with no `#`, unless it is "", is the whole id
law want_uncut:
  for +chr: Char
  for +rest: String
  for cut: {Cl.Cli.cut.last(SCon{chr, rest}, '#') == None{} : Maybe<&2, Cl.Cut>}
  {Cl.Cli.wants(SCon{chr, rest}) == [Cl.Want{SCon{chr, rest}, None{}}] : List<&2, Cl.Want>}

# LAW: the record with the whole id wins, whatever else is found
law whole_wins:
  for +chr: Char
  for +rest: String
  for rec: R.Record
  for finds: List<&2, Maybe<&2, R.Record>>
  {Cl.Cli.chosen(Cl.Cli.wants(SCon{chr, rest}), Some{rec} <> finds) == Some{Cl.Got{rec, None{}}} : Maybe<&2, Cl.Got>}

# LAW: else the paragraph of the record before the last `#`
law else_paragraph:
  for +arg: String
  for chr: Char
  for rest: String
  for +num: String
  for +n: U32
  for rec: R.Record
  for cut: {Cl.Cli.cut.last(arg, '#') == Some{Cl.Cut{SCon{chr, rest}, num}} : Maybe<&2, Cl.Cut>}
  for read: {U32.read(num) == Some{n} : Maybe<&2, U32>}
  {Cl.Cli.chosen(Cl.Cli.wants(arg), [None{}, Some{rec}]) == Some{Cl.Got{rec, Some{n}}} : Maybe<&2, Cl.Got>}

# LAW: an example: only the last `#` names a paragraph
law want_example:
  for u: Unit
  {[Cl.Cli.wants("claude:abc#3"), Cl.Cli.wants("a#b#12"), Cl.Cli.wants("a#b"), Cl.Cli.wants("ab"),
      Cl.Cli.wants("#3"), Cl.Cli.wants("")]
    == [[Cl.Want{"claude:abc#3", None{}}, Cl.Want{"claude:abc", Some{3}}],
      [Cl.Want{"a#b#12", None{}}, Cl.Want{"a#b", Some{12}}], [Cl.Want{"a#b", None{}}], [Cl.Want{"ab", None{}}],
      [Cl.Want{"#3", None{}}], []]
    : List<&2, List<&2, Cl.Want>>}
