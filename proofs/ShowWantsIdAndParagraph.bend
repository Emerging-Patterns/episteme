# proofs of laws/ShowWantsIdAndParagraph.bend
import Base
import ../src/cli.bend as Cl
import ../laws/ShowWantsIdAndParagraph.bend as Laws

# a cut is something
def cut_told(m: Maybe<&2, Cl.Cut>) -> Type:
  match m:
    case None{}:
      Empty
    case Some{_cut}:
      Unit

# an argument that was cut is not ""
def not_empty(+cut: Cl.Cut, e: {Cl.Cli.cut.last("", '#') == Some{cut} : Maybe<&2, Cl.Cut>}) -> Empty:
  (%Equal.sym(Maybe<&2, Cl.Cut>, Cl.Cli.cut.last("", '#'), Some{cut}, e) : cut_told(_)
    Unit{})

def Laws.want_numbered(arg, chr, rest, num, n, cut, read):
  match arg:
    case SNil{}:
      Empty.absurd({[] == [Cl.Want{"", None{}}, Cl.Want{SCon{chr, rest}, Some{n}}] : List<&2, Cl.Want>},
        not_empty(Cl.Cut{SCon{chr, rest}, num}, cut))
    case SCon{+one, +more}:
      %Equal.sym(Maybe<&2, Cl.Cut>, Cl.Cli.cut.last(SCon{one, more}, '#'), Some{Cl.Cut{SCon{chr, rest}, num}}, cut)
        : {Cl.Want{SCon{one, more}, None{}} <> Cl.Cli.wants.cut(_)
          == [Cl.Want{SCon{one, more}, None{}}, Cl.Want{SCon{chr, rest}, Some{n}}] : List<&2, Cl.Want>}
      %Equal.sym(Maybe<&2, U32>, U32.read(num), Some{n}, read)
        : {Cl.Want{SCon{one, more}, None{}} <> Cl.Cli.wants.num(_, SCon{chr, rest})
          == [Cl.Want{SCon{one, more}, None{}}, Cl.Want{SCon{chr, rest}, Some{n}}] : List<&2, Cl.Want>}
      {==}

def Laws.want_unnumbered(arg, id, num, cut, read):
  match arg:
    case SNil{}:
      Empty.absurd({[] == [Cl.Want{"", None{}}] : List<&2, Cl.Want>}, not_empty(Cl.Cut{id, num}, cut))
    case SCon{+one, +more}:
      %Equal.sym(Maybe<&2, Cl.Cut>, Cl.Cli.cut.last(SCon{one, more}, '#'), Some{Cl.Cut{id, num}}, cut)
        : {Cl.Want{SCon{one, more}, None{}} <> Cl.Cli.wants.cut(_) == [Cl.Want{SCon{one, more}, None{}}]
          : List<&2, Cl.Want>}
      %Equal.sym(Maybe<&2, U32>, U32.read(num), None{}, read)
        : {Cl.Want{SCon{one, more}, None{}} <> Cl.Cli.wants.num(_, id) == [Cl.Want{SCon{one, more}, None{}}]
          : List<&2, Cl.Want>}
      {==}

# a number of no id names nothing
def unnamed(num: Maybe<&2, U32>) -> {Cl.Cli.wants.num(num, "") == [] : List<&2, Cl.Want>}:
  match num:
    case None{}:
      {==}
    case Some{_n}:
      {==}

def Laws.want_unnamed(arg, num, cut):
  match arg:
    case SNil{}:
      Empty.absurd({[] == [Cl.Want{"", None{}}] : List<&2, Cl.Want>}, not_empty(Cl.Cut{"", num}, cut))
    case SCon{+one, +more}:
      %Equal.sym(Maybe<&2, Cl.Cut>, Cl.Cli.cut.last(SCon{one, more}, '#'), Some{Cl.Cut{"", num}}, cut)
        : {Cl.Want{SCon{one, more}, None{}} <> Cl.Cli.wants.cut(_) == [Cl.Want{SCon{one, more}, None{}}]
          : List<&2, Cl.Want>}
      %Equal.sym(List<&2, Cl.Want>, Cl.Cli.wants.num(U32.read(num), ""), [], unnamed(U32.read(num)))
        : {Cl.Want{SCon{one, more}, None{}} <> _ == [Cl.Want{SCon{one, more}, None{}}] : List<&2, Cl.Want>}
      {==}

def Laws.want_uncut(chr, rest, cut):
  %Equal.sym(Maybe<&2, Cl.Cut>, Cl.Cli.cut.last(SCon{chr, rest}, '#'), None{}, cut)
    : {Cl.Want{SCon{chr, rest}, None{}} <> Cl.Cli.wants.cut(_) == [Cl.Want{SCon{chr, rest}, None{}}]
      : List<&2, Cl.Want>}
  {==}

def Laws.whole_wins(_chr, _rest, _rec, _finds):
  {==}

def Laws.else_paragraph(arg, chr, rest, num, n, rec, cut, read):
  %Equal.sym(List<&2, Cl.Want>, Cl.Cli.wants(arg), [Cl.Want{arg, None{}}, Cl.Want{SCon{chr, rest}, Some{n}}],
    Laws.want_numbered(arg, chr, rest, num, n, cut, read))
    : {Cl.Cli.chosen(_, [None{}, Some{rec}]) == Some{Cl.Got{rec, Some{n}}} : Maybe<&2, Cl.Got>}
  {==}

def Laws.want_example(_u):
  {==}
