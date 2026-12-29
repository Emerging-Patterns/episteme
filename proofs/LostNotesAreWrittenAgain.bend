# proofs of laws/LostNotesAreWrittenAgain.bend
import Base
import ../src/ids.bend as I
import ../laws/LostNotesAreWrittenAgain.bend as Laws
import ../laws/ShowFindsAnyId.bend as F

# whatever comes before it, text ends as a whole file of notes
def Ending(+text: String) -> Type:
  @a:Char -> @b:Char -> @c:Char -> @d:Char -> {I.Ids.whole(Laws.last(text, a, b, c, d)) == True{} : Bool}

# text ahead of one that ends so ends so
def ahead(text: String, +more: String, h: Ending(more)) -> Ending(String.append(text, more)):
  match text:
    case SNil{}:
      h
    case SCon{chr, rest}:
      _a => b => c => d => ahead(rest, more, h)(b)(c)(d)(chr)

# the notes of a file ahead of its end
def written(notes: List<&2, I.Note>) -> Ending(I.Ids.text(notes, I.Ids.end())):
  match notes:
    case Nil{}:
      _a => _b => _c => _d => {==}
    case Con{I.Note{key, +num, +off}, +rest}:
      +more = I.Ids.text(rest, I.Ids.end())
      ahead(U32.show(key), " " ++ U32.show(num) ++ " " ++ U32.show(off) ++ "\n" ++ more,
        ahead(" ", U32.show(num) ++ " " ++ U32.show(off) ++ "\n" ++ more,
          ahead(U32.show(num), " " ++ U32.show(off) ++ "\n" ++ more,
            ahead(" ", U32.show(off) ++ "\n" ++ more,
              ahead(U32.show(off), "\n" ++ more,
                ahead("\n", more, written(rest)))))))

def Laws.written_is_whole(notes, a, b, c, d):
  written(notes)(a)(b)(c)(d)

# a whole one ahead of others is not a lost one
def whole_on(
  +end: String,
  +rest: List<&2, String>,
  e: {I.Ids.whole(end) == True{} : Bool},
  r: {I.Ids.lost(rest) == False{} : Bool}
) -> {I.Ids.lost(end <> rest) == False{} : Bool}:
  %Equal.sym(Bool, I.Ids.whole(end), True{}, e) : {Bool.or(Bool.not(_), I.Ids.lost(rest)) == False{} : Bool}
  r

def Laws.none_lost(shelves):
  match shelves:
    case Nil{}:
      {==}
    case Con{+notes, +rest}:
      whole_on(Laws.last(I.Ids.text(notes, I.Ids.end()), ' ', ' ', ' ', ' '), Laws.ends(rest),
        written(notes)(' ')(' ')(' ')(' '), Laws.none_lost(rest))

# what is lost is, whether the one before it is or not
def or_true(one: Bool) -> {Bool.or(one, True{}) == True{} : Bool}:
  match one:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.one_lost_is_lost(before, end, after, e):
  match before:
    case Nil{}:
      %Equal.sym(Bool, I.Ids.whole(end), False{}, e) : {Bool.or(Bool.not(_), I.Ids.lost(after)) == True{} : Bool}
      {==}
    case Con{one, rest}:
      %Equal.sym(Bool, I.Ids.lost(List.append(&2, String, rest, end <> after)), True{},
        Laws.one_lost_is_lost(rest, end, after, e)) : {Bool.or(Bool.not(I.Ids.whole(one)), _) == True{} : Bool}
      or_true(Bool.not(I.Ids.whole(one)))

def Laws.given_up_counts_for_nothing(_shelf):
  {==}

def Laws.given_up_shows_the_same(id, _shelf, log, hn, hb, hm):
  F.lost_notes_read_the_log(id, 0, [], log, hn, hb, hm)

def Laws.cut_example(_u):
  {==}
