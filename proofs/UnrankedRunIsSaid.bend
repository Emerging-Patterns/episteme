# proofs of laws/UnrankedRunIsSaid.bend
import Base
import ../src/excerpt.bend as E
import ../src/read.bend as Rd
import ezjson@1.5.0.0/main.bend as Json
import ezjson@1.5.0.0/src/value.bend as Value
import ../laws/UnrankedRunIsSaid.bend as Laws

# a note that is there, cut, else "", is the specification's
law cut_eq:
  for got: Maybe<&2, String>
  {Rd.Read.note.cut(got) == Laws.cut_or_none(got) : String}

def cut_eq(got):
  match got:
    case Some{_text}:
      {==}
    case None{}:
      {==}

# a parsed answer's note is the specification's
law note_eq:
  for got: Maybe<&2, Value.Json>
  {Rd.Read.note.of(got) == Laws.note(got) : String}

def note_eq(got):
  match got:
    case Some{js}:
      cut_eq(Json.as_str(Json.get(js, "note")))
    case None{}:
      {==}

# an answer that does not say ranked, by its status
law not_eq:
  for broke: Bool
  for +status: U32
  for +text: String
  for names: List<&2, Rd.Name>
  for inst: String
  {Rd.Read.heard.not(broke, status, text) == Laws.heard_by(False{}, broke, status, text, names, inst) : Rd.Heard}

def not_eq(broke, _status, _text, _names, _inst):
  match broke:
    case True{}:
      {==}
    case False{}:
      {==}

# an answer by whether it says ranked
law if_eq:
  for ranked: Bool
  for +status: U32
  for +text: String
  for +names: List<&2, Rd.Name>
  for +inst: String
  {Rd.Read.heard.if(ranked, status, text, names, inst)
    == Laws.heard_by(ranked, U32.is_ge(status, 500), status, text, names, inst) : Rd.Heard}

def if_eq(ranked, status, text, names, inst):
  match ranked:
    case True{}:
      Equal.cong(String, Rd.Heard, z => Rd.Ranked{Rd.Read.told(status, text, names, inst), z},
        Rd.Read.note.of(Json.parse(text)), Laws.note(Json.parse(text)), note_eq(Json.parse(text)))
    case False{}:
      not_eq(U32.is_ge(status, 500), status, text, names, inst)

def Laws.heard(status, text, names, inst):
  if_eq(Rd.Read.ranked(status, text), status, text, names, inst)

def Laws.broken_is_not_ranked(_text):
  {==}

def Laws.broken_example(_names, _inst):
  {==}

def Laws.missing_example(_names, _inst):
  {==}

def Laws.note_example(_inst):
  {==}

def Laws.refusal_names_reader(up):
  match up:
    case Nil{}:
      {==}
    case Con{one, _rest}:
      match one:
        case Rd.Unread{_url, _why}:
          {==}

def Laws.note_of_the_reads_taken(_rs, _rest, _note, _later):
  ({==}, {==})

def Laws.note_of_none_told(_rest, _note, _later):
  ({==}, {==})

def Laws.unprinted_said(_x, _rest):
  {==}

def Laws.printed_unsaid(_x, _rest, _named):
  {==}

def Laws.nothing_unsaid(printed):
  match printed:
    case Nil{}:
      {==}
    case Con{_x, _rest}:
      {==}

def Laws.more_says_which(printed, _dir, _name):
  match printed:
    case True{}:
      {==}
    case False{}:
      {==}
