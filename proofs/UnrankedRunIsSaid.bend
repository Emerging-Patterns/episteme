# proofs of laws/UnrankedRunIsSaid.bend
import Base
import ../src/excerpt.bend as E
import ../src/read.bend as Rd
import ezjson@1.6.0.0/main.bend as Json
import ezjson@1.6.0.0/src/value.bend as Value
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

# a value that is held or not is the specification's
law held_eq:
  for has: Bool
  for +js: Value.Json
  {Bool.pick(Maybe<&2, Value.Json>, has, Some{js}, None{}) == Laws.held(has, js) : Maybe<&2, Value.Json>}

def held_eq(has, _js):
  match has:
    case True{}:
      {==}
    case False{}:
      {==}

# what a parsed answer says beside the reads is the specification's
law aside_eq:
  for got: Maybe<&2, Value.Json>
  {Rd.Read.aside.of(got) == Laws.aside(got) : Rd.Aside}

def aside_eq(got):
  match got:
    case Some{+js}:
      %cut_eq(Json.as_str(Json.get(js, "note")))
        : {Rd.Aside{Rd.Read.note.cut(Json.as_str(Json.get(js, "note"))), Rd.Read.held(js, "states")}
          == Rd.Aside{_, Laws.held(Json.has(js, "states"), Json.get(js, "states"))} : Rd.Aside}
      Equal.cong(Maybe<&2, Value.Json>, Rd.Aside,
        z => Rd.Aside{Rd.Read.note.cut(Json.as_str(Json.get(js, "note"))), z},
        Rd.Read.held(js, "states"), Laws.held(Json.has(js, "states"), Json.get(js, "states")),
        held_eq(Json.has(js, "states"), Json.get(js, "states")))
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
      Equal.cong(Rd.Aside, Rd.Heard, z => Rd.Ranked{Rd.Read.told(status, text, names, inst), z},
        Rd.Read.aside.of(Json.parse(text)), Laws.aside(Json.parse(text)), aside_eq(Json.parse(text)))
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

def Laws.states_example(_inst):
  {==}

def Laws.refusal_names_reader(up):
  match up:
    case Nil{}:
      {==}
    case Con{one, _rest}:
      match one:
        case Rd.Unread{_url, _why}:
          {==}

def Laws.aside_of_the_reads_taken(_rs, _rest, _aside, _later):
  ({==}, {==})

# whose word is taken when a reader told no reads, by what those after told
law unless_told_eq:
  for after: Maybe<&2, List<&2, Rd.Read>>
  for aside: Rd.Aside
  for later: Rd.Aside
  {Rd.Read.aside.unless(after, aside, later) == Laws.unless_told(after, aside, later) : Rd.Aside}

def unless_told_eq(after, _aside, _later):
  match after:
    case Some{_rs}:
      {==}
    case None{}:
      {==}

def Laws.aside_of_none_told(rest, aside, later):
  ({==}, unless_told_eq(Rd.Read.first(rest), aside, later))

def Laws.aside_of_a_lone_reader(told, _aside, _later):
  match told:
    case Some{_rs}:
      {==}
    case None{}:
      {==}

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
