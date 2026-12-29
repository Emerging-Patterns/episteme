# A question whose readers could not rank its run is refused with their
# reason, and one whose readers named paragraphs of which none is printed
# says so. Neither looks like the answer of a record that holds nothing,
# which is no paragraph and no such line.
#
# A reader that ranks a run compares every shard of it with every other
# (laws/NoticeAnswerTellsReads.bend). Asked for the shards one by one
# instead, it can rank each only within itself: a run of a thousand shards
# then has a thousand best paragraphs, more than a question prints and none
# before the rest, and after a thousand calls nothing is printed. So what
# became of the notice is told apart, `Read.heard(status, text, names,
# inst)`:
#
# - `Ranked{told, aside}` when the answer says the run was ranked
#   (`Read.ranked`): with the reads it tells (`Read.told`), and what it says
#   beside them: the note it holds, `"note"`, a string the reader has for
#   whoever asked, cut as a failed read's reason is, "" when there is none;
#   and `"states"`, whatever JSON it holds there, none when it holds none,
#   which is for the telemetry (laws/TelemetryLineOfARun.bend);
# - `Broke{why}` when its status is 500 or more: the reader knows of runs
#   and could not rank this one. The reason is the status and the text, cut
#   the same way;
# - `Alone{}` otherwise, a 404 or a 200 that does not say ranked: the reader
#   ranks no run, and is sent each shard as llama-server is.
#
# `ask` asks no read of an instance whose notice broke, or that did not
# answer it. When no other instance is left it asks the question once more,
# and then refuses it, exit code 2, with `Read.refusal(up)`, up the
# instances that are up and broke, in pool order, each with its reason: the
# first one's, or that no reader is healthy when none is up.
#
# A run of which something is printed ends as before. When nothing is and
# the readers did name paragraphs (each shard alone, by a reader that ranks
# no run, and more than the budget holds), the line that names the run files
# opens with that, `Read.more.head`, and so does a line of the footer,
# `Read.unprinted`, which `--json` writes to stderr. The reader's note is a
# line of the footer too. Of several readers, what is taken is what the one
# said whose reads the run takes, `Read.first`, for what another had no room
# for is not missing in them; and when none told its reads, what the first
# said that ranked the run (`Read.aside.first`). So what a lone reader says
# is taken whether it tells its reads or not.
#
# Not proved here: that `ask` leaves a broken instance out, asks once more,
# and prints these lines is src/ask.bend's sequencing (trusted there);
# `tests/serve.sh` checks each with a reader that breaks.
import Base
import ../src/record.bend as R
import ../src/excerpt.bend as E
import ../src/read.bend as Rd
import ezjson@1.6.0.0/main.bend as Json
import ezjson@1.6.0.0/src/value.bend as Value

# a string cut for a line, "" when there is none
def cut_or_none(got: Maybe<&2, String>) -> String:
  match got:
    case Some{text}:
      Rd.Read.clip(text)
    case None{}:
      ""

# the value an answer holds under key, null among them, or None
def held(has: Bool, js: Value.Json) -> Maybe<&2, Value.Json>:
  match has:
    case True{}:
      Some{js}
    case False{}:
      None{}

# what a parsed notice answer says beside the reads
def aside(got: Maybe<&2, Value.Json>) -> Rd.Aside:
  match got:
    case Some{+js}:
      Rd.Aside{cut_or_none(Json.as_str(Json.get(js, "note"))), held(Json.has(js, "states"), Json.get(js, "states"))}
    case None{}:
      Rd.Aside{"", None{}}

# what a reader made of a run whose notice it answered with this status and
# text, by whether the text says ranked and whether the status is an error
# of the reader's
def heard_by(
  ranked: Bool,
  broke: Bool,
  +status: U32,
  +text: String,
  names: List<&2, Rd.Name>,
  inst: String
) -> Rd.Heard:
  match ranked broke:
    case True{} _:
      Rd.Ranked{Rd.Read.told(status, text, names, inst), aside(Json.parse(text))}
    case False{} True{}:
      Rd.Broke{String.concat(["HTTP ", U32.show(status), ": ", Rd.Read.clip(text)])}
    case False{} False{}:
      Rd.Alone{}

# LAW: a notice's answer is a ranked run, a reader that broke or one that
# ranks no run, by whether it says ranked and whether its status is 500 or
# more
law heard:
  for +status: U32
  for +text: String
  for +names: List<&2, Rd.Name>
  for +inst: String
  {Rd.Read.heard(status, text, names, inst)
    == heard_by(Rd.Read.ranked(status, text), U32.is_ge(status, 500), status, text, names, inst) : Rd.Heard}

# LAW: an answer with an error status of the reader's never says the run was
# ranked, whatever its text: the run is not taken as read
law broken_is_not_ranked:
  for +text: String
  {Rd.Read.ranked(500, text) == False{} : Bool}

# LAW: a reader that ran out of room for a run says so in the refusal
law broken_example:
  for names: List<&2, Rd.Name>
  for inst: String
  {Rd.Read.heard(500, "{\"error\": \"no room\"}", names, inst)
    == Rd.Broke{"HTTP 500: {\"error\": \"no room\"}"} : Rd.Heard}

# LAW: a reader without the endpoint is one that ranks no run
law missing_example:
  for names: List<&2, Rd.Name>
  for inst: String
  {Rd.Read.heard(404, "{\"error\": \"not found\"}", names, inst) == Rd.Alone{} : Rd.Heard}

# LAW: a ranked run's note is heard
law note_example:
  for inst: String
  {Rd.Read.heard(200, "{\"ranked\": true, \"note\": \"3 by words\"}", [], inst)
    == Rd.Ranked{None{}, Rd.Aside{"3 by words", None{}}} : Rd.Heard}

# what was heard of a run's states, as the telemetry prints it, "" when
# nothing was
def states(heard: Rd.Heard) -> String:
  match heard:
    case Rd.Ranked{_told, Rd.Aside{_note, Some{js}}}:
      Json.print(js)
    case _:
      ""

# LAW: and so is what it had to do for the shards
law states_example:
  for inst: String
  {states(Rd.Read.heard(200, "{\"ranked\": true, \"states\": {\"gpu\": 12, \"disk\": 3}}", [], inst))
    == "{\"gpu\":12,\"disk\":3}" : String}

# why a question is refused, by the readers that are up and could not rank
# its run: the first one's url and reason, or that no reader is up
def refused(up: List<&2, Rd.Unread>) -> String:
  match up:
    case Nil{}:
      "no reader instance is healthy"
    case Con{one, _rest}:
      match one:
        case Rd.Unread{url, why}:
          String.concat(["the record was not searched: the reader at ", url, " could not rank the run: ", why])

# LAW: a question no reader could rank is refused with the first one's url
# and reason, and one no reader is up for with that
law refusal_names_reader:
  for up: List<&2, Rd.Unread>
  {Rd.Read.refusal(up) == refused(up) : String}

# LAW: of several readers, what is said is said by the first that told its
# reads, which are the reads the run takes
law aside_of_the_reads_taken:
  for +rs: List<&2, Rd.Read>
  for +rest: List<&2, Maybe<&2, List<&2, Rd.Read>>>
  for aside: Rd.Aside
  for later: Rd.Aside
  Pair({Rd.Read.first(Some{rs} <> rest) == Some{rs} : Maybe<&2, List<&2, Rd.Read>>},
    {Rd.Read.aside.first(Some{rs}, rest, aside, later) == aside : Rd.Aside})

# what is said when a reader told no reads, by whether one after it did:
# what those after it said, else what it said itself
def unless_told(after: Maybe<&2, List<&2, Rd.Read>>, aside: Rd.Aside, later: Rd.Aside) -> Rd.Aside:
  match after:
    case Some{_rs}:
      later
    case None{}:
      aside

# LAW: one that told none leaves both to those after it when one of them
# told its reads, and speaks for the run when none did
law aside_of_none_told:
  for +rest: List<&2, Maybe<&2, List<&2, Rd.Read>>>
  for aside: Rd.Aside
  for later: Rd.Aside
  Pair({Rd.Read.first(None{} <> rest) == Rd.Read.first(rest) : Maybe<&2, List<&2, Rd.Read>>},
    {Rd.Read.aside.first(None{}, rest, aside, later) == unless_told(Rd.Read.first(rest), aside, later) : Rd.Aside})

# LAW: so what the only reader that ranked a run says is taken, whether it
# told its reads or not
law aside_of_a_lone_reader:
  for told: Maybe<&2, List<&2, Rd.Read>>
  for aside: Rd.Aside
  for later: Rd.Aside
  {Rd.Read.aside.first(told, [], aside, later) == aside : Rd.Aside}

# LAW: the footer says that nothing is printed exactly when nothing is and
# the readers named something
law unprinted_said:
  for x: E.Ex
  for rest: List<&2, E.Ex>
  {String.is_empty(Rd.Read.unprinted([], x <> rest)) == False{} : Bool}

# LAW: it does not when something is printed
law printed_unsaid:
  for x: E.Ex
  for rest: List<&2, E.Ex>
  for named: List<&2, E.Ex>
  {Rd.Read.unprinted(x <> rest, named) == "" : String}

# LAW: nor when the readers named nothing
law nothing_unsaid:
  for printed: List<&2, E.Ex>
  {Rd.Read.unprinted(printed, []) == "" : String}

# how the line that names the run files opens, by whether any of what the
# readers named is printed
def opens(printed: Bool) -> String:
  match printed:
    case True{}:
      "\nThe readers named more than is printed above: the best ranked is printed, and all of it is in "
    case False{}:
      "\nNothing is printed above: the readers named more than a question prints and ranked none of it before the rest. All of it is in "

# LAW: the line that names the run files says that the best ranked is
# printed, or that nothing is, and then where all of it is
law more_says_which:
  for printed: Bool
  for +dir: String
  for +name: String
  {Rd.Read.more(printed, dir, name) == String.concat([opens(printed), dir,
    "/ (one file per source, in time order; INDEX.md lists them). The next best are its page-2.md",
    " and on, best first; `episteme show runs/", name, "/<file>` prints one of its files"]) : String}
