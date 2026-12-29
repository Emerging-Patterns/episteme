# proofs of laws/ServeCallIsNoCommand.bend
import Base
import ../src/call.bend as C
import ../laws/ServeCallIsNoCommand.bend as Laws

def Laws.word_is_no_command(_u):
  {==}

def Laws.others_are_read(word, rest, other):
  %Equal.sym(Bool, String.eq(word, C.Call.word()), False{}, other)
    : {C.Call.want.if(_, rest) == C.Usual{} : C.Want}
  {==}

def Laws.tool_is_read_back(name):
  {==}

def Laws.strays_example(_u):
  {==}
