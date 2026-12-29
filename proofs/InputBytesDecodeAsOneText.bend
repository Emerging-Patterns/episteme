# proofs of laws/InputBytesDecodeAsOneText.bend
import Base
import ../src/utf8.bend as U
import ../laws/InputBytesDecodeAsOneText.bend as Laws
import ./lemmas/BoolFacts.bend as M1

def Laws.cut_anywhere(xs, ys, st):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Laws.cut_anywhere(rest, ys, U.Utf8.step(st, x))

# the state after any number of pieces is the one after them joined
law state_eq:
  for +pieces: List<&2, List<&2, U32>>
  for +st: U.Utf8
  {Laws.feeds(pieces, st) == U.Utf8.feed(Laws.joined(pieces), st) : U.Utf8}

def state_eq(pieces, st):
  match pieces:
    case Nil{}:
      {==}
    case Con{+piece, +rest}:
      Equal.trans(U.Utf8, Laws.feeds(rest, U.Utf8.feed(piece, st)),
        U.Utf8.feed(Laws.joined(rest), U.Utf8.feed(piece, st)),
        U.Utf8.feed(List.append(&2, U32, piece, Laws.joined(rest)), st),
        state_eq(rest, U.Utf8.feed(piece, st)),
        Laws.cut_anywhere(piece, Laws.joined(rest), st))

def Laws.pieces_are_one(pieces, st):
  Equal.cong(U.Utf8, String, z => U.Utf8.text(z), Laws.feeds(pieces, st),
    U.Utf8.feed(Laws.joined(pieces), st), state_eq(pieces, st))

# a byte known to be ASCII, or not, with nothing open
law start_ascii:
  for ascii: Bool
  for +byte: U32
  for +text: String
  for low: {ascii == True{} : Bool}
  {U.Utf8.start(ascii, byte, text) == U.Whole{SCon{Chr{byte}, text}} : U.Utf8}

def start_ascii(ascii, byte, text, low):
  match ascii:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({U.Utf8.start(False{}, byte, text) == U.Whole{SCon{Chr{byte}, text}} : U.Utf8}, M1.clash(low))

def Laws.ascii(byte, text, low):
  start_ascii(U32.is_lt(byte, 128), byte, text, low)

def Laws.two(_text):
  {==}

def Laws.three(_text):
  {==}

def Laws.four(_text):
  {==}

def Laws.stray(_text):
  ({==}, ({==}, ({==}, {==})))

# a byte that is not an open character's next
law next_broken:
  for fits: Bool
  for +byte: U32
  for more: Nat
  for code: U32
  for +text: String
  for out: {fits == False{} : Bool}
  {U.Utf8.next(fits, byte, more, code, text)
    == U.Utf8.step(U.Whole{SCon{U.Utf8.bad(), text}}, byte) : U.Utf8}

def next_broken(fits, byte, more, code, text, out):
  match fits:
    case True{}:
      Empty.absurd({U.Utf8.next(True{}, byte, more, code, text)
        == U.Utf8.step(U.Whole{SCon{U.Utf8.bad(), text}}, byte) : U.Utf8},
        M1.clash(Equal.sym(Bool, True{}, False{}, out)))
    case False{}:
      {==}

def Laws.broken(more, low, high, code, text, byte, out):
  next_broken(Bool.and(U32.is_ge(byte, low), U32.is_le(byte, high)), byte, more, code, text, out)

def Laws.cut_short(_more, _low, _high, _code, _text):
  {==}
