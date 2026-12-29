# `episteme ingest records` reads its input in pieces, as a pipe gives them,
# and stores the text its bytes spell, wherever the pieces were cut: a
# character that lies in two pieces, or in four, is that character.
#
# `Utf8.feed(bytes, st)` is one more piece, after what st holds of the
# pieces before it; `Utf8.none()` is the start and `Utf8.text` the text at
# the end. Two pieces give what they give joined (`cut_anywhere`), and so do
# any number of them (`pieces_are_one`): the text is a matter of the bytes
# and their order alone. Any two ways to cut the same bytes so give the same
# text.
#
# What the bytes spell is UTF-8: a byte below 0x80 is its character
# (`ascii`); two, three and four bytes are the character they encode, shown
# here for one of each length whatever comes before it (`two`, `three`,
# `four`). Bytes that are no character are U+FFFD as the Unicode Standard has
# it, and as Base reads a file: a byte that starts none is one, so that a
# forbidden spelling is one for each of its bytes (`stray`); the start of a
# character whose next byte is not there is one, however many bytes it has
# (`broken`, `cut_short`), and the reading goes on at the byte that came
# instead. So records given again as they were given before are the same
# records, whatever their bytes.
#
# Not proved here: that every character is the one its bytes encode. The
# numbers are sums and products of 32 bits, and `tests/smoke.sh` reads every
# length of character cut at every place, and compares.
import Base
import ../src/utf8.bend as U

# pieces joined, in order
def joined(pieces: List<&2, List<&2, U32>>) -> List<&2, U32>:
  match pieces:
    case Nil{}:
      []
    case Con{piece, rest}:
      List.append(&2, U32, piece, joined(rest))

# pieces read one after another, from st on
def feeds(pieces: List<&2, List<&2, U32>>, st: U.Utf8) -> U.Utf8:
  match pieces:
    case Nil{}:
      st
    case Con{piece, rest}:
      feeds(rest, U.Utf8.feed(piece, st))

# the text of an input that ends in these bytes, text what came before them,
# the last character first
def spelled(bytes: List<&2, U32>, text: String) -> String:
  U.Utf8.text(U.Utf8.feed(bytes, U.Whole{text}))

# LAW: two pieces read one after the other are the two joined, wherever the
# cut between them lies and whatever came before
law cut_anywhere:
  for xs: List<&2, U32>
  for +ys: List<&2, U32>
  for st: U.Utf8
  {U.Utf8.feed(ys, U.Utf8.feed(xs, st)) == U.Utf8.feed(List.append(&2, U32, xs, ys), st) : U.Utf8}

# LAW: any number of pieces spell what their bytes in one piece do
law pieces_are_one:
  for +pieces: List<&2, List<&2, U32>>
  for +st: U.Utf8
  {U.Utf8.text(feeds(pieces, st)) == U.Utf8.text(U.Utf8.feed(joined(pieces), st)) : String}

# LAW: a byte below 0x80 is its own character
law ascii:
  for +byte: U32
  for text: String
  for low: {U32.is_lt(byte, 128) == True{} : Bool}
  {U.Utf8.step(U.Whole{text}, byte) == U.Whole{SCon{Chr{byte}, text}} : U.Utf8}

# LAW: two bytes are one character: 0xC3 0xA9, U+00E9
law two:
  for +text: String
  {U.Utf8.feed([195, 169], U.Whole{text}) == U.Whole{SCon{Chr{233}, text}} : U.Utf8}

# LAW: three bytes are one character: 0xE2 0x82 0xAC, U+20AC
law three:
  for +text: String
  {U.Utf8.feed([226, 130, 172], U.Whole{text}) == U.Whole{SCon{Chr{8364}, text}} : U.Utf8}

# LAW: four bytes are one character: 0xF0 0x9F 0x98 0x80, U+1F600
law four:
  for +text: String
  {U.Utf8.feed([240, 159, 152, 128], U.Whole{text}) == U.Whole{SCon{Chr{128512}, text}} : U.Utf8}

# cnt times U+FFFD ahead of a text that is written last first
def bads(cnt: Nat, text: String) -> String:
  match cnt:
    case 0n:
      text
    case 1n+rest:
      SCon{U.Utf8.bad(), bads(rest, text)}

# LAW: a byte that starts no character is U+FFFD, and so is each byte of a
# spelling UTF-8 forbids: 0x80 alone, U+002F in three bytes, a surrogate, a
# code past U+10FFFF
law stray:
  for +text: String
  Pair({spelled([128], text) == String.reverse(bads(1n, text)) : String},
    Pair({spelled([224, 128, 175], text) == String.reverse(bads(3n, text)) : String},
      Pair({spelled([237, 160, 128], text) == String.reverse(bads(3n, text)) : String},
        {spelled([244, 144, 128, 128], text) == String.reverse(bads(4n, text)) : String})))

# LAW: when a character's next byte is not there, what was read of it is one
# U+FFFD and the byte that came instead is read as if nothing were open
law broken:
  for more: Nat
  for +low: U32
  for +high: U32
  for code: U32
  for +text: String
  for +byte: U32
  for out: {Bool.and(U32.is_ge(byte, low), U32.is_le(byte, high)) == False{} : Bool}
  {U.Utf8.step(U.Open{more, low, high, code, text}, byte)
    == U.Utf8.step(U.Whole{SCon{U.Utf8.bad(), text}}, byte) : U.Utf8}

# LAW: an input that ends within a character ends with one U+FFFD for it
law cut_short:
  for more: Nat
  for low: U32
  for high: U32
  for code: U32
  for +text: String
  {U.Utf8.text(U.Open{more, low, high, code, text}) == U.Utf8.text(U.Whole{SCon{U.Utf8.bad(), text}}) : String}
