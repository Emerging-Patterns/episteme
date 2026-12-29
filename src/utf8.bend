# episteme/src/utf8: text read from bytes that come in pieces. A pipe hands
# over what it has, cut wherever the writer or the kernel cut it, so a
# character may lie in two pieces; what is known of it is kept between them.
# Pure: src/store.bend reads the pieces.
import Base

# what has been read so far: whole characters, the last first; or a
# character whose bytes are not all there yet
type Utf8 is Data:
  # nothing is open
  Whole{text: String}
  # a character needs one more byte and then `more` others: that byte lies
  # from low to high, and code is what the bytes so far say
  Open{more: Nat, low: U32, high: U32, code: U32, text: String}

# U+FFFD, for bytes that are no character
def Utf8.bad() -> Char:
  Chr{65533}

# nothing read yet
def Utf8.none() -> Utf8:
  Whole{""}

# a first byte past ASCII, by the characters it starts: two bytes from 0xC2
# to 0xDF, three from 0xE0, four from 0xF0 to 0xF4; the second byte's bounds
# leave out the longer spellings of a character that has a shorter one, the
# surrogates and what is past U+10FFFF. Any other starts nothing
def Utf8.first(+byte: U32, +text: String) -> Utf8:
  Bool.pick(Utf8, Bool.and(U32.is_ge(byte, 194), U32.is_le(byte, 223)),
    Open{0n, 128, 191, U32.sub(byte, 192), text},
    Bool.pick(Utf8, Bool.and(U32.is_ge(byte, 224), U32.is_le(byte, 239)),
      Open{1n, Bool.pick(U32, U32.is_eq(byte, 224), 160, 128), Bool.pick(U32, U32.is_eq(byte, 237), 159, 191),
        U32.sub(byte, 224), text},
      Bool.pick(Utf8, Bool.and(U32.is_ge(byte, 240), U32.is_le(byte, 244)),
        Open{2n, Bool.pick(U32, U32.is_eq(byte, 240), 144, 128), Bool.pick(U32, U32.is_eq(byte, 244), 143, 191),
          U32.sub(byte, 240), text},
        Whole{SCon{Utf8.bad(), text}})))

# a byte with nothing open before it, ascii whether it is below 0x80
def Utf8.start(ascii: Bool, +byte: U32, text: String) -> Utf8:
  match ascii:
    case True{}:
      Whole{SCon{Chr{byte}, text}}
    case False{}:
      Utf8.first(byte, text)

# a character with one more of its bytes, code what they all say: whole when
# it needs no more
def Utf8.take(more: Nat, code: U32, text: String) -> Utf8:
  match more:
    case 0n:
      Whole{SCon{Chr{code}, text}}
    case 1n+rest:
      Open{rest, 128, 191, code, text}

# a byte after an open character, fits whether it is its next; when it is
# not, the bytes so far are no character, and the byte is looked at anew
def Utf8.next(fits: Bool, +byte: U32, more: Nat, code: U32, text: String) -> Utf8:
  match fits:
    case True{}:
      Utf8.take(more, U32.add(U32.mul(code, 64), U32.sub(byte, 128)), text)
    case False{}:
      Utf8.start(U32.is_lt(byte, 128), byte, SCon{Utf8.bad(), text})

# one more byte
def Utf8.step(st: Utf8, +byte: U32) -> Utf8:
  match st:
    case Whole{text}:
      Utf8.start(U32.is_lt(byte, 128), byte, text)
    case Open{more, low, high, code, text}:
      Utf8.next(Bool.and(U32.is_ge(byte, low), U32.is_le(byte, high)), byte, more, code, text)

# one more piece, after what st holds of those before it
def Utf8.feed(bytes: List<&2, U32>, st: Utf8) -> Utf8:
  match bytes:
    case Nil{}:
      st
    case Con{byte, rest}:
      Utf8.feed(rest, Utf8.step(st, byte))

# the text once nothing follows: the bytes of a character still open are
# none
def Utf8.text(st: Utf8) -> String:
  match st:
    case Whole{text}:
      String.reverse(text)
    case Open{_more, _low, _high, _code, text}:
      String.reverse(SCon{Utf8.bad(), text})
