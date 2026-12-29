# the names a file system takes, for the laws on what is written under them
import Base

# the octets of the code point code in UTF-8
def width(+code: U32) -> Nat:
  Bool.pick(Nat, U32.is_lt(code, 128), 1n,
    Bool.pick(Nat, U32.is_lt(code, 2048), 2n,
      Bool.pick(Nat, U32.is_lt(code, 65536), 3n, 4n)))

# the octets of a text in UTF-8
def octets(str: String) -> Nat:
  match str:
    case SNil{}:
      0n
    case SCon{chr, rest}:
      Nat.add(width(Char.to_u32(chr)), octets(rest))

# True when no code point of a text is NUL
def no_nul(str: String) -> Bool:
  match str:
    case SNil{}:
      True{}
    case SCon{chr, rest}:
      Bool.and(U32.is_ne(Char.to_u32(chr), 0), no_nul(rest))

# True when a file system takes a name of one path segment
def named(+name: String) -> Bool:
  Bool.and(no_nul(name), Nat.is_le(octets(name), 255n))
