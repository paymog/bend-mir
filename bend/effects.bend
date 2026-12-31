import Base

def bits(+c: U32) -> U32:
  (U32.and(c, 63) + 128 : U32)

def three(is_short: Bool, +c: U32, rest: List<&2, U32>) -> List<&2, U32>:
  match is_short:
    case True{}:
      Con{(U32.shrn(c, 12n) + 224 : U32), Con{bits(U32.shrn(c, 6n)), Con{bits(c), rest}}}
    case False{}:
      Con{(U32.shrn(c, 18n) + 240 : U32), Con{bits(U32.shrn(c, 12n)), Con{bits(U32.shrn(c, 6n)), Con{bits(c), rest}}}}

def two(is_short: Bool, +c: U32, rest: List<&2, U32>) -> List<&2, U32>:
  match is_short:
    case True{}:
      Con{(U32.shrn(c, 6n) + 192 : U32), Con{bits(c), rest}}
    case False{}:
      three(U32.is_lt(c, 65536), c, rest)

def one(is_short: Bool, +c: U32, rest: List<&2, U32>) -> List<&2, U32>:
  match is_short:
    case True{}:
      Con{c, rest}
    case False{}:
      two(U32.is_lt(c, 2048), c, rest)

# A surrogate and a number above 0x10FFFF stand for no character.
def above(is_low: Bool, +c: U32) -> U32:
  match is_low:
    case True{}:
      c
    case False{}:
      Bool.pick(U32, U32.is_lt(c, 57344), 65533, Bool.pick(U32, U32.is_lt(c, 1114112), c, 65533))

def letter(+c: U32, rest: List<&2, U32>) -> List<&2, U32>:
  one(U32.is_lt(c, 128), c, rest)

def utf8(text: String, end: List<&2, U32>) -> List<&2, U32>:
  match text:
    case SNil{}:
      end
    case SCon{Chr{+c}, rest}:
      letter(above(U32.is_lt(c, 55296), c), utf8(rest, end))

def line() -> List<&2, U32>:
  [10]

def zero() -> U32:
  0

def first() -> U32:
  1

def second() -> U32:
  2

def statuses() -> U32:
  256

def refusal() -> List<&2, U32>:
  utf8("bend: exit code must be in 0..255", line())

def main() -> List<&2, U32> & List<&2, U32>:
  (utf8("hé € 😀", line()), refusal())
