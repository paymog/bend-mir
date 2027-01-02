import Base

# Limbs are little-endian base 65536. The last limb is nonzero.
type Big is Data:
  End{}
  Limb{lo: U32, hi: Big}

def zero() -> Big:
  End{}

def is_zero(x: Big) -> Bool:
  match x:
    case End{}: True{}
    case Limb{_, _}: False{}

def small(empty: Bool, x: U32) -> Big:
  match empty:
    case True{}: End{}
    case False{}: Limb{x, End{}}

def limb(+x: U32, xs: Big) -> Big:
  match xs:
    case End{}: small(U32.is_eq(x, 0), x)
    case rest: Limb{x, rest}

def from_word(word: U32) -> Big:
  +x = word
  limb(U32.and(x, 65535), limb(U32.div(x, 65536), End{}))

def to_word(x: Big) -> U32:
  match x:
    case End{}: 0
    case Limb{a, End{}}: a
    case Limb{a, Limb{b, _}}: (a + b * 65536 : U32)

def choose(c: Cmp, less: U32, equal: U32, greater: U32) -> U32:
  match c:
    case LT{}: less
    case EQ{}: equal
    case GT{}: greater

def compare_low(high: Cmp, a: U32, b: U32) -> Cmp:
  match high:
    case EQ{}: U32.cmp(a, b)
    case other: other

def cmp(x: Big, y: Big) -> Cmp:
  match x y:
    case End{} End{}: EQ{}
    case End{} Limb{_, _}: LT{}
    case Limb{_, _} End{}: GT{}
    case Limb{a, xs} Limb{b, ys}: compare_low(cmp(xs, ys), a, b)

def propagate(x: Big, done: Bool, c: U32) -> Big:
  match x done:
    case rest True{}: rest
    case End{} False{}: Limb{c, End{}}
    case Limb{a, xs} False{}:
      +s = (a + c : U32)
      Limb{U32.and(s, 65535), propagate(xs, U32.is_lt(s, 65536), 1)}

def succ(x: Big) -> Big:
  propagate(x, False{}, 1)

# k*a + b + c fits in a U32 even when all four limbs are 65535.
def scale_add(x: Big, y: Big, +k: U32, +c: U32) -> Big:
  match x y:
    case End{} rest: propagate(rest, U32.is_eq(c, 0), c)
    case Limb{a, xs} End{}:
      +s = (k * a + c : U32)
      Limb{U32.and(s, 65535), scale_add(xs, End{}, k, U32.div(s, 65536))}
    case Limb{a, xs} Limb{b, ys}:
      +s = (k * a + b + c : U32)
      Limb{U32.and(s, 65535), scale_add(xs, ys, k, U32.div(s, 65536))}

def add(x: Big, y: Big) -> Big:
  scale_add(x, y, 1, 0)

def double(x: Big) -> Big:
  scale_add(x, End{}, 2, 0)

def mul_step(skip: Bool, a: U32, y: Big, high: Big) -> Big:
  match skip:
    case True{}: high
    case False{}: scale_add(y, high, a, 0)

def mul(x: Big, +y: Big) -> Big:
  match x:
    case End{}: End{}
    case Limb{+a, xs}: mul_step(U32.is_eq(a, 0), a, y, limb(0, mul(xs, y)))

def decrement(x: Big, needed: Bool) -> Big:
  match x needed:
    case rest False{}: rest
    case End{} True{}: End{}
    case Limb{+a, xs} True{}:
      limb(U32.and((a - 1 : U32), 65535), decrement(xs, U32.is_eq(a, 0)))

def pred(x: Big) -> Big:
  decrement(x, True{})

def borrow(x: Big, y: Big, c: U32) -> Big:
  match x y:
    case rest End{}: decrement(rest, U32.is_eq(c, 1))
    case End{} _: End{}
    case Limb{a, xs} Limb{b, ys}:
      +d = (65536 + a - b - c : U32)
      limb(U32.and(d, 65535), borrow(xs, ys, (1 - U32.div(d, 65536) : U32)))

def difference(order: Cmp, x: Big, y: Big) -> Big:
  match order:
    case GT{}: borrow(x, y, 0)
    case _: End{}

def sub(a: Big, b: Big) -> Big:
  +x = a
  +y = b
  difference(cmp(x, y), x, y)

def digit_step(qr: Big & U32, a: U32, +d: U32) -> Big & U32:
  (q, r) = qr
  +v = (r * 65536 + a : U32)
  (limb(U32.div(v, d), q), U32.mod(v, d))

def digit_div(x: Big, +d: U32) -> Big & U32:
  match x:
    case End{}: (End{}, 0)
    case Limb{a, xs}: digit_step(digit_div(xs, d), a, d)

def digit_result(qr: Big & U32) -> Big & Big:
  (q, r) = qr
  (q, limb(r, End{}))

def take_bit(order: Cmp, w: U32, r: Big, d: Big) -> U32 & Big:
  match order:
    case LT{}: (w, r)
    case _: ((w + 1 : U32), borrow(r, d, 0))

# Each step replaces one dividend bit with one quotient bit.
def div_bit(wr: U32 & Big, +d: Big) -> U32 & Big:
  (+w, r) = wr
  +next = scale_add(r, End{}, 2, U32.div(w, 32768))
  take_bit(cmp(next, d), U32.and(U32.shl(w), 65535), next, d)

def div_four(wr: U32 & Big, +d: Big) -> U32 & Big:
  div_bit(div_bit(div_bit(div_bit(wr, d), d), d), d)

def long_result(wr: U32 & Big, q: Big) -> Big & Big:
  (w, r) = wr
  (limb(w, q), r)

def long_step(qr: Big & Big, a: U32, +d: Big) -> Big & Big:
  (q, r) = qr
  long_result(div_four(div_four(div_four(div_four((a, r), d), d), d), d), q)

def long_div(x: Big, +d: Big, below: Bool) -> Big & Big:
  match x below:
    case rest True{}: (End{}, rest)
    case End{} False{}: (End{}, End{})
    case Limb{a, +xs} False{}:
      long_step(long_div(xs, d, Cmp.is_lt(cmp(xs, d))), a, d)

def divmod(x: Big, y: Big) -> Big & Big:
  match y:
    case End{}: (End{}, x)
    case Limb{a, End{}}: digit_result(digit_div(x, a))
    case Limb{a, Limb{b, ys}}:
      +n = x
      +d = {Limb{a, Limb{b, ys}} : Big}
      long_div(n, d, Cmp.is_lt(cmp(n, d)))

def div(x: Big, y: Big) -> Big:
  Pair.fst(Big, Big, divmod(x, y))

def mod(x: Big, y: Big) -> Big:
  Pair.snd(Big, Big, divmod(x, y))

def factor(n: U32, bit: U32, power: U32) -> U32:
  Bool.pick(U32, U32.is_eq(U32.and(n, bit), 0), 1, power)

def power_of_two(n: Big) -> U32:
  match n:
    case End{}: 1
    case Limb{+k, End{}}:
      p = (factor(k, 1, 2) * factor(k, 2, 4) * factor(k, 4, 16) * factor(k, 8, 256) * factor(k, 16, 65536) : U32)
      Bool.pick(U32, U32.is_lt(k, 32), p, 0)
    case _: 0

def shln(x: U32, n: Big) -> U32:
  U32.mul(x, power_of_two(n))

def shrn(x: U32, n: Big) -> U32:
  U32.div(x, power_of_two(n))

def pick(order: Cmp, less: Big, greater: Big) -> Big:
  match order:
    case GT{}: greater
    case _: less

def smaller(+x: Big, +y: Big) -> Big:
  pick(cmp(x, y), x, y)

def larger(+x: Big, +y: Big) -> Big:
  pick(cmp(x, y), y, x)

def inspect(-A: Data, x: Big, z: Unit -> A, s: Big -> A) -> A:
  match x:
    case End{}: z(Unit{})
    case Limb{a, xs}: s(pred(Limb{a, xs}))

def power_step(even: Bool, +x: Big, a: Big) -> Big:
  match even:
    case True{}: mul(x, x)
    case False{}: mul(a, mul(x, x))

def power_bits(n: Nat, +w: U32, +a: Big, acc: Big) -> Big:
  match n:
    case 0n: acc
    case 1n+p:
      power_step(U32.is_eq(U32.mod(w, 2), 0), power_bits(p, U32.div(w, 2), a, acc), a)

def pow(+a: Big, n: Big) -> Big:
  match n:
    case End{}: Limb{1, End{}}
    case Limb{w, rest}: power_bits(16n, w, a, pow(a, rest))
