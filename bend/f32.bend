import Base
import ./bignat.bend as Big

def raw(x: F32) -> U32:
  match x:
    case F32{w}:
      U32{w}

def boxed(x: U32) -> F32:
  match x:
    case U32{w}:
      F32{w}

def mag(x: U32) -> U32:
  U32.and(x, 2147483647)

def sign(x: U32) -> U32:
  U32.and(x, 2147483648)

def isnan(x: U32) -> Bool:
  U32.is_gt(mag(x), 2139095040)

def quiet(+x: U32, +y: U32, value: U32) -> U32:
  Bool.pick(U32, isnan(x), U32.or(x, 4194304), Bool.pick(U32, isnan(y), U32.or(y, 4194304), value))

def neg(x: F32) -> F32:
  boxed(U32.xor(raw(x), 2147483648))

def absolute(x: F32) -> F32:
  boxed(mag(raw(x)))

def same(+x: U32, +y: U32) -> Bool:
  Bool.and(Bool.not(Bool.or(isnan(x), isnan(y))), Bool.or(U32.is_eq(x, y), U32.is_eq(mag(U32.or(x, y)), 0)))

def key(+x: U32) -> U32:
  Bool.pick(U32, U32.is_eq(sign(x), 0), U32.or(x, 2147483648), U32.xor(x, 4294967295))

def less(+x: U32, +y: U32) -> Bool:
  Bool.and(Bool.not(Bool.or(Bool.or(isnan(x), isnan(y)), same(x, y))), U32.is_lt(key(x), key(y)))

def eq(x: F32, y: F32) -> Bool:
  same(raw(x), raw(y))

def ne(x: F32, y: F32) -> Bool:
  Bool.not(eq(x, y))

def lt(x: F32, y: F32) -> Bool:
  less(raw(x), raw(y))

def le(x_in: F32, y_in: F32) -> Bool:
  +x = x_in
  +y = y_in
  Bool.or(eq(x, y), lt(x, y))

def gt(x: F32, y: F32) -> Bool:
  lt(y, x)

def ge(x: F32, y: F32) -> Bool:
  le(y, x)

def exponent(x: U32) -> U32:
  U32.max(1, U32.shrn(mag(x), 23n))

def fraction(+x: U32) -> U32:
  U32.or(U32.and(x, 8388607), Bool.pick(U32, U32.is_lt(mag(x), 8388608), 0, 8388608))

# Keep the low bit set if any nonzero bit was shifted out.
def jam(+x: U32, n: U32) -> U32:
  +bits = U32.to_nat(U32.min(n, 31))
  +q = U32.shrn(x, bits)
  U32.or(q, Bool.pick(U32, U32.is_eq(U32.shln(q, bits), x), 0, 1))

# Exponents carry an extra bias of 300. The low three bits decide ties to even.
def rounded(s: U32, +e: U32, +m: U32) -> U32:
  +q = U32.shrn(m, 3n)
  +r = U32.and(m, 7)
  inc = Bool.pick(U32, U32.is_eq(r, 4), U32.and(q, 1), Bool.pick(U32, U32.is_gt(r, 4), 1, 0))
  word = (U32.shln((e - 301 : U32), 23n) + q + inc : U32)
  U32.or(s, Bool.pick(U32, U32.is_ge(e, 555), 2139095040, word))

def pack(s: U32, +e: U32, +m: U32) -> U32:
  +extra = Bool.pick(U32, U32.is_ge(m, 134217728), 1, 0)
  +out = U32.max((e + extra : U32), 301)
  rounded(s, out, jam(m, (out - e : U32)))

def normal(fuel: Nat, +e: U32, +m: U32) -> U32 & U32:
  match fuel:
    case 0n:
      (e, m)
    case 1n+n:
      +d = Bool.pick(U32, U32.is_lt(m, 8388608), 1, 0)
      normal(n, (e - d : U32), U32.shln(m, U32.to_nat(d)))

def align(+x: U32) -> U32 & U32:
  normal(23n, (exponent(x) + 300 : U32), fraction(x))

def cancel(fuel: Nat, s: U32, +e: U32, +m: U32) -> U32:
  match fuel:
    case 0n:
      Bool.pick(U32, U32.is_eq(m, 0), 0, pack(s, e, m))
    case 1n+n:
      +d = Bool.pick(U32, U32.is_lt(m, 67108864), 1, 0)
      cancel(n, s, (e - d : U32), U32.shln(m, U32.to_nat(d)))

def ordered_sum(+x: U32, +y: U32) -> U32:
  +a = U32.shln(fraction(x), 3n)
  +b = jam(U32.shln(fraction(y), 3n), (exponent(x) - exponent(y) : U32))
  +e = (exponent(x) + 300 : U32)
  finite = Bool.pick(U32, U32.is_eq(sign(x), sign(y)), pack(sign(x), e, (a + b : U32)),
    cancel(26n, sign(x), e, (a - b : U32)))
  inf = Bool.pick(U32, U32.is_eq(U32.xor(x, y), 2147483648), 4290772992, x)
  Bool.pick(U32, U32.is_eq(mag(x), 2139095040), inf, finite)

def sum(+x: U32, +y: U32) -> U32:
  +swap = U32.is_lt(mag(x), mag(y))
  quiet(x, y, ordered_sum(Bool.pick(U32, swap, y, x), Bool.pick(U32, swap, x, y)))

def add(x: F32, y: F32) -> F32:
  boxed(sum(raw(x), raw(y)))

def sub(x_in: F32, y_in: F32) -> F32:
  +x = x_in
  +y = y_in
  boxed(quiet(raw(x), raw(y), sum(raw(x), raw(neg(y)))))

def sticky(pair: Nat & Nat) -> U32:
  (q, r) = pair
  U32.or(U32.from_nat(q), Bool.pick(U32, Nat.is_eq(r, 0n), 0, 1))

def product(a: U32 & U32, b: U32 & U32) -> U32:
  (e, m) = a
  (f, n) = b
  pack(0, (e + f - 427 : U32), sticky(Nat.divmod((U32.to_nat(m) * U32.to_nat(n) : Nat), 1048576n)))

def quotient(a: U32 & U32, b: U32 & U32) -> U32:
  (e, +m) = a
  (f, +n) = b
  +small = U32.is_lt(m, n)
  scale = Bool.pick(Nat, small, 134217728n, 67108864n)
  pack(0, (e + 427 - f - Bool.pick(U32, small, 1, 0) : U32),
    sticky(Nat.divmod((U32.to_nat(m) * scale : Nat), U32.to_nat(n))))

def signed_result(+x: U32, +y: U32, +infinite: Bool, +zero: Bool, value: U32) -> F32:
  special = Bool.pick(U32, infinite, 2139095040, Bool.pick(U32, zero, 0, value))
  signed = U32.or(sign(U32.xor(x, y)), special)
  boxed(quiet(x, y, Bool.pick(U32, Bool.and(infinite, zero), 4290772992, signed)))

def mul(a: F32, b: F32) -> F32:
  +x = raw(a)
  +y = raw(b)
  signed_result(x, y, Bool.or(U32.is_eq(mag(x), 2139095040), U32.is_eq(mag(y), 2139095040)),
    Bool.or(U32.is_eq(mag(x), 0), U32.is_eq(mag(y), 0)), product(align(x), align(y)))

def div(a: F32, b: F32) -> F32:
  +x = raw(a)
  +y = raw(b)
  signed_result(x, y, Bool.or(U32.is_eq(mag(x), 2139095040), U32.is_eq(mag(y), 0)),
    Bool.or(U32.is_eq(mag(x), 0), U32.is_eq(mag(y), 2139095040)), quotient(align(x), align(y)))

def cut(+x: U32) -> U32:
  +e = exponent(x)
  bits = U32.to_nat((150 - U32.min(e, 150) : U32))
  mask = U32.shln(4294967295, bits)
  Bool.pick(U32, U32.is_lt(e, 127), sign(x), U32.and(x, mask))

def trunc(x: F32) -> F32:
  boxed(cut(raw(x)))

def floor(x_in: F32) -> F32:
  +x = x_in
  +t = trunc(x)
  Bool.pick(F32, lt(x, t), sub(t, 1.0), t)

def ceil(x: F32) -> F32:
  neg(floor(neg(x)))

def integer(a: F32) -> U32:
  +x = raw(a)
  +e = exponent(x)
  +m = fraction(x)
  lo = U32.shrn(m, U32.to_nat((150 - U32.min(e, 150) : U32)))
  hi = U32.shln(m, U32.to_nat((U32.max(e, 150) - 150 : U32)))
  Bool.pick(U32, U32.is_lt(x, 1333788672), Bool.pick(U32, U32.is_lt(e, 150), lo, hi), 0)

def shrink(fuel: Nat, +n: Nat, +e: U32, +lost: Bool) -> U32:
  match fuel:
    case 0n:
      cancel(26n, 0, e, U32.or(U32.from_nat(n), Bool.pick(U32, lost, 1, 0)))
    case 1n+k:
      +wide = Nat.is_ge(n, 134217728n)
      shrink(k, Bool.pick(Nat, wide, Nat.div(n, 2n), n), (e + Bool.pick(U32, wide, 1, 0) : U32),
        Bool.or(lost, Bool.and(wide, Nat.is_eq(Nat.mod(n, 2n), 1n))))

def from_nat(n: Nat) -> F32:
  boxed(shrink(32n, n, 453, False{}))

def from_word(n: U32) -> F32:
  from_nat(U32.to_nat(n))

def reduce(fuel: Nat, +a: U32, +b: U32) -> U32:
  match fuel:
    case 0n:
      U32.mod(a, b)
    case 1n+k:
      reduce(k, U32.shl(U32.mod(a, b)), b)

def residue(a: U32 & U32, b: U32 & U32) -> U32:
  (+e, m) = a
  (+f, n) = b
  rem = reduce(U32.to_nat((U32.max(e, f) - f : U32)), m, n)
  cancel(26n, 0, f, U32.shln(rem, 3n))

def mod(a: F32, b: F32) -> F32:
  +x = raw(a)
  +y = raw(b)
  rem = U32.or(sign(x), residue(align(x), align(y)))
  value = Bool.pick(U32, U32.is_lt(mag(x), mag(y)), x, rem)
  invalid = Bool.or(U32.is_eq(mag(y), 0), U32.is_eq(mag(x), 2139095040))
  boxed(quiet(x, y, Bool.pick(U32, invalid, 4290772992, value)))

def square(+n: Nat) -> Nat:
  (n * n : Nat)

def root(fuel: Nat, +target: Nat, +acc: U32, +bit: U32) -> U32:
  match fuel:
    case 0n:
      U32.or(acc, Bool.pick(U32, Nat.is_eq(square(U32.to_nat(acc)), target), 0, 1))
    case 1n+k:
      +trial = U32.or(acc, bit)
      root(k, target, Bool.pick(U32, Nat.is_le(square(U32.to_nat(trial)), target), trial, acc), U32.shr(bit))

def root_bits(p: U32 & U32) -> U32:
  (+e, m) = p
  scale = Bool.pick(Nat, U32.is_eq(U32.and(e, 1), 1), 536870912n, 1073741824n)
  pack(0, U32.shr((e + 427 : U32)), root(27n, (U32.to_nat(m) * scale : Nat), 0, 67108864))

def sqrt(a: F32) -> F32:
  +x = raw(a)
  value = Bool.pick(U32, U32.is_eq(sign(x), 0), root_bits(align(x)), 4290772992)
  boxed(quiet(x, x, Bool.pick(U32, Bool.or(U32.is_eq(mag(x), 0), U32.is_eq(x, 2139095040)), x, value)))

# Use units of one quarter of the upper ULP so both rounding boundaries are integers.
def grow(x: Big.Big, k: U32) -> Big.Big:
  Big.scale_add(x, Big.zero(), k, 0)

def times_power(n: Nat, +base: U32, x: Big.Big) -> Big.Big:
  match n:
    case 0n: x
    case 1n+k: times_power(k, base, grow(x, base))

def twice_power(+n: U32) -> Big.Big:
  last = U32.shln(1, U32.to_nat(U32.mod(n, 15)))
  times_power(U32.to_nat(U32.div(n, 15)), 32768, Big.from_word(last))

def decimal_digit(fuel: Nat, +x: Big.Big, +d: Big.Big, digit: U32) -> U32 & Big.Big:
  match fuel:
    case 0n: (digit, x)
    case 1n+k:
      +take = Cmp.is_ge(Big.cmp(x, d))
      decimal_digit(k, Bool.pick(Big.Big, take, Big.sub(x, d), x), d, (digit + Bool.pick(U32, take, 1, 0) : U32))

def even_word(n: U32) -> Bool:
  U32.is_eq(U32.and(n, 1), 0)

def decimal_fixed(+s: String, +len: Nat, +point: Nat, inside: Bool) -> String:
  match inside:
    case True{}: String.concat([String.take(s, point), ".", String.drop(s, point)])
    case False{}: String.append(s, String.repeat("0", Nat.sub(point, len)))

def decimal_format(+s: String, +len: Nat, +e: U32, scientific: Bool, small: Bool) -> String:
  match scientific small:
    case True{} _:
      tail = Bool.pick(String, Nat.is_eq(len, 1n), "", String.append(".", String.drop(s, 1n)))
      power = (U32.max(e, 60) - U32.min(e, 60) : U32)
      String.concat([String.take(s, 1n), tail, Bool.pick(String, U32.is_lt(e, 60), "e-", "e+"), U32.show(power)])
    case False{} True{}:
      String.concat(["0.", String.repeat("0", U32.to_nat((59 - e : U32))), s])
    case False{} False{}:
      +point = U32.to_nat((e - 59 : U32))
      decimal_fixed(s, len, point, Nat.is_lt(point, len))

def decimal_text(+digits: U32, limit: U32, count: Nat, exponent10: U32) -> String:
  +carry = U32.is_eq(digits, limit)
  +e = (exponent10 + Bool.pick(U32, carry, 1, 0) : U32)
  decimal_format(U32.show(Bool.pick(U32, carry, 1, digits)), Bool.pick(Nat, carry, 1n, count), e,
    Bool.or(U32.is_ge(e, 81), U32.is_le(e, 53)), U32.is_lt(e, 60))

def decimal_digits(fuel: Nat, done: Bool, acc: U32, rounded_value: U32, limit: U32, count: Nat, e: U32,
    pair: U32 & Big.Big, +d: Big.Big, +lo: Big.Big, +hi: Big.Big, +even: Bool) -> String:
  match fuel done:
    case 0n _: decimal_text(rounded_value, limit, count, e)
    case 1n+k True{}: decimal_text(rounded_value, limit, count, e)
    case 1n+k False{}:
      (q, +r) = pair
      +v = (acc * 10 + q : U32)
      +gap = Big.sub(d, r)
      +side = Big.cmp(r, gap)
      +up = Bool.or(Cmp.is_gt(side), Bool.and(Cmp.is_eq(side), Bool.not(even_word(v))))
      +distance = Big.cmp(Bool.pick(Big.Big, up, gap, r), Bool.pick(Big.Big, up, hi, lo))
      fits = Bool.or(Cmp.is_lt(distance), Bool.and(Cmp.is_eq(distance), even))
      decimal_digits(k, fits, v, (v + Bool.pick(U32, up, 1, 0) : U32), (limit * 10 : U32), 1n+count, e,
        decimal_digit(9n, grow(r, 10), d, 0), d, grow(lo, 10), grow(hi, 10), even)

def decimal_scale(fuel: Nat, +x: Big.Big, +d: Big.Big, +lo: Big.Big, +hi: Big.Big, e: U32, even: Bool, direction: Cmp) -> String:
  match fuel direction:
    case 1n+k LT{}:
      +next = grow(x, 10)
      step = Bool.pick(Cmp, Cmp.is_lt(Big.cmp(next, d)), LT{}, EQ{})
      decimal_scale(k, next, d, grow(lo, 10), grow(hi, 10), (e - 1 : U32), even, step)
    case 1n+k GT{}:
      +next = grow(d, 10)
      step = Bool.pick(Cmp, Cmp.is_ge(Big.cmp(x, grow(next, 10))), GT{}, EQ{})
      decimal_scale(k, x, next, lo, hi, (e + 1 : U32), even, step)
    case _ _:
      decimal_digits(9n, False{}, 0, 0, 1, 0n, e, decimal_digit(9n, x, d, 0), d, lo, hi, even)

def decimal_finite(+x: U32, zero: Bool, infinite: Bool) -> String:
  match zero infinite:
    case True{} _: "0"
    case False{} True{}: "inf"
    case False{} False{}:
      +e = exponent(x)
      +unit = twice_power((U32.max(e, 152) - 152 : U32))
      +d = twice_power((152 - U32.min(e, 152) : U32))
      +n = Big.mul(Big.from_word(U32.shln(fraction(x), 2n)), unit)
      +hi = Big.double(unit)
      half = Bool.and(U32.is_gt(e, 1), U32.is_eq(fraction(x), 8388608))
      step = Bool.pick(Cmp, Cmp.is_lt(Big.cmp(n, d)), LT{}, Bool.pick(Cmp, Cmp.is_ge(Big.cmp(n, grow(d, 10))), GT{}, EQ{}))
      decimal_scale(45n, n, d, Bool.pick(Big.Big, half, unit, hi), hi, 60, even_word(x), step)

def decimal_signed(+x: U32, invalid: Bool) -> String:
  match invalid:
    case True{}: "nan"
    case False{}:
      prefix = Bool.pick(String, U32.is_eq(sign(x), 0), "", "-")
      String.append(prefix, decimal_finite(x, U32.is_eq(mag(x), 0), U32.is_eq(mag(x), 2139095040)))

def show(x: F32) -> String:
  +bits = raw(x)
  decimal_signed(bits, isnan(bits))

def decimal_pack(signbit: U32, e: U32, tail: Bool, qr: Big.Big & Big.Big) -> F32:
  (q, r) = qr
  sticky_bit = Bool.or(tail, Bool.not(Big.is_zero(r)))
  boxed(pack(signbit, e, U32.or(Big.to_word(q), Bool.pick(U32, sticky_bit, 1, 0))))

def decimal_normal(fuel: Nat, below: Bool, signbit: U32, e: U32, x: Big.Big, +d: Big.Big, tail: Bool) -> F32:
  match fuel below:
    case 1n+k True{}:
      +next = Big.double(x)
      decimal_normal(k, Cmp.is_lt(Big.cmp(next, d)), signbit, (e - 1 : U32), next, d, tail)
    case _ _:
      decimal_pack(signbit, e, tail, Big.divmod(grow(grow(x, 8192), 8192), d))

# The adjusted decimal exponent is between -46 and 38. The estimate is at most six bits high.
def decimal_ratio(signbit: U32, +place: Nat, count: Nat, digits: Big.Big, tail: Bool) -> F32:
  +offset = (59n + count : Nat)
  +e = (U32.div((U32.from_nat(place) * 3322 : U32), 1000) + 232 : U32)
  num = times_power(Nat.sub(place, offset), 10, digits)
  den = times_power(Nat.sub(offset, place), 10, Big.from_word(1))
  +x = Big.mul(num, twice_power((427 - U32.min(e, 427) : U32)))
  +d = Big.mul(den, twice_power((U32.max(e, 427) - 427 : U32)))
  decimal_normal(6n, Cmp.is_lt(Big.cmp(x, d)), signbit, e, x, d, tail)

def decimal_range(low: Bool, high: Bool, signbit: U32, place: Nat, count: Nat, digits: Big.Big, tail: Bool) -> F32:
  match low high:
    case True{} _: boxed(signbit)
    case False{} True{}: boxed(U32.or(signbit, 2139095040))
    case False{} False{}: decimal_ratio(signbit, place, count, digits, tail)

def decimal_result(ok: Bool, signbit: U32, plus: Nat, minus: Nat, +count: Nat, digits: Big.Big, tail: Bool) -> Maybe<&2, F32>:
  match ok:
    case False{}: None{}
    case True{}:
      +place = Nat.sub((59n + plus : Nat), minus)
      small = Bool.or(Nat.is_eq(count, 0n), Nat.is_lt(place, 14n))
      Some{decimal_range(small, Nat.is_gt(place, 98n), signbit, place, count, digits, tail)}

def exponent_digits(s: String, ok: Bool, +value: Nat, +limit: Nat, +negative: Bool, signbit: U32,
    plus: Nat, minus: Nat, count: Nat, digits: Big.Big, tail: Bool) -> Maybe<&2, F32>:
  match s ok:
    case _ False{}: None{}
    case SNil{} True{}:
      decimal_result(True{}, signbit, (plus + Bool.pick(Nat, negative, 0n, value) : Nat),
        (minus + Bool.pick(Nat, negative, value, 0n) : Nat), count, digits, tail)
    case SCon{Chr{+c}, rest} True{}:
      n = U32.to_nat(U32.mod((c - 48 : U32), 10))
      exponent_digits(rest, Char.is_digit(Chr{c}), Nat.min(limit, (value * 10n + n : Nat)), limit,
        negative, signbit, plus, minus, count, digits, tail)

def decimal_exponent(s: String, negative: Bool, ok: Bool, signbit: U32, +plus: Nat, +minus: Nat,
    count: Nat, digits: Big.Big, tail: Bool) -> Maybe<&2, F32>:
  match s:
    case SNil{}: None{}
    case SCon{h, rest}:
      exponent_digits(SCon{h, rest}, ok, 0n, (plus + minus + 200n : Nat), negative, signbit, plus, minus, count, digits, tail)

# All binary32 rounding boundaries have at most 113 significant decimal digits.
def decimal_scan(s: String, ok: Bool, seen: Bool, +dot: Bool, signbit: U32, plus: Nat, minus: Nat,
    +count: Nat, +digits: Big.Big, tail: Bool) -> Maybe<&2, F32>:
  match s ok:
    case _ False{}: None{}
    case SNil{} True{}: decimal_result(seen, signbit, plus, minus, count, digits, tail)
    case SCon{'.', rest} True{}:
      decimal_scan(rest, Bool.not(dot), seen, True{}, signbit, plus, minus, count, digits, tail)
    case SCon{'e', SCon{'-', rest}} True{}:
      decimal_exponent(rest, True{}, seen, signbit, plus, minus, count, digits, tail)
    case SCon{'e', SCon{'+', rest}} True{}:
      decimal_exponent(rest, False{}, seen, signbit, plus, minus, count, digits, tail)
    case SCon{'e', rest} True{}:
      decimal_exponent(rest, False{}, seen, signbit, plus, minus, count, digits, tail)
    case SCon{Chr{+c}, rest} True{}:
      +n = U32.mod((c - 48 : U32), 10)
      +nonzero = U32.is_ne(n, 0)
      +significant = Bool.or(nonzero, Nat.is_ne(count, 0n))
      +keep = Nat.is_lt(count, 113n)
      acc = Bool.pick(Big.Big, keep, Big.scale_add(digits, Big.zero(), 10, n), digits)
      decimal_scan(rest, Char.is_digit(Chr{c}), True{}, dot, signbit,
        (plus + Bool.pick(Nat, significant, 1n, 0n) : Nat), (minus + Bool.pick(Nat, dot, 1n, 0n) : Nat),
        (count + Bool.pick(Nat, Bool.and(keep, significant), 1n, 0n) : Nat), acc, Bool.or(tail, Bool.and(nonzero, Bool.not(keep))))

def decimal_special(nan: Bool, inf: Bool, signbit: U32, s: String) -> Maybe<&2, F32>:
  match nan inf:
    case True{} _: Some{boxed(U32.or(signbit, 2143289344))}
    case False{} True{}: Some{boxed(U32.or(signbit, 2139095040))}
    case False{} False{}: decimal_scan(s, True{}, False{}, False{}, signbit, 0n, 0n, 0n, Big.zero(), False{})

def decimal_unsigned(signbit: U32, +s: String) -> Maybe<&2, F32>:
  decimal_special(String.eq(s, "nan"), Bool.or(String.eq(s, "inf"), String.eq(s, "infinity")), signbit, s)

def decimal_sign(s: String) -> Maybe<&2, F32>:
  match s:
    case SCon{'-', rest}: decimal_unsigned(2147483648, rest)
    case SCon{'+', rest}: decimal_unsigned(0, rest)
    case other: decimal_unsigned(0, other)

def read(s: String) -> Maybe<&2, F32>:
  decimal_sign(String.to_lower(String.trim_start(s)))
