import Base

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
