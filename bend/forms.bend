import ./spike.bend as Spike
import ./shapes.bend as Shapes
import ./more.bend as More

def repeat(n: Nat, x: U32) -> U32:
  match n:
    case 0n:
      x
    case 1n+m:
      repeat(m, (x + 1 : U32))

def if_small(x: U32, b: Bool) -> U32:
  match b:
    case True{}:
      x
    case False{}:
      7

def up(n: Nat, +i: U32, xs: List<&1, U32>) -> List<&1, U32>:
  match n:
    case 0n:
      xs
    case 1n+p:
      up(p, (i + 1 : U32), Con{i, xs})

def lists(a: U32, n: U32) -> U32:
  Spike.run(a, up(U32.to_nat(n), 1, []))

def trees(limit: U32, x: U32) -> U32:
  Shapes.run(limit, [7, x, 4000000000])

def loop(n: U32, x: U32) -> U32:
  repeat(U32.to_nat(n), x)

def choose(x: U32, +y: U32) -> U32:
  if_small(x, U32.is_lt(y, 5))

def compare(+a: U32, +b: U32) -> U32:
  More.both(a, b)

def closure(k: U32) -> U32 -> U32:
  x => (x * k : U32)

def add3(a: U32, b: U32, c: U32) -> U32:
  ((a + b : U32) + c : U32)

def twice(~f: U32 -> U32, x: U32) -> U32:
  f(f(x))

def pick(b: Bool, k: U32) -> U32 -> U32:
  match b:
    case True{}:
      closure(k)
    case False{}:
      add3(k, 5)

def closures(+a: U32, +b: U32) -> U32:
  (pick(U32.is_lt(a, b), a)(b) + twice(~(x => (x * 3 : U32)), b) : U32)

def through(fs: List<&1, U32 -> U32>, x: U32) -> U32:
  match fs:
    case Nil{}:
      x
    case Con{f, t}:
      through(t, f(x))

def functions(+a: U32, +b: U32) -> U32:
  through([closure(a), add3(b, 1), U32.add(7), pick(U32.is_eq(a, b), 3)], 11)

def shapes(+a: U32, +b: U32) -> U32:
  More.area(More.Ring{More.Row{[a, 6], More.Dot{}}, More.Mixed{b, U32.is_lt(a, 9)}, 4})

def divide(a: U32, b: U32) -> U32:
  (a / b : U32)

def remainder(a: U32, b: U32) -> U32:
  (a % b : U32)

def bits(+a: U32, +b: U32) -> U32:
  (U32.xor(a, b) + U32.shln(U32.and(a, b), 3n) : U32)

def back(a: U32, b: U32) -> U32:
  U32.from_nat(Nat.add(U32.to_nat(a), U32.to_nat(b)))

def naturals(a: U32, b: U32) -> U32:
  U32.from_nat(Nat.mul(U32.to_nat(a), U32.to_nat(b)))

def equal(+a: U32, +b: U32) -> U32:
  Bool.pick(U32, U32.is_eq(a, b), 1, 2)

def largest(xs: List<&2, U32>, sum: U32) -> U32:
  match xs:
    case Nil{}:
      sum
    case Con{h, t}:
      largest(t, ((sum * 31 : U32) + h : U32))

def sorted(+a: U32, +b: U32) -> U32:
  largest(List.sort(~U32, ~U32.is_lt, [a, b, 77, a, 5000]), 3)

def text(s: String, sum: U32) -> U32:
  match s:
    case SNil{}:
      sum
    case SCon{Chr{c}, t}:
      text(t, ((sum * 31 : U32) + c : U32))

def strings(a: U32, b: U32) -> U32:
  text(String.append(U32.show(a), U32.show(b)), 7)

def main() -> IO(Unit):
  IO.print(U32.show(lists(3, 4)))
