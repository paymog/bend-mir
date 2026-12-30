import Base

type Color is Data:
  Red{}
  Mixed{red: U32, dark: Bool}

type Shape is Type:
  Dot{}
  Ring{inside: Shape, color: Color, size: U32}
  Row{items: List<&1, U32>, next: Shape}

# Names that Rattle or AnTT keep for themselves.
def loop(value: U32, +fn: U32) -> U32:
  ((value * fn : U32) - fn : U32)

def bigger(~f: U32 -> U32, xs: List<&1, U32>) -> List<&1, U32>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      Con{f(h), bigger(~f, t)}

def first(xs: List<&1, U32>) -> Maybe<&1, U32 & List<&1, U32>>:
  match xs:
    case Nil{}:
      None{}
    case Con{h, t}:
      Some{(h, t)}

def first_or(m: Maybe<&1, U32 & List<&1, U32>>, other: U32) -> U32:
  match m:
    case None{}:
      other
    case Some{(h, t)}:
      h

def zip(xs: List<&1, U32>, ys: List<&1, U32>) -> List<&1, U32 & U32>:
  match xs ys:
    case Con{x, xt} Con{y, yt}:
      Con{(x, y), zip(xt, yt)}
    case _ _:
      Nil{}

def dot(ps: List<&1, U32 & U32>, sum: U32) -> U32:
  match ps:
    case Nil{}:
      sum
    case Con{(x, y), t}:
      dot(t, (sum + (x * y : U32) : U32))

def flat(xss: List<&1, List<&1, U32>>) -> List<&1, U32>:
  match xss:
    case Nil{}:
      Nil{}
    case Con{xs, t}:
      List.append(&1, U32, xs, flat(t))

def weigh(c: Color) -> U32:
  match c:
    case Red{}:
      1
    case Mixed{red, True{}}:
      red
    case Mixed{red, False{}}:
      (red + 100 : U32)

def sum(xs: List<&1, U32>) -> U32:
  match xs:
    case Nil{}:
      0
    case Con{h, t}:
      (h + sum(t) : U32)

def area(s: Shape) -> U32:
  match s:
    case Dot{}:
      1
    case Ring{inside, color, size}:
      ((area(inside) * size : U32) + weigh(color) : U32)
    case Row{items, next}:
      (sum(items) + area(next) : U32)

def outer(s: Shape) -> Shape:
  match s:
    case Dot{}:
      Dot{}
    case Ring{inside, color, size}:
      Ring{Dot{}, color, size}
    case Row{items, next}:
      outer(next)

def order(a: U32, b: U32) -> Cmp:
  U32.cmp(a, b)

def rank(c: Cmp) -> U32:
  match c:
    case LT{}:
      1
    case EQ{}:
      2
    case GT{}:
      3

def both(+a: U32, +b: U32) -> U32:
  ((rank(order(a, b)) * 10 : U32) + rank(order(b, a)) : U32)

def main() -> IO(Unit):
  do IO<Unit>:
    _ : Unit <- IO.print(U32.show(loop(3, 4294967295)))
    _ : Unit <- IO.print(U32.show(sum(bigger(~(x => (x * 3 : U32)), [1, 2, 3]))))
    _ : Unit <- IO.print(U32.show(first_or(first([8, 9]), 5)))
    _ : Unit <- IO.print(U32.show(dot(zip([1, 2, 3], [4, 5]), 0)))
    _ : Unit <- IO.print(U32.show(sum(flat([[1, 2], [], [3]]))))
    _ : Unit <- IO.print(U32.show(area(Ring{Row{[5, 6], Dot{}}, Mixed{7, False{}}, 4})))
    _ : Unit <- IO.print(U32.show(area(outer(Row{[5], Ring{Row{[1], Dot{}}, Red{}, 9}}))))
    _ : Unit <- IO.print(U32.show(both(3, 4294967295)))
    IO.print(U32.show(both(7, 7)))
