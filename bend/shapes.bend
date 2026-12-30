import Base

type Tree is Type:
  Leaf{}
  Node{left: Tree, item: U32, right: Tree}

def keep.if(small: Bool, h: U32, t: List<&1, U32>) -> List<&1, U32>:
  match small:
    case True{}:
      Con{h, t}
    case False{}:
      t

def keep(+limit: U32, xs: List<&1, U32>) -> List<&1, U32>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+h, t}:
      keep.if(U32.is_lt(h, limit), h, keep(limit, t))

def twice(xs: List<&1, U32>) -> List<&1, U32>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+h, t}:
      Con{h, Con{(h + 1 : U32), twice(t)}}

def twice4(xs: List<&1, U32>) -> List<&1, U32>:
  twice(twice(twice(twice(xs))))

def join(xs: List<&1, U32>, ys: List<&1, U32>) -> List<&1, U32>:
  match xs:
    case Nil{}:
      ys
    case Con{h, t}:
      Con{h, join(t, ys)}

def flip(xs: List<&1, U32>, done: List<&1, U32>) -> List<&1, U32>:
  match xs:
    case Nil{}:
      done
    case Con{h, t}:
      flip(t, Con{h, done})

def head(xs: List<&1, U32>, other: U32) -> U32:
  match xs:
    case Nil{}:
      other
    case Con{h, t}:
      h

def total(xs: List<&1, U32>, sum: U32) -> U32:
  match xs:
    case Nil{}:
      sum
    case Con{h, t}:
      total(t, (sum + h : U32))

def insert.at(under: Bool, x: U32, left: Tree, item: U32, right: Tree, into_left: Tree) -> Tree:
  match under:
    case True{}:
      Node{into_left, item, right}
    case False{}:
      Node{left, item, Node{right, x, Leaf{}}}

def mirror(t: Tree) -> Tree:
  match t:
    case Leaf{}:
      Leaf{}
    case Node{left, item, right}:
      Node{mirror(right), item, mirror(left)}

def items(t: Tree, rest: List<&1, U32>) -> List<&1, U32>:
  match t:
    case Leaf{}:
      rest
    case Node{left, item, right}:
      items(left, Con{item, items(right, rest)})

def sample() -> Tree:
  Node{Node{Leaf{}, 1, Leaf{}}, 2, Node{Leaf{}, 4294967290, Leaf{}}}

def run(+limit: U32, xs: List<&1, U32>) -> U32:
  total(flip(keep(limit, join(twice4(xs), items(mirror(sample()), Nil{}))), Nil{}), (0 - 1 : U32))

def main() -> IO(Unit):
  IO.print(U32.show((run(1000, [7, 900, 4000000000]) + head(keep(5, [9, 4, 3]), 0) : U32)))
