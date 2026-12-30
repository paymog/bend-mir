import Base

def mix(x: U32, y: U32) -> U32:
  ((x * 31 : U32) + y : U32)

def mix_all(+k: U32, xs: List<&1, U32>) -> List<&1, U32>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      Con{mix(h, k), mix_all(k, t)}

def fold(xs: List<&1, U32>, acc: U32) -> U32:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      fold(t, mix(acc, h))

def run(+k: U32, xs: List<&1, U32>) -> U32:
  fold(mix_all(k, xs), 7)

def main() -> IO(Unit):
  IO.print(U32.show(run(4000000000, [1, 2, 3, 4294967295])))
