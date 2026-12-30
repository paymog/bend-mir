import Base

def loop(n: Nat, x: U32) -> U32:
  match n:
    case 0n:
      x
    case 1n+m:
      loop(m, (x + 1 : U32))

def divide(x: U32, y: U32) -> U32:
  (x / y : U32)

def choose(x: U32, b: Bool) -> U32:
  match b:
    case True{}:
      x
    case False{}:
      7

def main() -> IO(Unit):
  IO.print(U32.show(divide(9, 4)))
