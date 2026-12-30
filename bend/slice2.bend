import Base

def seven() -> U32:
  7

def swap(x: U32, y: U32, z: U32) -> U32:
  ((z - x : U32) * y : U32)

def nest(+x: U32) -> U32:
  swap(swap(x, seven(), 4294967295), (x + 1 : U32), swap(1, x, 0))

def all(+a: U32, +b: U32, +c: U32) -> U32:
  (nest((a - b : U32)) + (nest(c) - swap(a, b, c) : U32) : U32)

def main() -> IO(Unit):
  do IO<Unit>:
    _ : Unit <- IO.print(U32.show(all(0, 1, 4294967295)))
    _ : Unit <- IO.print(U32.show(all(123456789, 987654321, 5)))
    IO.print(U32.show(all(0, 0, 0)))
