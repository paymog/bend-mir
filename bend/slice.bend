import Base

def seed() -> U32:
  4000000000

def mix(x: U32, y: U32) -> U32:
  ((x * 31 : U32) + y : U32)

def gap(x: U32, y: U32) -> U32:
  (x - y : U32)

def square(+x: U32) -> U32:
  (x * x : U32)

def run(+a: U32, +b: U32) -> U32:
  gap(mix(square(a), gap(b, a)), mix(seed(), square(mix(a, b))))

def main() -> IO(Unit):
  IO.print(U32.show(run(9, 4)))
