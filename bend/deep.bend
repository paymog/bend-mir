import Base
import ./spike.bend as Spike

def build(n: Nat, +i: U32, xs: List<&1, U32>) -> List<&1, U32>:
  match n:
    case 0n:
      xs
    case 1n+p:
      build(p, (i + 1 : U32), Con{i, xs})

def main() -> IO(Unit):
  do IO<Unit>:
    _ : Unit <- IO.print(U32.show(Spike.run(4000000000, build(1000n, 1, []))))
    _ : Unit <- IO.print(U32.show(Spike.run(4000000000, build(10000n, 1, []))))
    _ : Unit <- IO.print(U32.show(Spike.run(4000000000, build(100000n, 1, []))))
    _ : Unit <- IO.print(U32.show(Spike.run(4000000000, build(1000000n, 1, []))))
    IO.print(U32.show(Spike.run(4000000000, build(10000000n, 1, []))))
