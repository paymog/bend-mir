import Base
import ./shapes.bend as S

def grow(xs: List<&1, U32>) -> List<&1, U32>:
  S.twice4(S.twice4(xs))

def shuffle(+limit: U32, xs: List<&1, U32>) -> U32:
  S.total(S.flip(S.keep(limit, S.join(xs, Con{9, Nil{}})), Nil{}), 0)

def main() -> IO(Unit):
  do IO<Unit>:
    _ : Unit <- IO.print(U32.show(shuffle(4000000000, grow([1, 2, 4294967290]))))
    _ : Unit <- IO.print(U32.show(shuffle(4000000000, grow(grow([1, 2, 4294967290])))))
    _ : Unit <- IO.print(U32.show(S.head(grow(grow([5, 6])), 0)))
    IO.print(U32.show(shuffle(4000000000, S.twice(S.twice(S.twice4(grow(grow([1, 2, 4294967290]))))))))
