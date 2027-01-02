import Base

def bits(+c: U32) -> U32:
  (U32.and(c, 63) + 128 : U32)

def three(is_short: Bool, +c: U32, rest: List<&2, U32>) -> List<&2, U32>:
  match is_short:
    case True{}:
      Con{(U32.shrn(c, 12n) + 224 : U32), Con{bits(U32.shrn(c, 6n)), Con{bits(c), rest}}}
    case False{}:
      Con{(U32.shrn(c, 18n) + 240 : U32), Con{bits(U32.shrn(c, 12n)), Con{bits(U32.shrn(c, 6n)), Con{bits(c), rest}}}}

def two(is_short: Bool, +c: U32, rest: List<&2, U32>) -> List<&2, U32>:
  match is_short:
    case True{}:
      Con{(U32.shrn(c, 6n) + 192 : U32), Con{bits(c), rest}}
    case False{}:
      three(U32.is_lt(c, 65536), c, rest)

def one(is_short: Bool, +c: U32, rest: List<&2, U32>) -> List<&2, U32>:
  match is_short:
    case True{}:
      Con{c, rest}
    case False{}:
      two(U32.is_lt(c, 2048), c, rest)

# A surrogate and a number above 0x10FFFF stand for no character.
def above(is_low: Bool, +c: U32) -> U32:
  match is_low:
    case True{}:
      c
    case False{}:
      Bool.pick(U32, U32.is_lt(c, 57344), 65533, Bool.pick(U32, U32.is_lt(c, 1114112), c, 65533))

def letter(+c: U32, rest: List<&2, U32>) -> List<&2, U32>:
  one(U32.is_lt(c, 128), c, rest)

def utf8(text: String, end: List<&2, U32>) -> List<&2, U32>:
  match text:
    case SNil{}:
      end
    case SCon{Chr{+c}, rest}:
      letter(above(U32.is_lt(c, 55296), c), utf8(rest, end))

def line() -> List<&2, U32>:
  [10]

def zero() -> U32:
  0

def first() -> U32:
  1

def second() -> U32:
  2

def statuses() -> U32:
  256

def refusal() -> List<&2, U32>:
  utf8("bend: exit code must be in 0..255", line())

# Text from UTF-8. What is left of a letter: the count of its bytes, its bits so far, and the next byte's range.
type Part is Data:
  Part{need: U32, bits: U32, low: U32, high: U32}

def whole() -> Part:
  Part{0, 0, 128, 191}

def fits(+b: U32, +low: U32, +high: U32) -> Bool:
  Bool.and(U32.is_ge(b, low), U32.is_le(b, high))

def lead(+b: U32) -> Part:
  Bool.pick(Part, U32.is_lt(b, 194), whole(),
    Bool.pick(Part, U32.is_lt(b, 224), Part{1, U32.and(b, 31), 128, 191},
      Bool.pick(Part, U32.is_lt(b, 240),
        Part{2, U32.and(b, 15), Bool.pick(U32, U32.is_eq(b, 224), 160, 128), Bool.pick(U32, U32.is_eq(b, 237), 159, 191)},
        Bool.pick(Part, U32.is_lt(b, 245),
          Part{3, U32.and(b, 7), Bool.pick(U32, U32.is_eq(b, 240), 144, 128), Bool.pick(U32, U32.is_eq(b, 244), 143, 191)},
          whole()))))

def lead_text(+b: U32) -> List<&2, U32>:
  Bool.pick(List<&2, U32>, U32.is_lt(b, 128), [b],
    Bool.pick(List<&2, U32>, fits(b, 194, 244), [], [65533]))

def more_bits(+c: U32, +b: U32) -> U32:
  U32.or(U32.shln(c, 6n), U32.and(b, 63))

def after(part: Part, +b: U32) -> Part:
  match part:
    case Part{+need, +c, +low, +high}:
      Bool.pick(Part, Bool.and(U32.is_gt(need, 1), fits(b, low, high)),
        Part{(need - 1 : U32), more_bits(c, b), 128, 191},
        Bool.pick(Part, Bool.and(U32.is_eq(need, 1), fits(b, low, high)), whole(), lead(b)))

def text_of(part: Part, +b: U32) -> List<&2, U32>:
  match part:
    case Part{+need, +c, +low, +high}:
      Bool.pick(List<&2, U32>, U32.is_eq(need, 0), lead_text(b),
        Bool.pick(List<&2, U32>, fits(b, low, high),
          Bool.pick(List<&2, U32>, U32.is_eq(need, 1), [more_bits(c, b)], []),
          Con{65533, lead_text(b)}))

def in_front(letters: List<&2, U32>, rest: String) -> String:
  match letters:
    case Nil{}:
      rest
    case Con{c, more}:
      SCon{Chr{c}, in_front(more, rest)}

def unfinished(part: Part) -> String:
  match part:
    case Part{need, c, low, high}:
      Bool.pick(String, U32.is_eq(need, 0), "", SCon{Chr{65533}, ""})

def decode(bytes: List<&2, U32>, +part: Part) -> String:
  match bytes:
    case Nil{}:
      unfinished(part)
    case Con{+b, rest}:
      in_front(text_of(part, b), decode(rest, after(part, b)))

def to_text(bytes: List<&2, U32>) -> String:
  decode(bytes, whole())

# Strings that each end with a zero.
def in_first(b: U32, strings: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match strings:
    case Nil{}:
      [[b]]
    case Con{first, rest}:
      Con{Con{b, first}, rest}

def split_at(is_end: Bool, b: U32, strings: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match is_end:
    case True{}:
      Con{[], strings}
    case False{}:
      in_first(b, strings)

def strings(bytes: List<&2, U32>) -> List<&2, List<&2, U32>>:
  match bytes:
    case Nil{}:
      []
    case Con{+b, rest}:
      split_at(U32.is_eq(b, 0), b, strings(rest))

def texts(all: List<&2, List<&2, U32>>) -> List<&2, String>:
  match all:
    case Nil{}:
      []
    case Con{bytes, rest}:
      Con{to_text(bytes), texts(rest)}

def arguments(bytes: List<&2, U32>) -> List<&2, String>:
  texts(strings(bytes))

# What follows a name and `=`.
def value_if(is_same: Bool, rest: List<&2, U32>) -> Maybe<&2, List<&2, U32>>:
  match is_same:
    case True{}:
      Some{rest}
    case False{}:
      None{}

def both(is_same: Bool, rest: Maybe<&2, List<&2, U32>>) -> Maybe<&2, List<&2, U32>>:
  match is_same:
    case True{}:
      rest
    case False{}:
      None{}

def value_of(name: List<&2, U32>, entry: List<&2, U32>) -> Maybe<&2, List<&2, U32>>:
  match name entry:
    case Nil{} Nil{}:
      None{}
    case Nil{} Con{b, rest}:
      value_if(U32.is_eq(b, 61), rest)
    case Con{a, more} Nil{}:
      None{}
    case Con{a, more} Con{b, rest}:
      both(U32.is_eq(a, b), value_of(more, rest))

def missing() -> Result<&1, &1, U32 & String, String>:
  Fail{(2, "No such file or directory")}

def or_look(found: Maybe<&2, List<&2, U32>>, later: Result<&1, &1, U32 & String, String>)
  -> Result<&1, &1, U32 & String, String>:
  match found:
    case Some{bytes}:
      Done{to_text(bytes)}
    case None{}:
      later

def look(entries: List<&2, List<&2, U32>>, +name: List<&2, U32>) -> Result<&1, &1, U32 & String, String>:
  match entries:
    case Nil{}:
      missing()
    case Con{entry, rest}:
      or_look(value_of(name, entry), look(rest, name))

def is_name(name: List<&2, U32>) -> Bool:
  match name:
    case Nil{}:
      True{}
    case Con{+b, rest}:
      Bool.and(Bool.not(Bool.or(U32.is_eq(b, 0), U32.is_eq(b, 61))), is_name(rest))

def look_if(is_good: Bool, name: List<&2, U32>, bytes: List<&2, U32>) -> Result<&1, &1, U32 & String, String>:
  match is_good:
    case True{}:
      look(strings(bytes), name)
    case False{}:
      missing()

def variable(name: String, bytes: List<&2, U32>) -> Result<&1, &1, U32 & String, String>:
  +n = utf8(name, [])
  look_if(is_name(n), n, bytes)

# One request to Linux. It gives an error's number or 0, a number, and bytes.
type Reply is Data:
  Reply{error: U32, value: U32, bytes: List<&2, U32>}

def linux(job: U32, a: U32, b: U32, c: U32, d: U32, bytes: List<&2, U32>) -> IO(Reply):
  import "./linux.c"
  import "./linux.js"

def take_word(bytes: List<&2, U32>, count: Nat) -> U32:
  match bytes count:
    case Nil{} _:
      0
    case Con{b, rest} 0n:
      0
    case Con{b, rest} 1n+m:
      U32.or(b, U32.shln(take_word(rest, m), 8n))

def word_at(bytes: List<&2, U32>, start: Nat) -> U32:
  take_word(List.drop(&2, U32, bytes, start), 4n)

def received(reply: Reply) -> List<&2, U32>:
  match reply:
    case Reply{error, value, bytes}:
      bytes

def clock(which: U32) -> IO(List<&2, U32>):
  do IO<List<&2, U32>>:
    reply : Reply <- linux(1, which, 0, 0, 0, [])
    return received(reply)

def times(+bytes: List<&2, U32>) -> U32 & U32 & U32:
  (word_at(bytes, 4n), word_at(bytes, 0n), word_at(bytes, 8n))

def little(+n: U32, rest: List<&2, U32>) -> List<&2, U32>:
  U32.and(n, 255) <> U32.and(U32.shrn(n, 8n), 255) <> U32.and(U32.shrn(n, 16n), 255) <> U32.shrn(n, 24n) <> rest

def deadline(+ms: U32, +bytes: List<&2, U32>) -> List<&2, U32>:
  +ns = (word_at(bytes, 8n) + (U32.mod(ms, 1000) * 1000000 : U32) : U32)
  +low = word_at(bytes, 0n)
  +sec = (low + U32.div(ms, 1000) + U32.div(ns, 1000000000) : U32)
  high = (word_at(bytes, 4n) + Bool.pick(U32, U32.is_lt(sec, low), 1, 0) : U32)
  little(sec, little(high, little(U32.mod(ns, 1000000000), [0, 0, 0, 0])))

def sleep(ms: U32) -> IO(Unit):
  do IO<Unit>:
    bytes : List<&2, U32> <- clock(1)
    reply : Reply <- linux(11, 0, 0, 0, 0, deadline(ms, bytes))
    return Unit{}
def monotonic() -> IO(U32 & U32 & U32):
  do IO<U32 & U32 & U32>:
    bytes : List<&2, U32> <- clock(1)
    return times(bytes)

def wall() -> IO(U32 & U32 & U32):
  do IO<U32 & U32 & U32>:
    bytes : List<&2, U32> <- clock(0)
    return times(bytes)

def times_number(a: Nat, +b: U32) -> Nat:
  Nat.mul(a, U32.to_nat(b))

def milliseconds(+bytes: List<&2, U32>) -> Nat:
  low = U32.to_nat(word_at(bytes, 0n))
  high = times_number(times_number(U32.to_nat(word_at(bytes, 4n)), 65536), 65536)
  Nat.add(times_number(Nat.add(high, low), 1000), U32.to_nat(U32.div(word_at(bytes, 8n), 1000000)))

def now() -> IO(Nat):
  do IO<Nat>:
    bytes : List<&2, U32> <- clock(1)
    return milliseconds(bytes)

def affine(-A: Data, xs: List<&2, A>) -> List<&1, A>:
  match xs:
    case Nil{}:
      []
    case Con{h, t}:
      h <> affine(A, t)

def args() -> IO(List<&1, String>):
  do IO<List<&1, String>>:
    reply : Reply <- linux(2, 0, 0, 0, 0, [])
    return affine(String, texts(strings(received(reply))))

def args_bytes() -> IO(List<&1, List<&2, U32>>):
  do IO<List<&1, List<&2, U32>>>:
    reply : Reply <- linux(2, 0, 0, 0, 0, [])
    return affine(List<&2, U32>, strings(received(reply)))

def get_env(name: String) -> IO(Result<&1, &1, U32 & String, String>):
  do IO<Result<&1, &1, U32 & String, String>>:
    reply : Reply <- linux(2, 1, 0, 0, 0, [])
    return variable(name, received(reply))

# ---- Files

type Message is Data:
  Message{code: U32, text: String}

def messages() -> List<&2, Message>:
  [Message{1, "Operation not permitted"}, Message{2, "No such file or directory"}, Message{4, "Interrupted system call"},
   Message{5, "Input/output error"},
   Message{6, "No such device or address"}, Message{9, "Bad file descriptor"}, Message{11, "Resource temporarily unavailable"},
   Message{12, "Cannot allocate memory"}, Message{13, "Permission denied"}, Message{14, "Bad address"},
   Message{16, "Device or resource busy"},
   Message{17, "File exists"}, Message{19, "No such device"}, Message{20, "Not a directory"}, Message{21, "Is a directory"},
   Message{22, "Invalid argument"}, Message{23, "Too many open files in system"}, Message{24, "Too many open files"},
   Message{26, "Text file busy"}, Message{27, "File too large"}, Message{28, "No space left on device"}, Message{29, "Illegal seek"},
   Message{30, "Read-only file system"}, Message{32, "Broken pipe"}, Message{36, "File name too long"},
   Message{38, "Function not implemented"}, Message{40, "Too many levels of symbolic links"},
   Message{75, "Value too large for defined data type"},
   Message{84, "Invalid or incomplete multibyte or wide character"}, Message{90, "Message too long"},
   Message{98, "Address already in use"}, Message{99, "Cannot assign requested address"}, Message{101, "Network is unreachable"},
   Message{103, "Software caused connection abort"}, Message{104, "Connection reset by peer"}, Message{105, "No buffer space available"},
   Message{107, "Transport endpoint is not connected"}, Message{110, "Connection timed out"}, Message{111, "Connection refused"},
   Message{113, "No route to host"}, Message{122, "Disk quota exceeded"}]

def or_later(is_it: Bool, message: String, later: String) -> String:
  match is_it:
    case True{}:
      message
    case False{}:
      later

def message(all: List<&2, Message>, +error: U32) -> String:
  match all:
    case Nil{}:
      "Unknown error"
    case Con{Message{code, text}, rest}:
      or_later(U32.is_eq(code, error), text, message(rest, error))

def failure(-A: Type, +error: U32) -> Result<&1, &1, U32 & String, A>:
  Fail{(error, message(messages(), error))}

def outcome(-A: Type, is_good: Bool, error: U32, value: A) -> Result<&1, &1, U32 & String, A>:
  match is_good:
    case True{}:
      Done{value}
    case False{}:
      failure(A, error)

def result(-A: Type, +error: U32, value: A) -> Result<&1, &1, U32 & String, A>:
  outcome(A, U32.is_eq(error, 0), error, value)

def random_word(full: Bool, +error: U32, bytes: List<&2, U32>) -> Result<&1, &1, U32 & String, U32>:
  match full:
    case True{}:
      result(U32, error, take_word(bytes, 4n))
    case False{}:
      failure(U32, Bool.pick(U32, U32.is_eq(error, 0), 5, error))

def random_result(reply: Reply) -> Result<&1, &1, U32 & String, U32>:
  match reply:
    case Reply{error, count, bytes}:
      random_word(U32.is_eq(count, 4), error, bytes)

def random_u32() -> IO(Result<&1, &1, U32 & String, U32>):
  do IO<Result<&1, &1, U32 & String, U32>>:
    reply : Reply <- linux(10, 0, 4, 0, 0, [])
    return random_result(reply)

def error_of(reply: Reply) -> U32:
  match reply:
    case Reply{error, value, bytes}:
      error

def value_in(reply: Reply) -> U32:
  match reply:
    case Reply{error, value, bytes}:
      value

def either(-A: Type, is_first: Bool, a: IO(A), b: IO(A)) -> IO(A):
  match is_first:
    case True{}:
      a
    case False{}:
      b

def put(file: U32, bytes: List<&2, U32>) -> IO(Unit):
  do IO<Unit>:
    reply : Reply <- linux(0, file, 0, 0, 0, bytes)
    either(Unit, U32.is_eq(error_of(reply), 0), IO.pure(Unit, Unit{}), IO.exit(1))

def print(text: String) -> IO(Unit):
  put(1, utf8(text, line()))

def write(text: String) -> IO(Unit):
  put(1, utf8(text, []))

def print_err(text: String) -> IO(Unit):
  put(2, utf8(text, line()))

def has(~is_it: U32 -> Bool, bytes: List<&2, U32>) -> Bool:
  match bytes:
    case Nil{}:
      False{}
    case Con{b, rest}:
      Bool.or(is_it(b), has(~is_it, rest))

def is_wide(b: U32) -> Bool:
  U32.is_gt(b, 255)

def is_zero(b: U32) -> Bool:
  U32.is_eq(b, 0)

# The flags of Linux, with O_NOCTTY, for a mode; 0 for none.
def flags(+mode: String) -> U32:
  Bool.pick(U32, String.eq(mode, "r"), 256,
    Bool.pick(U32, String.eq(mode, "r+"), 258,
      Bool.pick(U32, String.eq(mode, "w"), 833,
        Bool.pick(U32, String.eq(mode, "a"), 1345,
          Bool.pick(U32, String.eq(mode, "x"), 449, 0)))))

def permissions(+flags: U32) -> U32:
  Bool.pick(U32, U32.is_eq(U32.and(flags, 64), 0), 0, 420)

def is_longer(bytes: List<&2, U32>, most: Nat) -> Bool:
  match bytes most:
    case Nil{} _:
      False{}
    case Con{b, rest} 0n:
      True{}
    case Con{b, rest} 1n+m:
      is_longer(rest, m)

# Linux takes a path of at most 4095 bytes.
def open_error(+path: List<&2, U32>, +flags: U32) -> U32:
  Bool.pick(U32, has(~is_wide, path), 22,
    Bool.pick(U32, has(~is_zero, path), 84,
      Bool.pick(U32, U32.is_eq(flags, 0), 22,
        Bool.pick(U32, is_longer(path, U32.to_nat(4095)), 36, 0))))

def open_file(+path: List<&2, U32>, +flags: U32) -> IO(Result<&1, &1, U32 & String, U32>):
  do IO<Result<&1, &1, U32 & String, U32>>:
    reply : Reply <- linux(3, flags, permissions(flags), 0, 0, List.append(&2, U32, path, [0]))
    +r : Reply = reply
    return result(U32, error_of(r), value_in(r))

def open_checked(+error: U32, path: List<&2, U32>, flags: U32) -> IO(Result<&1, &1, U32 & String, U32>):
  either(Result<&1, &1, U32 & String, U32>, U32.is_eq(error, 0), open_file(path, flags),
    IO.pure(Result<&1, &1, U32 & String, U32>, failure(U32, error)))

def open_bytes(path_in: List<&2, U32>, mode: String) -> IO(Result<&1, &1, U32 & String, U32>):
  +path = path_in
  +f = flags(mode)
  open_checked(open_error(path, f), path, f)

def open(path: String, mode: String) -> IO(Result<&1, &1, U32 & String, U32>):
  open_bytes(utf8(path, []), mode)

def is_line_end(bytes: List<&2, U32>) -> Bool:
  match bytes:
    case Nil{}:
      False{}
    case Con{b, rest}:
      U32.is_eq(b, 10)

def is_last(+reply: Reply, is_line: Bool, +got: U32, +max: U32) -> Bool:
  Bool.or(U32.is_eq(value_in(reply), 0),
    Bool.or(U32.is_ge((got + value_in(reply) : U32), max), Bool.and(is_line, is_line_end(received(reply)))))

def filled(+got: U32, +error: U32, chunks: List<&2, List<&2, U32>>) -> Result<&1, &1, U32 & String, List<&2, U32>>:
  result(List<&2, U32>, Bool.pick(U32, U32.is_eq(got, 0), error, 0),
    List.concat(&2, U32, List.reverse(&2, List<&2, U32>, chunks)))

# Reads until it has `max` bytes, or a line, or the file ends. Each read gives a byte or ends the loop.
def fill(fuel: Nat, +job: U32, +file: U32, +is_line: Bool, +offset: U32, +max: U32, +got: U32,
  +chunks: List<&2, List<&2, U32>>) -> IO(Result<&1, &1, U32 & String, List<&2, U32>>):
  match fuel:
    case 0n:
      IO.pure(Result<&1, &1, U32 & String, List<&2, U32>>, filled(got, 0, chunks))
    case 1n+n:
      do IO<Result<&1, &1, U32 & String, List<&2, U32>>>:
        reply : Reply <- linux(job, file,
          Bool.pick(U32, is_line, 1, U32.min(65536, (max - got : U32))), offset, got, [])
        +r : Reply = reply
        +more : List<&2, List<&2, U32>> = Con{received(r), chunks}
        +sum : U32 = (got + value_in(r) : U32)
        either(Result<&1, &1, U32 & String, List<&2, U32>>, is_last(r, is_line, got, max),
          IO.pure(Result<&1, &1, U32 & String, List<&2, U32>>, filled(sum, error_of(r), more)),
          fill(n, job, file, is_line, offset, max, sum, more))

def fill_all(job: U32, file: U32, is_line: Bool, offset: U32, +max: U32)
  -> IO(Result<&1, &1, U32 & String, List<&2, U32>>):
  +most = U32.min(max, 2147483647)
  fill(1n+U32.to_nat(most), job, file, is_line, offset, most, 0, [])

def as_text(r: Result<&1, &1, U32 & String, List<&2, U32>>) -> Result<&1, &1, U32 & String, String>:
  match r:
    case Done{bytes}:
      Done{to_text(bytes)}
    case Fail{e}:
      Fail{e}

def read_bytes(file_in: U32, max: U32) -> IO(U32 & Result<&1, &1, U32 & String, List<&2, U32>>):
  +file = file_in
  do IO<U32 & Result<&1, &1, U32 & String, List<&2, U32>>>:
    r : Result<&1, &1, U32 & String, List<&2, U32>> <- fill_all(4, file, False{}, 0, max)
    return (file, r)

def read_at(file_in: U32, offset: U32, max: U32) -> IO(U32 & Result<&1, &1, U32 & String, List<&2, U32>>):
  +file = file_in
  do IO<U32 & Result<&1, &1, U32 & String, List<&2, U32>>>:
    r : Result<&1, &1, U32 & String, List<&2, U32>> <- fill_all(5, file, False{}, offset, max)
    return (file, r)

def read(file_in: U32, max: U32) -> IO(U32 & Result<&1, &1, U32 & String, String>):
  +file = file_in
  do IO<U32 & Result<&1, &1, U32 & String, String>>:
    r : Result<&1, &1, U32 & String, List<&2, U32>> <- fill_all(4, file, False{}, 0, max)
    return (file, as_text(r))

def read_line(file_in: U32, max: U32) -> IO(U32 & Result<&1, &1, U32 & String, String>):
  +file = file_in
  do IO<U32 & Result<&1, &1, U32 & String, String>>:
    r : Result<&1, &1, U32 & String, List<&2, U32>> <- fill_all(4, file, True{}, 0, max)
    return (file, as_text(r))

def written(+file: U32, reply: Reply) -> U32 & Result<&1, &1, U32 & String, Unit>:
  (file, result(Unit, error_of(reply), Unit{}))

def write_file(job: U32, +file: U32, offset: U32, bytes: List<&2, U32>)
  -> IO(U32 & Result<&1, &1, U32 & String, Unit>):
  do IO<U32 & Result<&1, &1, U32 & String, Unit>>:
    reply : Reply <- linux(job, file, 0, offset, 0, bytes)
    return written(file, reply)

def refused(file: U32) -> IO(U32 & Result<&1, &1, U32 & String, Unit>):
  IO.pure(U32 & Result<&1, &1, U32 & String, Unit>, (file, failure(Unit, 22)))

def write_text(file: U32, text: String) -> IO(U32 & Result<&1, &1, U32 & String, Unit>):
  write_file(0, file, 0, utf8(text, []))

def write_bytes(file_in: U32, bytes_in: List<&2, U32>) -> IO(U32 & Result<&1, &1, U32 & String, Unit>):
  +file = file_in
  +bytes = bytes_in
  either(U32 & Result<&1, &1, U32 & String, Unit>, has(~is_wide, bytes), refused(file),
    write_file(0, file, 0, bytes))

def appends(+reply: Reply) -> Bool:
  Bool.and(U32.is_eq(error_of(reply), 0), Bool.not(U32.is_eq(U32.and(value_in(reply), 1024), 0)))

def write_at(file_in: U32, offset: U32, bytes_in: List<&2, U32>) -> IO(U32 & Result<&1, &1, U32 & String, Unit>):
  +file = file_in
  +bytes = bytes_in
  do IO<U32 & Result<&1, &1, U32 & String, Unit>>:
    reply : Reply <- linux(8, file, 0, 0, 0, [])
    either(U32 & Result<&1, &1, U32 & String, Unit>, Bool.or(has(~is_wide, bytes), appends(reply)),
      refused(file), write_file(6, file, offset, bytes))

# The size is the eight bytes from 48 on.
def size_in(+reply: Reply) -> Result<&1, &1, U32 & String, U32>:
  +bytes = received(reply)
  +error = Bool.pick(U32, U32.is_eq(error_of(reply), 0),
    Bool.pick(U32, U32.is_eq(word_at(bytes, 52n), 0), 0, 75), error_of(reply))
  result(U32, error, word_at(bytes, 48n))

def size(file_in: U32) -> IO(U32 & Result<&1, &1, U32 & String, U32>):
  +file = file_in
  do IO<U32 & Result<&1, &1, U32 & String, U32>>:
    reply : Reply <- linux(7, file, 0, 0, 0, [])
    return (file, size_in(reply))

def close(file: U32) -> IO(Unit):
  do IO<Unit>:
    reply : Reply <- linux(9, file, 0, 0, 0, [])
    return Unit{}

def ipv4_part(s: String, n: Maybe<&2, U32>) -> U32:
  match n:
    case None{}:
      256
    case Some{+v}:
      Bool.pick(U32, String.eq(s, U32.show(v)), v, 256)

def octet(+s: String) -> U32:
  ipv4_part(s, U32.read(s))

def address_parts(parts: List<&2, String>, +port: U32) -> List<&2, U32>:
  match parts:
    case [a, b, c, d]:
      [2, 0, U32.shrn(port, 8n), U32.and(port, 255), octet(a), octet(b), octet(c), octet(d), 0, 0, 0, 0, 0, 0, 0, 0]
    case _:
      [256]

def address(host: String, port: U32) -> List<&2, U32>:
  address_parts(String.split(host, '.'), port)

# Empty deadlines denote an untimed operation. Linux poll takes signed milliseconds.
def expires(ms: U32) -> IO(List<&2, U32>):
  do IO<List<&2, U32>>:
    stamp : List<&2, U32> <- clock(1)
    return deadline(ms, stamp)

def time_left(+end: List<&2, U32>, +stamp: List<&2, U32>) -> U32:
  +last = milliseconds(end)
  +now_ms = milliseconds(stamp)
  +last_ns = U32.mod(word_at(end, 8n), 1000000)
  +now_ns = U32.mod(word_at(stamp, 8n), 1000000)
  later = Bool.and(Nat.is_ge(last, now_ms), U32.is_gt(last_ns, now_ns))
  whole = Bool.and(Nat.is_gt(last, now_ms), U32.is_eq(last_ns, now_ns))
  extra = Bool.pick(Nat, Bool.or(later, whole), 1n, 0n)
  U32.from_nat(Nat.min(Nat.add(Nat.sub(last, now_ms), extra), U32.to_nat(2147483647)))

def wait_time(end: List<&2, U32>) -> IO(U32):
  match end:
    case Nil{}:
      IO.pure(U32, 4294967295)
    case Con{h, t}:
      do IO<U32>:
        stamp : List<&2, U32> <- clock(1)
        return time_left(h <> t, stamp)

def poll_ready(fuel: Nat, expired: U32, +fd: U32, +events: U32, +end: List<&2, U32>) -> IO(U32):
  match fuel:
    case 0n:
      IO.pure(U32, 5)
    case 1n+n:
      do IO<U32>:
        time : U32 <- wait_time(end)
        +ms : U32 = time
        either(U32, is_zero(ms), IO.pure(U32, expired), do IO<U32>:
          raw : Reply <- linux(23, ms, fd, events, 0, [])
          +r : Reply = raw
          again : Bool = Bool.or(U32.is_eq(error_of(r), 4), Bool.and(is_zero(error_of(r)), is_zero(value_in(r))))
          either(U32, again, poll_ready(n, 0, fd, events, end), IO.pure(U32, error_of(r))))

def wait_socket(fd: U32, events: U32, end: List<&2, U32>) -> IO(U32):
  # Only a parked operation gets a final attempt when its deadline expires.
  poll_ready(U32.to_nat(4294967295), 11, fd, events, end)

def socket_call(fuel: Nat, +job: U32, +fd: U32, +max: U32, +payload: List<&2, U32>, +end: List<&2, U32>) -> IO(Reply):
  match fuel:
    case 0n:
      IO.pure(Reply, Reply{5, 0, []})
    case 1n+n:
      do IO<Reply>:
        raw : Reply <- linux(job, fd, max, 0, 0, payload)
        +r : Reply = raw
        events : U32 = Bool.pick(U32, Bool.and(U32.is_ge(job, 19), U32.is_le(job, 21)), 4, 1)
        either(Reply, U32.is_eq(error_of(r), 11), do IO<Reply>:
          waited : U32 <- wait_socket(fd, events, end)
          +err : U32 = waited
          either(Reply, is_zero(err), socket_call(n, job, fd, max, payload, end), IO.pure(Reply, Reply{err, 0, []})), IO.pure(Reply, r))

def socket_io(job: U32, fd: U32, max: U32, payload: List<&2, U32>, end: List<&2, U32>) -> IO(Reply):
  socket_call(U32.to_nat(4294967295), job, fd, max, payload, end)

def connected(+fd: U32) -> IO(U32):
  do IO<U32>:
    ready : U32 <- wait_socket(fd, 4, [])
    +e : U32 = ready
    raw : Reply <- either(Reply, is_zero(e), linux(24, fd, 0, 0, 0, []), IO.pure(Reply, Reply{e, 0, []}))
    +r : Reply = raw
    return Bool.pick(U32, is_zero(error_of(r)), word_at(received(r), 0n), error_of(r))

def socket_result(+fd: U32, +error: U32) -> IO(Result<&1, &1, U32 & String, U32>):
  do IO<Result<&1, &1, U32 & String, U32>>:
    u : Unit <- either(Unit, is_zero(error), IO.pure(Unit, Unit{}), close(fd))
    return result(U32, error, fd)

def attach(+job: U32, +fd: U32, addr: List<&2, U32>) -> IO(Result<&1, &1, U32 & String, U32>):
  do IO<Result<&1, &1, U32 & String, U32>>:
    reuse : Reply <- either(Reply, U32.is_eq(job, 16), linux(18, fd, 0, 0, 0, [1, 0, 0, 0]), IO.pure(Reply, Reply{0, 0, []}))
    reply : Reply <- linux(Bool.pick(U32, U32.is_eq(job, 15), 15, 14), fd, 0, 0, 0, addr)
    +err : U32 = error_of(reply)
    status : U32 <- either(U32, Bool.and(U32.is_eq(job, 15), U32.is_eq(err, 115)), connected(fd), IO.pure(U32, err))
    +e : U32 = status
    last : Reply <- either(Reply, Bool.and(is_zero(e), U32.is_eq(job, 16)), linux(16, fd, 0, 0, 0, []), IO.pure(Reply, Reply{e, 0, []}))
    socket_result(fd, error_of(last))

def open_socket(+job: U32, addr: List<&2, U32>) -> IO(Result<&1, &1, U32 & String, U32>):
  do IO<Result<&1, &1, U32 & String, U32>>:
    raw : Reply <- linux(Bool.pick(U32, U32.is_eq(job, 14), 13, 12), 0, 0, 0, 0, [])
    +r : Reply = raw
    either(Result<&1, &1, U32 & String, U32>, is_zero(error_of(r)), attach(job, value_in(r), addr),
      IO.pure(Result<&1, &1, U32 & String, U32>, failure(U32, error_of(r))))

def socket_at(job: U32, +addr: List<&2, U32>) -> IO(Result<&1, &1, U32 & String, U32>):
  either(Result<&1, &1, U32 & String, U32>, has(~is_wide, addr),
    IO.pure(Result<&1, &1, U32 & String, U32>, failure(U32, 22)), open_socket(job, addr))

def connect(host: String, port: U32) -> IO(Result<&1, &1, U32 & String, U32>):
  socket_at(15, address(host, port))

def listen(host: String, port: U32) -> IO(Result<&1, &1, U32 & String, U32>):
  socket_at(16, address(host, port))

def udp_bind(host: String, port: U32) -> IO(Result<&1, &1, U32 & String, U32>):
  socket_at(14, address(host, port))

# Keep checking bytes after the size limit: EINVAL takes precedence over EMSGSIZE.
def datagram_error(bytes: List<&2, U32>, +size: U32, invalid: Bool) -> U32:
  match bytes:
    case Nil{}:
      Bool.pick(U32, invalid, 22, Bool.pick(U32, U32.is_gt(size, 65507), 90, 0))
    case Con{b, rest}:
      datagram_error(rest, U32.min((size + 1 : U32), 65508), Bool.or(invalid, is_wide(b)))

def datagram_sent(-A: Type, ok: Bool, +error: U32, data: A) -> Result<&1, &1, (U32 & String) & A, Unit>:
  match ok:
    case True{}:
      Done{Unit{}}
    case False{}:
      Fail{((error, message(messages(), error)), data)}

def send_datagram(-A: Type, +fd: U32, +addr: List<&2, U32>, +bytes: List<&2, U32>, data: A, end: List<&2, U32>)
  -> IO(U32 & Result<&1, &1, (U32 & String) & A, Unit>):
  +error = datagram_error(bytes, 0, has(~is_wide, addr))
  job = Bool.pick(U32, List.is_empty(&2, U32, bytes), 21, 20)
  do IO<U32 & Result<&1, &1, (U32 & String) & A, Unit>>:
    r : Reply <- either(Reply, is_zero(error), socket_io(job, fd, 0, List.append(&2, U32, addr, bytes), end),
      IO.pure(Reply, Reply{error, 0, []}))
    +e : U32 = error_of(r)
    return (fd, datagram_sent(A, is_zero(e), e, data))

def send_to_until(fd: U32, host: String, port: U32, data: String, end: List<&2, U32>) -> IO(U32 & Result<&1, &1, (U32 & String) & String, Unit>):
  +text = data
  send_datagram(String, fd, address(host, port), utf8(text, []), text, end)

def send_bytes_to_until(fd: U32, host: String, port: U32, data: List<&2, U32>, end: List<&2, U32>)
  -> IO(U32 & Result<&1, &1, (U32 & String) & List<&2, U32>, Unit>):
  +bytes = data
  send_datagram(List<&2, U32>, fd, address(host, port), bytes, bytes, end)

def datagram(-A: Type, read: List<&2, U32> -> A, error: U32, bytes: List<&2, U32>)
  -> Result<&1, &1, U32 & String, String & U32 & A>:
  match bytes:
    case _ <> _ <> hi <> lo <> a <> b <> c <> d <> rest:
      host = U32.show(a) ++ "." ++ U32.show(b) ++ "." ++ U32.show(c) ++ "." ++ U32.show(d)
      # The first eight bytes hold the peer. Skip the rest of sockaddr_storage.
      Done{(host, (U32.shln(hi, 8n) + lo : U32), read(List.drop(&2, U32, rest, 120n)))}
    case _:
      failure(String & U32 & A, error)

def recv_datagram(-A: Type, read: List<&2, U32> -> A, +fd: U32, +max: U32, end: List<&2, U32>)
  -> IO(U32 & Result<&1, &1, U32 & String, String & U32 & A>):
  do IO<U32 & Result<&1, &1, U32 & String, String & U32 & A>>:
    raw : Reply <- either(Reply, is_zero(max), IO.pure(Reply, Reply{22, 0, []}), socket_io(22, fd, U32.min(max, 65507), [], end))
    +r : Reply = raw
    return (fd, datagram(A, read, error_of(r), received(r)))

def recv_from_until(fd: U32, max: U32, end: List<&2, U32>) -> IO(U32 & Result<&1, &1, U32 & String, String & U32 & String>):
  recv_datagram(String, to_text, fd, max, end)

def recv_bytes_from_until(fd: U32, max: U32, end: List<&2, U32>) -> IO(U32 & Result<&1, &1, U32 & String, String & U32 & List<&2, U32>>):
  recv_datagram(List<&2, U32>, bytes => bytes, fd, max, end)

def accept_until(fd_in: U32, end: List<&2, U32>) -> IO(U32 & Result<&1, &1, U32 & String, U32>):
  +fd = fd_in
  do IO<U32 & Result<&1, &1, U32 & String, U32>>:
    reply : Reply <- socket_io(17, fd, 0, [], end)
    +r : Reply = reply
    return (fd, result(U32, error_of(r), value_in(r)))

def recv_raw(+fd: U32, +max: U32, end: List<&2, U32>) -> IO(Reply):
  either(Reply, is_zero(max), IO.pure(Reply, Reply{22, 0, []}), socket_io(4, fd, U32.min(65536, max), [], end))

def recv_bytes_until(fd_in: U32, max: U32, end: List<&2, U32>) -> IO(U32 & Result<&1, &1, U32 & String, Maybe<&1, List<&2, U32>>>):
  +fd = fd_in
  do IO<U32 & Result<&1, &1, U32 & String, Maybe<&1, List<&2, U32>>>>:
    raw : Reply <- recv_raw(fd, max, end)
    +r : Reply = raw
    return (fd, result(Maybe<&1, List<&2, U32>>, error_of(r),
      Bool.pick(Maybe<&1, List<&2, U32>>, is_zero(value_in(r)), None{}, Some{received(r)})))

def recv_until(fd_in: U32, max: U32, end: List<&2, U32>) -> IO(U32 & Result<&1, &1, U32 & String, Maybe<&1, String>>):
  +fd = fd_in
  do IO<U32 & Result<&1, &1, U32 & String, Maybe<&1, String>>>:
    raw : Reply <- recv_raw(fd, max, end)
    +r : Reply = raw
    return (fd, result(Maybe<&1, String>, error_of(r),
      Bool.pick(Maybe<&1, String>, is_zero(value_in(r)), None{}, Some{to_text(received(r))})))

def unsent(fd: U32, +err: U32, rest: List<&2, U32>) -> IO(U32 & Result<&1, &1, (U32 & String) & List<&2, U32>, Unit>):
  IO.pure(U32 & Result<&1, &1, (U32 & String) & List<&2, U32>, Unit>, (fd, Fail{((err, message(messages(), err)), rest)}))

def send_loop(fuel: Nat, +fd: U32, bytes: List<&2, U32>, +end: List<&2, U32>) -> IO(U32 & Result<&1, &1, (U32 & String) & List<&2, U32>, Unit>):
  match fuel bytes:
    case _ Nil{}:
      IO.pure(U32 & Result<&1, &1, (U32 & String) & List<&2, U32>, Unit>, (fd, Done{Unit{}}))
    case 0n Con{b, rest}:
      unsent(fd, 5, b <> rest)
    case 1n+n Con{+b, +rest}:
      do IO<U32 & Result<&1, &1, (U32 & String) & List<&2, U32>, Unit>>:
        raw : Reply <- socket_io(19, fd, 0, b <> List.take(&2, U32, rest, 65535n), end)
        +r : Reply = raw
        either(U32 & Result<&1, &1, (U32 & String) & List<&2, U32>, Unit>, is_zero(value_in(r)),
          unsent(fd, Bool.pick(U32, is_zero(error_of(r)), 5, error_of(r)), b <> rest),
          send_loop(n, fd, List.drop(&2, U32, b <> rest, U32.to_nat(value_in(r))), end))

def send_bytes_until(fd_in: U32, bytes_in: List<&2, U32>, end: List<&2, U32>) -> IO(U32 & Result<&1, &1, (U32 & String) & List<&2, U32>, Unit>):
  +fd = fd_in
  +bytes = bytes_in
  either(U32 & Result<&1, &1, (U32 & String) & List<&2, U32>, Unit>, has(~is_wide, bytes),
    unsent(fd, 22, bytes), send_loop(List.length(&2, U32, bytes), fd, bytes, end))

def send_until(fd: U32, data: String, end: List<&2, U32>) -> IO(U32 & Result<&1, &1, (U32 & String) & List<&2, U32>, Unit>):
  +bytes = utf8(data, [])
  send_loop(List.length(&2, U32, bytes), fd, bytes, end)

def poll_read(-A: Type, pair: U32 & Result<&1, &1, U32 & String, A>)
  -> U32 & Poll<&1, &1, Result<&1, &1, U32 & String, A>, Unit>:
  match pair:
    case (fd, Fail{(11, msg)}):
      (fd, Wait{Unit{}})
    case (fd, Fail{(err, msg)}):
      (fd, Ready{Fail{(err, msg)}})
    case (fd, Done{a}):
      (fd, Ready{Done{a}})

def poll_send(-A: Type, pair: U32 & Result<&1, &1, (U32 & String) & A, Unit>)
  -> U32 & Poll<&1, &1, Result<&1, &1, (U32 & String) & A, Unit>, A>:
  match pair:
    case (fd, Fail{((11, msg), rest)}):
      (fd, Wait{rest})
    case (fd, Fail{((err, msg), rest)}):
      (fd, Ready{Fail{((err, msg), rest)}})
    case (fd, Done{v}):
      (fd, Ready{Done{v}})

def accept(fd: U32) -> IO(U32 & Result<&1, &1, U32 & String, U32>):
  accept_until(fd, [])

def try_accept(fd: U32, ms: U32) -> IO(U32 & Poll<&1, &1, Result<&1, &1, U32 & String, U32>, Unit>):
  do IO<U32 & Poll<&1, &1, Result<&1, &1, U32 & String, U32>, Unit>>:
    end : List<&2, U32> <- expires(ms)
    pair : U32 & Result<&1, &1, U32 & String, U32> <- accept_until(fd, end)
    return poll_read(U32, pair)

def recv(fd: U32, max: U32) -> IO(U32 & Result<&1, &1, U32 & String, Maybe<&1, String>>):
  recv_until(fd, max, [])

def try_recv(fd: U32, max: U32, ms: U32) -> IO(U32 & Poll<&1, &1, Result<&1, &1, U32 & String, Maybe<&1, String>>, Unit>):
  do IO<U32 & Poll<&1, &1, Result<&1, &1, U32 & String, Maybe<&1, String>>, Unit>>:
    end : List<&2, U32> <- expires(ms)
    pair : U32 & Result<&1, &1, U32 & String, Maybe<&1, String>> <- recv_until(fd, max, end)
    return poll_read(Maybe<&1, String>, pair)

def recv_bytes(fd: U32, max: U32) -> IO(U32 & Result<&1, &1, U32 & String, Maybe<&1, List<&2, U32>>>):
  recv_bytes_until(fd, max, [])

def try_recv_bytes(fd: U32, max: U32, ms: U32) -> IO(U32 & Poll<&1, &1, Result<&1, &1, U32 & String, Maybe<&1, List<&2, U32>>>, Unit>):
  do IO<U32 & Poll<&1, &1, Result<&1, &1, U32 & String, Maybe<&1, List<&2, U32>>>, Unit>>:
    end : List<&2, U32> <- expires(ms)
    pair : U32 & Result<&1, &1, U32 & String, Maybe<&1, List<&2, U32>>> <- recv_bytes_until(fd, max, end)
    return poll_read(Maybe<&1, List<&2, U32>>, pair)

def send(fd: U32, data: String) -> IO(U32 & Result<&1, &1, (U32 & String) & List<&2, U32>, Unit>):
  send_until(fd, data, [])

def try_send(fd: U32, data: String, ms: U32) -> IO(U32 & Poll<&1, &1, Result<&1, &1, (U32 & String) & List<&2, U32>, Unit>, List<&2, U32>>):
  do IO<U32 & Poll<&1, &1, Result<&1, &1, (U32 & String) & List<&2, U32>, Unit>, List<&2, U32>>>:
    end : List<&2, U32> <- expires(ms)
    pair : U32 & Result<&1, &1, (U32 & String) & List<&2, U32>, Unit> <- send_until(fd, data, end)
    return poll_send(List<&2, U32>, pair)

def send_bytes(fd: U32, data: List<&2, U32>) -> IO(U32 & Result<&1, &1, (U32 & String) & List<&2, U32>, Unit>):
  send_bytes_until(fd, data, [])

def try_send_bytes(fd: U32, data: List<&2, U32>, ms: U32) -> IO(U32 & Poll<&1, &1, Result<&1, &1, (U32 & String) & List<&2, U32>, Unit>, List<&2, U32>>):
  do IO<U32 & Poll<&1, &1, Result<&1, &1, (U32 & String) & List<&2, U32>, Unit>, List<&2, U32>>>:
    end : List<&2, U32> <- expires(ms)
    pair : U32 & Result<&1, &1, (U32 & String) & List<&2, U32>, Unit> <- send_bytes_until(fd, data, end)
    return poll_send(List<&2, U32>, pair)

def send_to(fd: U32, host: String, port: U32, data: String) -> IO(U32 & Result<&1, &1, (U32 & String) & String, Unit>):
  send_to_until(fd, host, port, data, [])

def try_send_to(fd: U32, host: String, port: U32, data: String, ms: U32) -> IO(U32 & Poll<&1, &1, Result<&1, &1, (U32 & String) & String, Unit>, String>):
  do IO<U32 & Poll<&1, &1, Result<&1, &1, (U32 & String) & String, Unit>, String>>:
    end : List<&2, U32> <- expires(ms)
    pair : U32 & Result<&1, &1, (U32 & String) & String, Unit> <- send_to_until(fd, host, port, data, end)
    return poll_send(String, pair)

def send_bytes_to(fd: U32, host: String, port: U32, data: List<&2, U32>) -> IO(U32 & Result<&1, &1, (U32 & String) & List<&2, U32>, Unit>):
  send_bytes_to_until(fd, host, port, data, [])

def try_send_bytes_to(fd: U32, host: String, port: U32, data: List<&2, U32>, ms: U32) -> IO(U32 & Poll<&1, &1, Result<&1, &1, (U32 & String) & List<&2, U32>, Unit>, List<&2, U32>>):
  do IO<U32 & Poll<&1, &1, Result<&1, &1, (U32 & String) & List<&2, U32>, Unit>, List<&2, U32>>>:
    end : List<&2, U32> <- expires(ms)
    pair : U32 & Result<&1, &1, (U32 & String) & List<&2, U32>, Unit> <- send_bytes_to_until(fd, host, port, data, end)
    return poll_send(List<&2, U32>, pair)

def recv_from(fd: U32, max: U32) -> IO(U32 & Result<&1, &1, U32 & String, String & U32 & String>):
  recv_from_until(fd, max, [])

def try_recv_from(fd: U32, max: U32, ms: U32) -> IO(U32 & Poll<&1, &1, Result<&1, &1, U32 & String, String & U32 & String>, Unit>):
  do IO<U32 & Poll<&1, &1, Result<&1, &1, U32 & String, String & U32 & String>, Unit>>:
    end : List<&2, U32> <- expires(ms)
    pair : U32 & Result<&1, &1, U32 & String, String & U32 & String> <- recv_from_until(fd, max, end)
    return poll_read(String & U32 & String, pair)

def recv_bytes_from(fd: U32, max: U32) -> IO(U32 & Result<&1, &1, U32 & String, String & U32 & List<&2, U32>>):
  recv_bytes_from_until(fd, max, [])

def try_recv_bytes_from(fd: U32, max: U32, ms: U32) -> IO(U32 & Poll<&1, &1, Result<&1, &1, U32 & String, String & U32 & List<&2, U32>>, Unit>):
  do IO<U32 & Poll<&1, &1, Result<&1, &1, U32 & String, String & U32 & List<&2, U32>>, Unit>>:
    end : List<&2, U32> <- expires(ms)
    pair : U32 & Result<&1, &1, U32 & String, String & U32 & List<&2, U32>> <- recv_bytes_from_until(fd, max, end)
    return poll_read(String & U32 & List<&2, U32>, pair)

def main() -> IO(Unit):
  do IO<Unit>:
    a : List<&1, String> <- args()
    b : List<&1, List<&2, U32>> <- args_bytes()
    c : Result<&1, &1, U32 & String, String> <- get_env("A")
    d : Nat <- now()
    e : U32 & U32 & U32 <- monotonic()
    g : U32 & U32 & U32 <- wall()
    u0 : Unit <- print("")
    u1 : Unit <- write("")
    u2 : Unit <- print_err("")
    h : Result<&1, &1, U32 & String, U32> <- open("", "")
    i : U32 & Result<&1, &1, U32 & String, List<&2, U32>> <- read_bytes(0, 0)
    j : U32 & Result<&1, &1, U32 & String, List<&2, U32>> <- read_at(0, 0, 0)
    k : U32 & Result<&1, &1, U32 & String, String> <- read(0, 0)
    l : U32 & Result<&1, &1, U32 & String, String> <- read_line(0, 0)
    m : U32 & Result<&1, &1, U32 & String, Unit> <- write_text(0, "")
    n : U32 & Result<&1, &1, U32 & String, Unit> <- write_bytes(0, refusal())
    o : U32 & Result<&1, &1, U32 & String, Unit> <- write_at(0, 0, [])
    p : U32 & Result<&1, &1, U32 & String, U32> <- size(0)
    q : Unit <- close(0)
    return Unit{}
