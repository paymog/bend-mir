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

def short_write() -> List<&2, U32>:
  utf8("bend: a short write on a standard stream", line())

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

# An empty write spends one scheduler turn without a syscall.
def thread_count() -> IO(U32):
  do IO<U32>:
    reply : Reply <- linux(0, 1, 0, 0, 0, [])
    return 1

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

def lost() -> IO(Unit):
  do IO<Unit>:
    reply : Reply <- linux(0, 2, 0, 0, 0, short_write())
    IO.exit(1)

def put(file: U32, bytes: List<&2, U32>) -> IO(Unit):
  do IO<Unit>:
    reply : Reply <- linux(0, file, 0, 0, 0, bytes)
    either(Unit, U32.is_eq(error_of(reply), 0), IO.pure(Unit, Unit{}), lost())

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

type DriverWaitState is Type:
  Waiting{expired: U32, fd: U32, events: U32, end: List<&2, U32>}

def poll_step(state: DriverWaitState, repeat: DriverWaitState -> IO(U32)) -> IO(U32):
  match state:
    case Waiting{expired, +fd, +events, +end}:
      do IO<U32>:
        time : U32 <- wait_time(end)
        +ms : U32 = time
        either(U32, is_zero(ms), IO.pure(U32, expired), do IO<U32>:
          raw : Reply <- linux(23, ms, fd, events, 0, [])
          +r : Reply = raw
          again : Bool = Bool.or(U32.is_eq(error_of(r), 4), Bool.and(is_zero(error_of(r)), is_zero(value_in(r))))
          either(U32, again, repeat(Waiting{0, fd, events, end}), IO.pure(U32, error_of(r))))

def poll_ready(state: DriverWaitState) -> IO(U32):
  import "./linux.c"
  import "./linux.js"

def wait_socket(fd: U32, events: U32, end: List<&2, U32>) -> IO(U32):
  # Only a parked operation gets a final attempt when its deadline expires.
  poll_ready(Waiting{11, fd, events, end})

type DriverSocketState is Type:
  Transfer{job: U32, fd: U32, max: U32, payload: List<&2, U32>, end: List<&2, U32>}

def socket_step(state: DriverSocketState, repeat: DriverSocketState -> IO(Reply)) -> IO(Reply):
  match state:
    case Transfer{+job, +fd, +max, +payload, +end}:
      do IO<Reply>:
        raw : Reply <- linux(job, fd, max, 0, 0, payload)
        +r : Reply = raw
        events : U32 = Bool.pick(U32, Bool.and(U32.is_ge(job, 19), U32.is_le(job, 21)), 4, 1)
        either(Reply, U32.is_eq(error_of(r), 11), do IO<Reply>:
          waited : U32 <- wait_socket(fd, events, end)
          +err : U32 = waited
          either(Reply, is_zero(err), repeat(Transfer{job, fd, max, payload, end}), IO.pure(Reply, Reply{err, 0, []})), IO.pure(Reply, r))

def socket_call(state: DriverSocketState) -> IO(Reply):
  import "./linux.c"
  import "./linux.js"

def socket_io(job: U32, fd: U32, max: U32, payload: List<&2, U32>, end: List<&2, U32>) -> IO(Reply):
  socket_call(Transfer{job, fd, max, payload, end})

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

type DriverResume is Type:
  ResumeTask{next: Reply -> IO(Unit)}

def resume_task(next: DriverResume, r: Reply) -> IO(Unit):
  match next:
    case ResumeTask{k}:
      k(r)

def channel(-A: Type) -> Data:
  Nat

type DriverPayload is Type:
  Payload{value: Unit}

def mail_put(id: Nat, v: DriverPayload) -> IO(Maybe<&1, DriverPayload>):
  import "./linux.c"
  import "./linux.js"

def mail_get(id: Nat) -> IO(Maybe<&1, DriverPayload>):
  import "./linux.c"
  import "./linux.js"

def unpack_sent(-A: Type, reply: Maybe<&1, DriverPayload>, unpack: DriverPayload -> IO(A)) -> IO(Result<&1, &1, A, Unit>):
  match reply:
    case None{}:
      IO.pure(Result<&1, &1, A, Unit>, Done{Unit{}})
    case Some{packet}:
      do IO<Result<&1, &1, A, Unit>>:
        item : A <- unpack(packet)
        return Fail{item}

def mail_send(-A: Type, pack: A -> DriverPayload, unpack: DriverPayload -> IO(A), id: Nat, item: A) -> IO(Result<&1, &1, A, Unit>):
  do IO<Result<&1, &1, A, Unit>>:
    reply : Maybe<&1, DriverPayload> <- mail_put(id, pack(item))
    unpack_sent(A, reply, unpack)

def unpack_recv(-A: Type, reply: Maybe<&1, DriverPayload>, unpack: DriverPayload -> IO(A)) -> IO(Maybe<&1, A>):
  match reply:
    case None{}:
      IO.pure(Maybe<&1, A>, None{})
    case Some{packet}:
      do IO<Maybe<&1, A>>:
        item : A <- unpack(packet)
        return Some{item}

def mail_recv(-A: Type, unpack: DriverPayload -> IO(A), id: Nat) -> IO(Maybe<&1, A>):
  do IO<Maybe<&1, A>>:
    reply : Maybe<&1, DriverPayload> <- mail_get(id)
    unpack_recv(A, reply, unpack)

type DriverAnswer is Type:
  Answered{late: Bool, result: Maybe<&1, DriverPayload>}

type DriverWake is Type:
  Wake{k: DriverAnswer -> IO(Unit)}

type DriverWaiter is Type:
  Immediate{k: DriverAnswer -> IO(Unit)}
  Pending{id: Nat, end: List<&2, U32>, next: DriverWake}

def mail_timed(id: Nat, item: Maybe<&1, DriverPayload>, ms: U32) -> IO(DriverAnswer):
  import "./linux.c"
  import "./linux.js"

def sent_status(-A: Type, late: Bool, value: A) -> IO(Poll<&1, &1, Result<&1, &1, A, Unit>, A>):
  match late:
    case True{}: IO.pure(Poll<&1, &1, Result<&1, &1, A, Unit>, A>, Wait{value})
    case False{}: IO.pure(Poll<&1, &1, Result<&1, &1, A, Unit>, A>, Ready{Fail{value}})

def sent_poll(-A: Type, reply: DriverAnswer, unpack: DriverPayload -> IO(A)) -> IO(Poll<&1, &1, Result<&1, &1, A, Unit>, A>):
  match reply:
    case Answered{late, None{}}:
      IO.pure(Poll<&1, &1, Result<&1, &1, A, Unit>, A>, Ready{Done{Unit{}}})
    case Answered{late, Some{packet}}:
      do IO<Poll<&1, &1, Result<&1, &1, A, Unit>, A>>:
        value : A <- unpack(packet)
        sent_status(A, late, value)

def mail_try_send(-A: Type, pack: A -> DriverPayload, unpack: DriverPayload -> IO(A), id: Nat, item: A, ms: U32) -> IO(Poll<&1, &1, Result<&1, &1, A, Unit>, A>):
  do IO<Poll<&1, &1, Result<&1, &1, A, Unit>, A>>:
    reply : DriverAnswer <- mail_timed(id, Some{pack(item)}, ms)
    sent_poll(A, reply, unpack)

def recv_poll(-A: Type, reply: DriverAnswer, unpack: DriverPayload -> IO(A)) -> IO(Poll<&1, &1, Maybe<&1, A>, Unit>):
  match reply:
    case Answered{True{}, rest}:
      IO.pure(Poll<&1, &1, Maybe<&1, A>, Unit>, Wait{Unit{}})
    case Answered{False{}, rest}:
      do IO<Poll<&1, &1, Maybe<&1, A>, Unit>>:
        got : Maybe<&1, A> <- unpack_recv(A, rest, unpack)
        return Ready{got}

def mail_try_recv(-A: Type, unpack: DriverPayload -> IO(A), id: Nat, ms: U32) -> IO(Poll<&1, &1, Maybe<&1, A>, Unit>):
  do IO<Poll<&1, &1, Maybe<&1, A>, Unit>>:
    reply : DriverAnswer <- mail_timed(id, None{}, ms)
    recv_poll(A, reply, unpack)

def untimed(next: Maybe<&1, DriverPayload> -> IO(Unit), reply: DriverAnswer) -> IO(Unit):
  match reply:
    case Answered{late, result}: next(result)

type DriverMail is Type:
  Timed{id: Nat, item: Maybe<&1, DriverPayload>, ms: U32, next: DriverAnswer -> IO(Unit)}
  Allocate{room: U32, answer: Nat -> IO(Unit)}
  Deliver{id: Nat, value: DriverPayload, sent: Maybe<&1, DriverPayload> -> IO(Unit)}
  Receive{id: Nat, got: Maybe<&1, DriverPayload> -> IO(Unit)}
  Shut{id: Nat, closed: IO(Unit)}

type DriverSend is Type:
  Sender{item: DriverPayload, sent: DriverWaiter}

type DriverRow is Type:
  Buffered{free: U32, data: List<&1, DriverPayload>, senders: List<&1, DriverSend>}
  Listening{room: U32, receivers: List<&1, DriverWaiter>}
  ClosedRow{data: List<&1, DriverPayload>}

type DriverMailboxes is Type:
  Boxes{count: Nat, rows: List<&1, DriverRow>, waiting: Nat}

type DriverAction is Type:
  Alarm{id: Nat, end: List<&2, U32>}
  Mailing{mail: DriverMail}
  Finished{}
  Exiting{status: U32}
  Failed{status: U32, msg: String}
  Forked{child: IO(Unit), parent: IO(Unit)}
  Requesting{job: U32, a: U32, b: U32, c: U32, d: U32, data: List<&2, U32>, next: DriverResume}

def action(op: IO.OP<Unit>) -> DriverAction:
  match op:
    case Emit{x}:
      Finished{}
    case Exit{code}:
      Exiting{code}
    case Halt{code, msg}:
      Failed{code, msg}

def view(task: IO(Unit)) -> DriverAction:
  action(task(Unit, u => Emit{u}))

type DriverTask is Type:
  RunTask{work: IO(Unit)}
  Timer{id: Nat, end: List<&2, U32>}
  Polled{end: List<&2, U32>, reply: Reply, next: DriverResume}
  Parked{end: List<&2, U32>, next: DriverResume}

def observe(task: DriverTask) -> DriverAction:
  match task:
    case RunTask{work}:
      view(work)
    case Timer{id, end}:
      Alarm{id, end}
    case Polled{end, reply, next}:
      view(resume_task(next, reply))
    case Parked{end, next}:
      Requesting{11, 0, 0, 0, 0, end, next}

type DriverQueue is Type:
  DriverQueue{front: List<&1, DriverTask>, back: List<&1, DriverTask>}

def enqueue(q: DriverQueue, task: DriverTask) -> DriverQueue:
  match q:
    case DriverQueue{front, back}:
      DriverQueue{front, task <> back}

def take_task(front: List<&1, DriverTask>) -> Maybe<&1, DriverTask & DriverQueue>:
  match front:
    case Nil{}:
      None{}
    case Con{task, more}:
      Some{(task, DriverQueue{more, []})}

def next_task(q: DriverQueue) -> Maybe<&1, DriverTask & DriverQueue>:
  match q:
    case DriverQueue{Nil{}, back}:
      take_task(List.reverse(&1, DriverTask, back))
    case DriverQueue{Con{task, more}, back}:
      Some{(task, DriverQueue{more, back})}

def continue_task(slice: Nat, q: DriverQueue, task: IO(Unit)) -> Nat & DriverQueue:
  match slice q:
    case 0n DriverQueue{front, back}:
      (63n, DriverQueue{front, RunTask{task} <> back})
    case 1n+n DriverQueue{front, back}:
      (n, DriverQueue{RunTask{task} <> front, back})

def box_queue(q: DriverQueue, work: IO(Unit)) -> DriverQueue:
  enqueue(q, RunTask{work})

def same_alarm(a: Nat, b: Nat, +x: List<&2, U32>, +y: List<&2, U32>) -> Bool:
  Bool.and(Nat.is_eq(a, b), Bool.and(is_zero(time_left(x, y)), is_zero(time_left(y, x))))

type DriverCut is Type:
  Cut{removed: Bool, rest: List<&1, DriverTask>}

def retain(task: DriverTask, cut: DriverCut) -> DriverCut:
  match cut:
    case Cut{removed, rest}:
      Cut{removed, task <> rest}

def cut_timer(hit: Bool, task: DriverTask, cut: DriverCut) -> DriverCut:
  match hit cut:
    case True{} Cut{False{}, rest}: Cut{True{}, rest}
    case _ Cut{removed, rest}: Cut{removed, task <> rest}

# The front is in FIFO order. The back is reversed, so its last match is the oldest.
def cancel_timer(tasks: List<&1, DriverTask>, done: Bool, +front: Bool, +id: Nat, +end: List<&2, U32>) -> DriverCut:
  match tasks done:
    case rest True{}: Cut{False{}, rest}
    case Nil{} False{}: Cut{False{}, []}
    case Con{Timer{+other, +stamp}, tail} False{}:
      +hit = same_alarm(id, other, end, stamp)
      cut_timer(hit, Timer{other, stamp}, cancel_timer(tail, Bool.and(front, hit), front, id, end))
    case Con{task, tail} False{}:
      retain(task, cancel_timer(tail, False{}, front, id, end))

def cut_back(front: List<&1, DriverTask>, cut: DriverCut) -> DriverQueue:
  match cut:
    case Cut{removed, back}: DriverQueue{front, back}

def cut_front(cut: DriverCut, back: List<&1, DriverTask>, id: Nat, end: List<&2, U32>) -> DriverQueue:
  match cut:
    case Cut{True{}, front}: DriverQueue{front, back}
    case Cut{False{}, front}: cut_back(front, cancel_timer(back, False{}, False{}, id, end))

def cancel(q: DriverQueue, +id: Nat, end: List<&2, U32>) -> DriverQueue:
  match q end:
    case DriverQueue{front, back} Nil{}:
      DriverQueue{front, back}
    case DriverQueue{front, back} Con{+h, +t}:
      cut_front(cancel_timer(front, False{}, True{}, id, h <> t), back, id, h <> t)

def wake(q: DriverQueue, waiter: DriverWaiter, result: Maybe<&1, DriverPayload>) -> DriverQueue:
  match waiter:
    case Pending{id, end, Wake{k}}:
      box_queue(cancel(q, id, end), k(Answered{False{}, result}))

    case Immediate{k}: box_queue(q, k(Answered{False{}, result}))

def answer_mail(waiter: DriverWaiter, result: Maybe<&1, DriverPayload>) -> IO(Unit):
  match waiter:
    case Pending{id, end, Wake{k}}:
      k(Answered{False{}, result})
    case Immediate{k}: k(Answered{False{}, result})

def wake_senders(senders: List<&1, DriverSend>, waiting: Nat, q: DriverQueue) -> Nat & DriverQueue:
  match senders:
    case Nil{}:
      (waiting, q)
    case Con{Sender{item, sent}, tail}:
      wake_senders(tail, Nat.sub(waiting, 1n), wake(q, sent, Some{item}))

def wake_receivers(receivers: List<&1, DriverWaiter>, waiting: Nat, q: DriverQueue) -> Nat & DriverQueue:
  match receivers:
    case Nil{}:
      (waiting, q)
    case Con{got, tail}:
      wake_receivers(tail, Nat.sub(waiting, 1n), wake(q, got, None{}))

type DriverChange is Type:
  Changed{row: DriverRow, waits: Nat, slice: Nat, tasks: DriverQueue}

def resume_mail(row: DriverRow, waits: Nat, scheduled: Nat & DriverQueue) -> DriverChange:
  (slice, q) = scheduled
  Changed{row, waits, slice, q}

def shut_row(data: List<&1, DriverPayload>, woken: Nat & DriverQueue, slice: Nat, closed: IO(Unit)) -> DriverChange:
  (waiting, q) = woken
  resume_mail(ClosedRow{data}, waiting, continue_task(slice, q, closed))

def wait_queue(q: DriverQueue, id: Nat, end: List<&2, U32>) -> DriverQueue:
  match end:
    case Nil{}: q
    case Con{h, t}: enqueue(q, Timer{id, h <> t})

def block_sender(waiter: DriverWaiter, free: U32, data: List<&1, DriverPayload>, pending: List<&1, DriverSend>, item: DriverPayload, waiting: Nat, slice: Nat, q: DriverQueue) -> DriverChange:
  match waiter:
    case Pending{+id, +end, k}:
      more = List.append(&1, DriverSend, pending, [Sender{item, Pending{id, end, k}}])
      Changed{Buffered{free, data, more}, 1n+waiting, 63n, wait_queue(q, id, end)}
    case Immediate{k}:
      resume_mail(Buffered{free, data, pending}, waiting, continue_task(slice, q, k(Answered{True{}, Some{item}})))

def block_receiver(waiter: DriverWaiter, room: U32, pending: List<&1, DriverWaiter>, waiting: Nat, slice: Nat, q: DriverQueue) -> DriverChange:
  match waiter:
    case Pending{+id, +end, k}:
      more = List.append(&1, DriverWaiter, pending, [Pending{id, end, k}])
      Changed{Listening{room, more}, 1n+waiting, 63n, wait_queue(q, id, end)}
    case Immediate{k}:
      resume_mail(Listening{room, pending}, waiting, continue_task(slice, q, k(Answered{True{}, None{}})))

def deliver_buffer(full: Bool, free: U32, data: List<&1, DriverPayload>, pending: List<&1, DriverSend>, item: DriverPayload, sent: DriverWaiter, waiting: Nat, slice: Nat, q: DriverQueue) -> DriverChange:
  match full:
    case True{}:
      block_sender(sent, free, data, pending, item, waiting, slice, q)
    case False{}:
      more = List.append(&1, DriverPayload, data, [item])
      resume_mail(Buffered{(free - 1 : U32), more, pending}, waiting, continue_task(slice, q, answer_mail(sent, None{})))

def listen_row(room: U32, receivers: List<&1, DriverWaiter>) -> DriverRow:
  match receivers:
    case Nil{}:
      Buffered{room, [], []}
    case Con{r, rs}:
      Listening{room, r <> rs}

def deliver_row(row: DriverRow, item: DriverPayload, sent: DriverWaiter, waiting: Nat, slice: Nat, q: DriverQueue) -> DriverChange:
  match row:
    case Buffered{+free, data, senders}:
      deliver_buffer(is_zero(free), free, data, senders, item, sent, waiting, slice, q)
    case Listening{room, Con{got, rest}}:
      tasks = wake(q, got, Some{item})
      resume_mail(listen_row(room, rest), Nat.sub(waiting, 1n), continue_task(slice, tasks, answer_mail(sent, None{})))
    case Listening{+room, Nil{}}:
      deliver_buffer(is_zero(room), room, [], [], item, sent, waiting, slice, q)
    case ClosedRow{data}:
      resume_mail(ClosedRow{data}, waiting, continue_task(slice, q, answer_mail(sent, Some{item})))

def recv_row(row: DriverRow, got: DriverWaiter, waiting: Nat, slice: Nat, q: DriverQueue) -> DriverChange:
  match row:
    case Buffered{room, Nil{}, Nil{}}:
      block_receiver(got, room, [], waiting, slice, q)
    case Buffered{room, Nil{}, Con{Sender{item, sent}, more}}:
      tasks = wake(q, sent, None{})
      resume_mail(Buffered{room, [], more}, Nat.sub(waiting, 1n), continue_task(slice, tasks, answer_mail(got, Some{item})))
    case Buffered{free, Con{head, tail}, Nil{}}:
      resume_mail(Buffered{(free + 1 : U32), tail, []}, waiting, continue_task(slice, q, answer_mail(got, Some{head})))
    case Buffered{free, Con{head, tail}, Con{Sender{item, sent}, more}}:
      tasks = wake(q, sent, None{})
      data = List.append(&1, DriverPayload, tail, [item])
      resume_mail(Buffered{free, data, more}, Nat.sub(waiting, 1n), continue_task(slice, tasks, answer_mail(got, Some{head})))
    case Listening{room, pending}:
      block_receiver(got, room, pending, waiting, slice, q)
    case ClosedRow{Nil{}}:
      resume_mail(ClosedRow{[]}, waiting, continue_task(slice, q, answer_mail(got, None{})))
    case ClosedRow{Con{item, tail}}:
      resume_mail(ClosedRow{tail}, waiting, continue_task(slice, q, answer_mail(got, Some{item})))

def close_row(row: DriverRow, closed: IO(Unit), waiting: Nat, slice: Nat, q: DriverQueue) -> DriverChange:
  match row:
    case Buffered{free, data, senders}:
      shut_row(data, wake_senders(senders, waiting, q), slice, closed)
    case Listening{room, pending}:
      shut_row([], wake_receivers(pending, waiting, q), slice, closed)
    case ClosedRow{data}:
      shut_row(data, (waiting, q), slice, closed)

def run_call(slice: Nat, q: DriverQueue, job: U32, a: U32, b: U32, c: U32, d: U32, data: List<&2, U32>, next: DriverResume) -> IO(Nat & DriverQueue):
  do IO<Nat & DriverQueue>:
    r : Reply <- linux(job, a, b, c, d, data)
    return continue_task(slice, q, resume_task(next, r))

type DriverIdle is Type:
  Idle{end: List<&2, U32>, tasks: List<&1, DriverTask>}

def restore_task(t: DriverTask, state: DriverIdle) -> DriverIdle:
  match state:
    case Idle{end, tasks}:
      Idle{end, t <> tasks}

def idle_until(tasks: List<&1, DriverTask>, +limit: List<&2, U32>) -> DriverIdle:
  match tasks:
    case Nil{}:
      Idle{limit, []}
    case Con{RunTask{work}, tail}:
      Idle{[], RunTask{work} <> tail}
    case Con{Parked{+end, next}, tail}:
      first = Bool.pick(List<&2, U32>, is_zero(time_left(end, limit)), end, limit)
      restore_task(Parked{end, next}, idle_until(tail, first))
    case Con{Timer{id, +end}, tail}:
      first = Bool.pick(List<&2, U32>, is_zero(time_left(end, limit)), end, limit)
      restore_task(Timer{id, end}, idle_until(tail, first))
    case Con{Polled{+end, reply, next}, tail}:
      first = Bool.pick(List<&2, U32>, is_zero(time_left(end, limit)), end, limit)
      restore_task(Polled{end, reply, next}, idle_until(tail, first))

def idle_back(front: List<&1, DriverTask>, state: DriverIdle, task: DriverTask) -> IO(Nat & DriverQueue):
  match state:
    case Idle{Nil{}, back}:
      IO.pure(Nat & DriverQueue, (63n, DriverQueue{front, task <> back}))
    case Idle{Con{h, t}, back}:
      do IO<Nat & DriverQueue>:
        r : Reply <- linux(11, 0, 0, 0, 0, h <> t)
        return (63n, DriverQueue{front, task <> back})

def idle_front(state: DriverIdle, back: List<&1, DriverTask>, task: DriverTask) -> IO(Nat & DriverQueue):
  match state:
    case Idle{Nil{}, front}:
      IO.pure(Nat & DriverQueue, (63n, DriverQueue{front, task <> back}))
    case Idle{Con{h, t}, front}:
      idle_back(front, idle_until(back, h <> t), task)

def park_task(q: DriverQueue, task: DriverTask, limit: List<&2, U32>) -> IO(Nat & DriverQueue):
  match q:
    case DriverQueue{front, back}:
      idle_front(idle_until(front, limit), back, task)

def poll_result(wait: Bool, slice: Nat, q: DriverQueue, r: Reply, next: DriverResume) -> IO(Nat & DriverQueue):
  match wait:
    case True{}:
      do IO<Nat & DriverQueue>:
        stamp : List<&2, U32> <- clock(1)
        +end : List<&2, U32> = deadline(1, stamp)
        park_task(q, Polled{end, r, next}, end)
    case False{}:
      IO.pure(Nat & DriverQueue, continue_task(slice, q, resume_task(next, r)))

def poll_task(slice: Nat, q: DriverQueue, fd: U32, events: U32, next: DriverResume) -> IO(Nat & DriverQueue):
  do IO<Nat & DriverQueue>:
    raw : Reply <- linux(23, 0, fd, events, 0, [])
    +r : Reply = raw
    waiting : Bool = Bool.and(is_zero(error_of(r)), is_zero(value_in(r)))
    poll_result(waiting, slice, q, r, next)

def defer_sleep(due: Bool, q: DriverQueue, +end: List<&2, U32>, next: DriverResume) -> IO(Nat & DriverQueue):
  match due:
    case True{}:
      run_call(0n, q, 11, 0, 0, 0, 0, end, next)
    case False{}:
      park_task(q, Parked{end, next}, end)

def sleep_task(q: DriverQueue, +end: List<&2, U32>, next: DriverResume) -> IO(Nat & DriverQueue):
  do IO<Nat & DriverQueue>:
    stamp : List<&2, U32> <- clock(1)
    defer_sleep(is_zero(time_left(end, stamp)), q, end, next)

def shared_call(sleeping: Bool, polling: Bool, slice: Nat, q: DriverQueue, +job: U32, a: U32, b: U32, c: U32, d: U32, data: List<&2, U32>, next: DriverResume) -> IO(Nat & DriverQueue):
  match sleeping polling:
    case True{} _:
      sleep_task(q, data, next)
    case False{} True{}:
      poll_task(slice, q, b, c, next)
    case False{} False{}:
      # Native accept and recvfrom yield even when the socket is already readable.
      yields = Bool.or(U32.is_eq(job, 17), U32.is_eq(job, 22))
      run_call(Bool.pick(Nat, yields, 0n, slice), q, job, a, b, c, d, data, next)

def dispatch(q: DriverQueue, slice: Nat, +job: U32, a: U32, b: U32, c: U32, d: U32, data: List<&2, U32>, next: DriverResume) -> IO(Nat & DriverQueue):
  match q:
    case DriverQueue{Nil{}, Nil{}}:
      run_call(slice, DriverQueue{[], []}, job, a, b, c, d, data, next)
    case DriverQueue{Nil{}, Con{task, back}}:
      shared_call(U32.is_eq(job, 11), U32.is_eq(job, 23), slice, DriverQueue{[], task <> back}, job, a, b, c, d, data, next)
    case DriverQueue{Con{task, more}, back}:
      shared_call(U32.is_eq(job, 11), U32.is_eq(job, 23), slice, DriverQueue{task <> more, back}, job, a, b, c, d, data, next)

type DriverSlice is Type:
  DriverSlice{remaining: Nat, next: Maybe<&1, DriverTask & DriverQueue>, boxes: DriverMailboxes}

def prepared(state: Nat & DriverQueue, boxes: DriverMailboxes) -> DriverSlice:
  (slice, q) = state
  DriverSlice{slice, next_task(q), boxes}

def change_row(change: DriverChange, before: List<&1, DriverRow>, after: List<&1, DriverRow>, count: Nat) -> IO(DriverSlice):
  match change:
    case Changed{row, waits, slice, tasks}:
      rows = List.reverse.go(&1, DriverRow, before, row <> after)
      IO.pure(DriverSlice, prepared((slice, tasks), Boxes{count, rows, waits}))

def change_at(rows: List<&1, DriverRow>, id: Nat, before: List<&1, DriverRow>, count: Nat, f: DriverRow -> DriverChange) -> IO(DriverSlice):
  match rows id:
    case Nil{} _:
      IO.die(DriverSlice, 1, "invalid channel")
    case Con{row, rest} 0n:
      change_row(f(row), before, rest, count)
    case Con{row, rest} 1n+n:
      change_at(rest, n, row <> before, count, f)

def timed_row(item: Maybe<&1, DriverPayload>, row: DriverRow, waiter: DriverWaiter, waits: Nat, slice: Nat, q: DriverQueue) -> DriverChange:
  match item:
    case Some{packet}: deliver_row(row, packet, waiter, waits, slice, q)
    case None{}: recv_row(row, waiter, waits, slice, q)

def make_waiter(now: Bool, id: Nat, ms: U32, k: DriverAnswer -> IO(Unit)) -> IO(DriverWaiter):
  match now:
    case True{}: IO.pure(DriverWaiter, Immediate{k})
    case False{}:
      do IO<DriverWaiter>:
        stamp : List<&2, U32> <- clock(1)
        return Pending{id, deadline(ms, stamp), Wake{k}}

def alarm_matches(stamp: List<&2, U32>, +end: List<&2, U32>) -> Bool:
  match stamp:
    case Nil{}: False{}
    case Con{h, t}: same_alarm(0n, 0n, h <> t, end)

def timeout_waiter(next: DriverWake, item: Maybe<&1, DriverPayload>) -> IO(Unit):
  match next:
    case Wake{k}: k(Answered{True{}, item})

def keep_sender(head: DriverSend, rest: List<&1, DriverSend> & Maybe<&1, IO(Unit)>) -> List<&1, DriverSend> & Maybe<&1, IO(Unit)>:
  (tail, task) = rest
  (head <> tail, task)

def pop_sender(hit: Bool, item: DriverPayload, id: Nat, stamp: List<&2, U32>, k: DriverWake, rest: List<&1, DriverSend> & Maybe<&1, IO(Unit)>) -> List<&1, DriverSend> & Maybe<&1, IO(Unit)>:
  match hit rest:
    case True{} Tuple{tail, _}: (tail, Some{timeout_waiter(k, Some{item})})
    case False{} Tuple{tail, task}: (Sender{item, Pending{id, stamp, k}} <> tail, task)

# Equal deadlines expire in park order. Stop the scan at the first match.
def expire_sender(pending: List<&1, DriverSend>, done: Bool, +end: List<&2, U32>) -> List<&1, DriverSend> & Maybe<&1, IO(Unit)>:
  match pending done:
    case rest True{}: (rest, None{})
    case Nil{} False{}: ([], None{})
    case Con{Sender{item, Immediate{k}}, tail} False{}:
      keep_sender(Sender{item, Immediate{k}}, expire_sender(tail, False{}, end))
    case Con{Sender{item, Pending{id, +stamp, k}}, tail} False{}:
      +hit = alarm_matches(stamp, end)
      pop_sender(hit, item, id, stamp, k, expire_sender(tail, hit, end))

def keep_receiver(head: DriverWaiter, rest: List<&1, DriverWaiter> & Maybe<&1, IO(Unit)>) -> List<&1, DriverWaiter> & Maybe<&1, IO(Unit)>:
  (tail, task) = rest
  (head <> tail, task)

def pop_receiver(hit: Bool, id: Nat, stamp: List<&2, U32>, k: DriverWake, rest: List<&1, DriverWaiter> & Maybe<&1, IO(Unit)>) -> List<&1, DriverWaiter> & Maybe<&1, IO(Unit)>:
  match hit rest:
    case True{} Tuple{tail, _}: (tail, Some{timeout_waiter(k, None{})})
    case False{} Tuple{tail, task}: (Pending{id, stamp, k} <> tail, task)

def expire_receiver(pending: List<&1, DriverWaiter>, done: Bool, +end: List<&2, U32>) -> List<&1, DriverWaiter> & Maybe<&1, IO(Unit)>:
  match pending done:
    case rest True{}: (rest, None{})
    case Nil{} False{}: ([], None{})
    case Con{Immediate{k}, tail} False{}:
      keep_receiver(Immediate{k}, expire_receiver(tail, False{}, end))
    case Con{Pending{id, +stamp, k}, tail} False{}:
      +hit = alarm_matches(stamp, end)
      pop_receiver(hit, id, stamp, k, expire_receiver(tail, hit, end))

def expire_task(task: Maybe<&1, IO(Unit)>, row: DriverRow, waits: Nat, q: DriverQueue) -> DriverChange:
  match task:
    case None{}: Changed{row, waits, 63n, q}
    case Some{work}: Changed{row, Nat.sub(waits, 1n), 63n, box_queue(q, work)}

def expired_senders(rest: List<&1, DriverSend> & Maybe<&1, IO(Unit)>, free: U32, data: List<&1, DriverPayload>, waits: Nat, q: DriverQueue) -> DriverChange:
  (more, task) = rest
  expire_task(task, Buffered{free, data, more}, waits, q)

def expired_receivers(rest: List<&1, DriverWaiter> & Maybe<&1, IO(Unit)>, room: U32, waits: Nat, q: DriverQueue) -> DriverChange:
  (more, task) = rest
  expire_task(task, listen_row(room, more), waits, q)

def expire_row(row: DriverRow, end: List<&2, U32>, waits: Nat, q: DriverQueue) -> DriverChange:
  match row:
    case Buffered{free, data, senders}:
      expired_senders(expire_sender(senders, False{}, end), free, data, waits, q)
    case Listening{room, receivers}:
      expired_receivers(expire_receiver(receivers, False{}, end), room, waits, q)
    case ClosedRow{data}:
      Changed{ClosedRow{data}, waits, 63n, q}

def check_alarm(due: Bool, boxes: DriverMailboxes, id: Nat, +end: List<&2, U32>, q: DriverQueue) -> IO(DriverSlice):
  match due boxes:
    case True{} Boxes{count, rows, waits}:
      change_at(rows, id, [], count, row => expire_row(row, end, waits, q))
    case False{} rest:
      do IO<DriverSlice>:
        state : Nat & DriverQueue <- park_task(q, Timer{id, end}, end)
        return prepared(state, rest)

def handle_mail(boxes: DriverMailboxes, mail: DriverMail, slice: Nat, q: DriverQueue) -> IO(DriverSlice):
  match boxes mail:
    case Boxes{+count, rows, waits} Allocate{room, answer}:
      more = List.append(&1, DriverRow, rows, [Buffered{room, [], []}])
      IO.pure(DriverSlice, prepared(continue_task(slice, q, answer(count)), Boxes{1n+count, more, waits}))
    case Boxes{count, rows, waits} Deliver{+id, item, sent}:
      change_at(rows, id, [], count, row => deliver_row(row, item, Pending{id, [], Wake{untimed(sent)}}, waits, slice, q))
    case Boxes{count, rows, waits} Receive{+id, got}:
      change_at(rows, id, [], count, row => recv_row(row, Pending{id, [], Wake{untimed(got)}}, waits, slice, q))
    case Boxes{count, rows, waits} Timed{+id, item, +ms, k}:
      do IO<DriverSlice>:
        waiter : DriverWaiter <- make_waiter(is_zero(ms), id, ms, k)
        change_at(rows, id, [], count, row => timed_row(item, row, waiter, waits, slice, q))
    case Boxes{count, rows, waits} Shut{id, closed}:
      change_at(rows, id, [], count, row => close_row(row, closed, waits, slice, q))

def one_task(act: DriverAction, slice: Nat, q: DriverQueue, boxes: DriverMailboxes) -> IO(DriverSlice):
  match act:
    case Finished{}:
      IO.pure(DriverSlice, prepared((63n, q), boxes))
    case Exiting{code}:
      do IO<DriverSlice>:
        IO.exit(code)
        return prepared((63n, q), boxes)
    case Failed{code, msg}:
      IO.die(DriverSlice, code, msg)
    case Forked{child, parent}:
      IO.pure(DriverSlice, prepared(continue_task(slice, enqueue(q, RunTask{child}), parent), boxes))
    case Requesting{job, a, b, c, d, bytes, next}:
      do IO<DriverSlice>:
        state : Nat & DriverQueue <- dispatch(q, slice, job, a, b, c, d, bytes, next)
        return prepared(state, boxes)
    case Alarm{id, +end}:
      do IO<DriverSlice>:
        stamp : List<&2, U32> <- clock(1)
        check_alarm(is_zero(time_left(end, stamp)), boxes, id, end, q)
    case Mailing{mail}:
      handle_mail(boxes, mail, slice, q)

def finish_tasks(boxes: DriverMailboxes) -> IO(Unit):
  match boxes:
    case Boxes{count, rows, 0n}:
      IO.pure(Unit, Unit{})
    case Boxes{count, rows, 1n+n}:
      IO.die(Unit, 1, "bend: deadlock: every computation waits on a channel")

def drive_step(item: DriverSlice, repeat: DriverSlice -> IO(Unit)) -> IO(Unit):
  match item:
    case DriverSlice{slice, None{}, boxes}:
      finish_tasks(boxes)
    case DriverSlice{slice, Some{(task, q)}, boxes}:
      IO.bind(DriverSlice, Unit, one_task(observe(task), slice, q, boxes), repeat)

def drive(item: DriverSlice) -> IO(Unit):
  import "./linux.c"
  import "./linux.js"

def schedule(task: IO(Unit)) -> IO(Unit):
  drive(DriverSlice{63n, Some{(RunTask{task}, DriverQueue{[], []})}, Boxes{0n, [], 0n}})

def main() -> IO(Unit):
  do IO<Unit>:
    a : List<&1, String> <- args()
    b : List<&1, List<&2, U32>> <- args_bytes()
    c : Result<&1, &1, U32 & String, String> <- get_env("A")
    workers : U32 <- thread_count()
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
