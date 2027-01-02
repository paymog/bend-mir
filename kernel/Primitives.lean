import Protocol

namespace Primitives
open Term Quan Numeric Evaluation Responses Protocol

local notation "radix" => 4294967296
local notation "billion" => 1000000000
local notation "million" => 1000000
local notation "limit" => 18446744073709551616

-- Linux x86-64 stores both timespec fields as little-endian signed longs.
def le32 (x : Nat) := [x % 256, x / 256 % 256, x / 65536 % 256, x / 16777216 % 256]
def timespec (sec ns : Nat) := le32 sec ++ le32 (sec / radix) ++ le32 ns ++ [0,0,0,0]

def little (x : Nat) := [x &&& 255, (x >>> 8) &&& 255, (x >>> 16) &&& 255, x >>> 24]

theorem little_exact {x : Nat} (h : x < radix) : little x = le32 x := by
  have mask (n : Nat) : n &&& 255 = n % 256 := Nat.and_two_pow_sub_one_eq_mod n 8
  simp only [little, mask, Nat.shiftRight_eq_div_pow, le32, List.cons.injEq]
  simp [Nat.mod_eq_of_lt (show x / 16777216 < 256 by omega)]

def join (b w : Nat) := b ||| ((w <<< 8) % radix)
def unpack (a b c d : Nat) := join a (join b (join c (join d 0)))

theorem join_exact {b w : Nat} (small : b < 256) (fits : w < 16777216) :
    join b w = w * 256 + b := by
  have lt : w <<< 8 < radix := by rw [Nat.shiftLeft_eq]; omega
  rw [join, Nat.mod_eq_of_lt lt, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (i := 8) small, Nat.shiftLeft_eq]

theorem random_exact {a b c d : Nat} (ha : a < 256) (hb : b < 256) (hc : c < 256) (hd : d < 256) :
    unpack a b c d = a + 256*b + 65536*c + 16777216*d ∧ unpack a b c d < radix := by
  rw [unpack, join_exact hd (by decide), join_exact hc (by omega), join_exact hb (by omega), join_exact ha (by omega)]
  omega

def load (x : Nat) := unpack (x % 256) (x / 256 % 256) (x / 65536 % 256) (x / 16777216 % 256)

theorem load_exact (x : Nat) : load x = x % radix := by
  unfold load
  rw [(random_exact (by omega) (by omega) (by omega) (by omega)).1]
  have a := Nat.div_div_eq_div_mul x 256 256
  have b := Nat.div_div_eq_div_mul x 65536 256
  have c := Nat.div_div_eq_div_mul x 16777216 256
  omega

def times (s n : Nat) := (load (s / radix), load s, load n)

theorem wall_exact {s n : Nat} (range : s < limit) (valid : n < billion) :
    times s n = (s / radix, s % radix, n) := by
  simp only [times, load_exact, Nat.mod_eq_of_lt (show s / radix < radix by omega),
    Nat.mod_eq_of_lt (show n < radix by omega)]

-- A negative wall time uses the two's-complement seconds field, not a monotonic tick.
theorem wall_signed {s : Int} {n : Nat} (lo : -(2^63) ≤ s) (hi : s < 2^63) (valid : n < billion) :
    let (h,l,ns) := times (s % limit).toNat n
    (if h < 2147483648 then (h : Int) * radix + l else (h : Int) * radix + l - limit) = s ∧ ns = n := by
  rw [wall_exact (by omega) valid]
  dsimp only
  split <;> omega

def milliseconds (s n : Nat) :=
  (load (s / radix) * 65536 * 65536 + load s) * 1000 + load n / million

def tick (s n : Nat) := (s * billion + n) % limit

theorem now_exact {s n : Nat} (valid : n < billion) (fits : s * billion + n < limit) :
    milliseconds s n = tick s n / million := by
  simp only [milliseconds, tick, load_exact, Nat.mod_eq_of_lt fits,
    Nat.mod_eq_of_lt (show s / radix < radix by omega), Nat.mod_eq_of_lt (show n < radix by omega)]
  omega

def deadline (ms s n : Nat) :=
  let ns := (load n + (ms % 1000 * million) % radix) % radix
  let low := load s
  let sec := ((low + ms / 1000) % radix + ns / billion) % radix
  let high := (load (s / radix) + (if decide (sec < low) then 1 else 0)) % radix
  little sec ++ little high ++ little (ns % billion) ++ [0,0,0,0]

theorem deadline_exact {ms s n : Nat} (word : ms < radix) (valid : n < billion) :
    deadline ms s n = timespec ((s * billion + n + ms * million) / billion)
      ((s * billion + n + ms * million) % billion) := by
  have mul : ms % 1000 * million < radix := by omega
  have sum : n + ms % 1000 * million < radix := by omega
  let ns := n + ms % 1000 * million
  let delta := ms / 1000 + ns / billion
  let total := s * billion + n + ms * million
  have sec : total / billion = s + delta := by unfold total delta ns; omega
  have nano : total % billion = ns % billion := by unfold total ns; omega
  have small : delta < radix := by unfold delta ns; omega
  have low : ((s % radix + ms / 1000) % radix + ns / billion) % radix = (s + delta) % radix := by
    unfold delta; omega
  have high : (s / radix % radix + (if (s + delta) % radix < s % radix then 1 else 0)) % radix =
      (s + delta) / radix % radix := by split <;> omega
  have pack (x : Nat) : little (x % radix) = le32 x := by
    rw [little_exact (by omega)]
    unfold le32
    rw [Nat.mod_mod_of_dvd _ (show 256 ∣ radix by decide), Nat.mod_mul_right_div_self x 256 16777216,
      Nat.mod_mul_right_div_self x 65536 65536, Nat.mod_mul_right_div_self x 16777216 256,
      Nat.mod_mod_of_dvd _ (show 256 ∣ 16777216 by decide), Nat.mod_mod_of_dvd _ (show 256 ∣ 65536 by decide),
      Nat.mod_mod]
  simp only [deadline, load_exact, Nat.mod_eq_of_lt (show n < radix by omega), Nat.mod_eq_of_lt mul,
    Nat.mod_eq_of_lt sum, decide_eq_true_eq]
  rw [low, high, sec, nano, pack, pack, little_exact (by omega)]
  rfl

def parked (s n ms : Nat) := (tick s n + ms * million) % limit

theorem sleep_exact {ms s n : Nat} (word : ms < radix) (valid : n < billion)
    (fits : s * billion + n + ms * million < limit) :
    deadline ms s n = timespec (parked s n ms / billion) (parked s n ms % billion) := by
  have h : parked s n ms = s * billion + n + ms * million := by
    unfold parked tick
    rw [Nat.mod_add_mod, Nat.mod_eq_of_lt fits]
  rw [h, deadline_exact word valid]

-- The erased parameters and de Bruijn indices below are checked against the linked book.
private def bin (name : String) (a b : Term) := App Q1 (call name a) b
private def lit (n : Nat) := Ref ("U32.lit" ++ toString n)
private def tuple (tag : String) (a b : Term) :=
  Tup Q1 (Lab tag) (Tup Q1 a (Tup Q1 b (Lab "()")))
private def pairTy (a b : Term) := App Q0 (App Q0 (Ref "Pair") a) b
private def word := Ref "U32"
private def resultTy := App Q0 (App Q0 (App Q0 (App Q0 (Ref "Result") (Lab "Q1")) (Lab "Q1"))
  (pairTy word (Ref "String"))) word
private def timeTy := pairTy word (pairTy word word)
private def unit := Ref "Unit"
private def pass (k : Nat) := Lam Q1 (App Q1 (Var k) (Var 0))
private def invoke (f : Term) := Lam Q0 (Lam Q1 (App Q1 (App Q0 f (Var 1)) (pass 1)))
private def pureIO (ty x : Term) := invoke (App Q1 (App Q0 (Ref "IO.pure") ty) x)
private def bindIO (a b f g : Term) :=
  invoke (App Q1 (App Q1 (App Q0 (App Q0 (Ref "IO.bind") a) b) f) (Lam Q1 g))
private def linux (job : Nat) (a b data : Term) :=
  invoke (App Q1 (App Q1 (App Q1 (App Q1 (bin "io.linux" (lit job) a) b) (lit 0)) (lit 0)) data)
private def bindBody := Lam Q0 (Lam Q0 (Lam Q1 (Lam Q1 (Lam Q0 (Lam Q1
  (App Q1 (App Q0 (Var 3) (Var 1))
    (Lam Q1 (App Q1 (App Q0 (App Q1 (Var 3) (Var 0)) (Var 2)) (pass 2)))))))))
private def clockBody := Lam Q1 (bindIO (Ref "Reply") bytes (linux 1 (Var 4) (lit 0) (listTerm []))
  (pureIO bytes (call "io.received" (Var 2))))
private def clockIO (n : Nat) := invoke (call "io.clock" (lit n))
private def sleepBody := Lam Q1 (bindIO bytes unit (clockIO 1)
  (bindIO (Ref "Reply") unit
    (linux 11 (lit 0) (lit 0) (App Q2 (App Q2 (Ref "io.deadline") (Var 7)) (Var 4)))
    (pureIO unit (nilTag "Unit"))))
private def workersBody := bindIO (Ref "Reply") (Ref "U32") (linux 0 (lit 1) (lit 0) (listTerm []))
  (pureIO (Ref "U32") (lit 1))
private def randomBody := bindIO (Ref "Reply") resultTy (linux 10 (lit 0) (lit 4) (listTerm []))
  (pureIO resultTy (call "io.random__result" (Var 2)))
private def wallBody (n : Nat) := bindIO bytes timeTy (clockIO n)
  (pureIO timeTy (App Q2 (Ref "io.times") (Var 2)))
private def nowBody := bindIO bytes (Ref "Nat") (clockIO 1)
  (pureIO (Ref "Nat") (App Q2 (Ref "io.milliseconds") (Var 2)))
private def replyBody (f : Term) := Prj (Mat "Reply" (Prj (Lam Q1 (Prj (Lam Q1 (Prj (Lam Q1
  (Mat "()" f Efq))))))) Efq)
private def atWord (i n : Nat) := bin "io.word__at" (Var i) (width n)
private def timesBody := Lam Q2 (tuple "Tuple" (atWord 0 4) (tuple "Tuple" (atWord 0 0) (atWord 0 8)))
private def scale (x : Term) (n : Nat) := App Q2 (call "io.times__number" x) (lit n)
private def toNat := call "U32.to__nat"
private def millisBody := Lam Q2 (Let Q1 (toNat (atWord 0 0))
  (Let Q1 (scale (scale (toNat (atWord 1 4)) 65536) 65536)
    (bin "Nat.add" (scale (bin "Nat.add" (Var 0) (Var 1)) 1000)
      (toNat (bin "U32.div" (atWord 2 8) (lit million))))))
private def leftBody :=
  let millis i := App Q2 (Ref "io.milliseconds") (Var i)
  let fraction i := bin "U32.mod" (atWord i 8) (lit million)
  let later := bin "Bool.and" (bin "Nat.is__ge" (Var 3) (Var 2)) (bin "U32.is__gt" (Var 1) (Var 0))
  let whole := bin "Bool.and" (bin "Nat.is__gt" (Var 4) (Var 3)) (bin "U32.is__eq" (Var 2) (Var 1))
  let adjust := bin "Bool.or" (Var 1) (Var 0)
  let pickNat := App Q1 (App Q1 (App Q1 (App Q0 (Ref "Bool.pick") (Ref "Nat")) adjust) (width 1)) (width 0)
  let remaining := bin "Nat.add" (bin "Nat.sub" (Var 6) (Var 5)) (Var 0)
  Lam Q2 (Lam Q2 (Let Q2 (millis 1) (Let Q2 (millis 1)
    (Let Q2 (fraction 3) (Let Q2 (fraction 3) (Let Q1 later (Let Q1 whole (Let Q1 pickNat
      (call "U32.from__nat" (App Q2 (App Q2 (Ref "Nat.min") remaining) (toNat (lit 2147483647))))))))))))
private def pick (c a b : Term) := App Q1 (App Q1 (App Q1 (App Q0 (Ref "Bool.pick") word) c) a) b
private def put (x xs : Term) := App Q1 (App Q2 (Ref "io.little") x) xs
private def zeros := List.foldr (tuple "Con") (listTerm []) (List.replicate 4 (lit 0))
private def deadlineBody := Lam Q2 (Lam Q2
  (Let Q2 (bin "U32.add" (atWord 0 8) (bin "U32.mul" (bin "U32.mod" (Var 1) (lit 1000)) (lit million)))
  (Let Q2 (atWord 1 0)
  (Let Q2 (bin "U32.add" (bin "U32.add" (Var 0) (bin "U32.div" (Var 3) (lit 1000)))
    (bin "U32.div" (Var 1) (lit billion)))
  (Let Q1 (bin "U32.add" (atWord 3 4) (pick (bin "U32.is__lt" (Var 0) (Var 1)) (lit 1) (lit 0)))
    (put (Var 1) (put (Var 0) (put (bin "U32.mod" (Var 3) (lit billion)) zeros))))))))
private def shr (n : Nat) := bin "U32.shrn" (Var 1) (width n)
private def mask (x : Term) := bin "U32.and" x (lit 255)
private def littleBody := Lam Q2 (Lam Q1 (tuple "Con" (mask (Var 1))
  (tuple "Con" (mask (shr 8)) (tuple "Con" (mask (shr 16)) (tuple "Con" (shr 24) (Var 0))))))
private def wordAtBody := Lam Q1 (Lam Q1 (bin "io.take__word"
  (App Q1 (App Q1 (App Q0 (App Q0 (Ref "List.drop") (Lab "Q2")) word) (Var 1)) (Var 0)) (width 4)))
private def branch (tag : String) (x : Term) := Mat tag (Mat "()" x Efq)
private def takeBody := Prj (branch "Nil" (Lam Q1 (lit 0)) (Mat "Con"
  (Prj (Lam Q1 (Prj (Lam Q1 (Mat "()"
    (Prj (branch "Zero" (lit 0) (Mat "Succ" (Prj (Lam Q1 (Mat "()"
      (bin "U32.or" (Var 2) (bin "U32.shln" (bin "io.take__word" (Var 1) (Var 0)) (width 8))) Efq))) Efq)))
    Efq))))) Efq))
private def boolBody (yes no : Term) := Prj (branch "True" yes (branch "False" no Efq))
private def isZero (i : Nat) := bin "U32.is__eq" (Var i) (lit 0)
private def failure (ty err : Term) := App Q2 (App Q0 (Ref "io.failure") ty) err
private def randomWordBody := boolBody
  (Lam Q2 (Lam Q1 (App Q1 (App Q2 (App Q0 (Ref "io.result") word) (Var 1))
    (bin "io.take__word" (Var 0) (width 4)))))
  (Lam Q2 (Lam Q1 (failure word (pick (isZero 1) (lit 5) (Var 1)))))
private def randomResultBody := replyBody (App Q1 (App Q2
  (call "io.random__word" (bin "U32.is__eq" (Var 1) (lit 4))) (Var 2)) (Var 0))
private def resultBody := Lam Q0 (Lam Q2 (Lam Q1 (App Q1 (App Q1 (App Q1 (App Q0
  (Ref "io.outcome") (Var 2)) (isZero 1)) (Var 1)) (Var 0))))
private def outcomeBody := Lam Q0 (boolBody (Lam Q1 (Lam Q1 (cons "Done" (Var 0))))
  (Lam Q1 (Lam Q1 (failure (Var 2) (Var 1)))))
private def failureBody := Lam Q0 (Lam Q2 (cons "Fail" (tuple "Tuple" (Var 0)
  (App Q2 (call "io.message" (Ref "io.messages")) (Var 0)))))

def entries : List (String × Term) :=
  [("IO.bind", bindBody), ("IO.pure", Lam Q0 (Lam Q1 (Lam Q0 (Lam Q1 (App Q1 (Var 0) (Var 2)))))),
   ("io.clock", clockBody), ("io.received", replyBody (Var 0)), ("io.sleep", sleepBody),
   ("io.monotonic", wallBody 1), ("io.wall", wallBody 0), ("io.times", timesBody), ("io.now", nowBody),
   ("io.times__number", Lam Q1 (Lam Q2 (App Q2 (call "Nat.mul" (Var 1)) (toNat (Var 0))))),
   ("io.milliseconds", millisBody), ("io.time__left", leftBody), ("io.deadline", deadlineBody), ("io.little", littleBody),
   ("io.word__at", wordAtBody), ("io.take__word", takeBody), ("io.random__u32", randomBody), ("io.thread__count", workersBody),
   ("io.random__result", randomResultBody), ("io.random__word", randomWordBody),
   ("io.result", resultBody), ("io.outcome", outcomeBody), ("io.failure", failureBody)]

def literals := [0,1,4,5,10,11,255,1000,65536,million,billion,2147483647]

def checks (bk : Book) :=
  entries.all (fun (name, body) => decide ((bk.get name).map Def.v = some body)) &&
  literals.all (fun n => decide ((bk.get ("U32.lit" ++ toString n)).map Def.v = some (u32Term n))) &&
  ["sleep", "random__u32", "now", "thread__count"].all fun name =>
    (bk.get ("IO." ++ name)).all fun d => decide (d.v = Ref ("io." ++ name))

variable {bk : Book}

theorem checkedBody (ok : checks bk = true) {name : String} {body : Term} (h : (name,body) ∈ entries) :
    (bk.get name).map Def.v = some body := by
  simp only [checks, Bool.and_eq_true, List.all_eq_true] at ok
  exact of_decide_eq_true (ok.1.1 _ h)

theorem alias (ok : checks bk = true) {name : String} {d : Def}
    (mem : name ∈ ["sleep", "random__u32", "now", "thread__count"]) (g : bk.get ("IO." ++ name) = some d) :
    Eval bk (Ref ("IO." ++ name)) (Ref ("io." ++ name)) := by
  simp only [checks, Bool.and_eq_true, List.all_eq_true] at ok
  have h := ok.2 name mem
  rw [g] at h
  have eq : d.v = Ref ("io." ++ name) := of_decide_eq_true h
  exact reduce (args := []) (body := Ref ("io." ++ name)) (by rw [g, Option.map_some, eq]) .nil rfl

theorem literal (ok : checks bk = true) {n : Nat} (h : n ∈ literals) :
    Eval bk (lit n) (u32Term n) := by
  simp only [checks, Bool.and_eq_true, List.all_eq_true] at ok
  exact reduce (args := []) (of_decide_eq_true (ok.1.2 _ h)) .nil rfl

private theorem boxedValue (r : Protocol.Result) : Value bk r.box :=
  .tup (fun _ => .lab) (.tup (fun _ => numValue _)
    (.tup (fun _ => numValue _) (.tup (fun _ => dataValue _) .lab)))

theorem randomResult (ok : checks bk = true) (r : Protocol.Result) :
    Eval bk (call "io.random__result" r.box)
      (App Q1 (App Q2 (call "io.random__word" (bin "U32.is__eq" (u32Term r.value) (lit 4)))
        (u32Term r.error)) (listTerm r.data)) := by
  exact reduce (args := [(Q1,r.box)]) (checkedBody ok (body := randomResultBody) (by simp [entries]))
    (.cons (fun _ => boxedValue r) .nil) rfl

theorem received (ok : checks bk = true) (r : Protocol.Result) :
    Eval bk (call "io.received" r.box) (listTerm r.data) := by
  exact reduce (args := [(Q1,r.box)]) (checkedBody ok (body := replyBody (Var 0)) (by simp [entries]))
    (.cons (fun _ => boxedValue r) .nil) rfl

-- Denotation of the checked CPS fragment at the U32, Nat, List.drop and io.linux boundary.
-- A message remains a call to the book's diagnostic table, not a claim about libc's locale.
inductive V where
  | num (n : Nat)
  | bit (b : Bool)
  | label (s : String)
  | pair (a b : V)
  | closure (body : Term) (env : List V)
  | ask (job a b c d data k : V)
  | message (errno : Nat)
  | erased
  | invalid

def V.nil (tag : String) := V.pair (.label tag) (.label "()")
def V.con (tag : String) (x : V) := V.pair (.label tag) (.pair x (.label "()"))
def V.two (tag : String) (x y : V) := V.pair (.label tag) (.pair x (.pair y (.label "()")))
def V.list : List Nat → V
  | [] => .nil "Nil"
  | b :: bs => .two "Con" (.num b) (.list bs)
def V.box (r : Protocol.Result) := V.pair (.label "Reply")
  (.pair (.num r.error) (.pair (.num r.value) (.pair (.list r.data) (.label "()"))))
def V.drop : Nat → V → V
  | 0, xs => xs
  | _+1, .pair (.label "Nil") _ => .nil "Nil"
  | n+1, .pair (.label "Con") (.pair _ (.pair xs _)) => V.drop n xs
  | _, _ => .invalid
def V.count : V → Option Nat
  | .pair (.label "Zero") (.label "()") => some 0
  | .pair (.label "Succ") (.pair n (.label "()")) => n.count.map Nat.succ
  | _ => none

private def builtin : String → List V → V
  | "U32.add", [.num a,.num b] => .num ((a + b) % radix)
  | "U32.mul", [.num a,.num b] => .num ((a * b) % radix)
  | "U32.div", [.num a,.num b] => .num (a / b)
  | "U32.mod", [.num a,.num b] => .num (a % b)
  | "U32.and", [.num a,.num b] => .num (a &&& b)
  | "U32.or", [.num a,.num b] => .num (a ||| b)
  | "U32.shln", [.num a,b] => b.count.elim .invalid fun n => .num ((a <<< n) % radix)
  | "U32.shrn", [.num a,b] => b.count.elim .invalid fun n => .num (a >>> n)
  | "U32.is__eq", [.num a,.num b] => .bit (a == b)
  | "U32.is__lt", [.num a,.num b] => .bit (decide (a < b))
  | "Bool.pick", [_,.bit c,.num a,.num b] => .num (if c then a else b)
  | "U32.is__gt", [.num a,.num b] => .bit (decide (b < a))
  | "Nat.is__ge", [.num a,.num b] => .bit (decide (b ≤ a))
  | "Bool.and", [.bit a,.bit b] => .bit (a && b)
  | "Bool.or", [.bit a,.bit b] => .bit (a || b)
  | "Nat.is__gt", [.num a,.num b] => .bit (decide (b < a))
  | "Bool.pick", [_,.bit c,a,b] => match a.count, b.count with
    | some x, some y => .num (if c then x else y)
    | _, _ => .invalid
  | "Nat.sub", [.num a,.num b] => .num (a - b)
  | "Nat.min", [.num a,.num b] => .num (min a b)
  | "U32.from__nat", [.num a] => .num (a % radix)
  | "U32.to__nat", [a] => a
  | "Nat.mul", [.num a,.num b] => .num (a * b)
  | "Nat.add", [.num a,.num b] => .num (a + b)
  | "List.drop", [_,_,xs,n] => n.count.elim .invalid fun i => xs.drop i
  | "io.messages", [] => .label "io.messages"
  | "io.message", [.label "io.messages",.num e] => .message e
  | "io.linux", [j,a,b,c,d,x,_,k] => .ask j a b c d x k
  | k, [] =>
    match literals.find? (fun n => k == "U32.lit" ++ toString n) with
    | some n => .num n
    | none => .invalid
  | _, _ => .invalid

def run (lib : List (String × Term)) : Nat → Term → List V → List V → V
  | 0, _, _, _ => .invalid
  | f+1, t, env, args =>
    match t, args with
    | Ref k, _ =>
      match Evaluation.get lib k with
      | some body => run lib f body [] args
      | none => builtin k args
    | Var i, [] => env[i]?.getD .invalid
    | Var i, _::_ =>
      match env[i]? with
      | some (.closure body e) => run lib f body e args
      | _ => .invalid
    | Lam _ _, [] => .closure t env
    | Lam _ body, a::rest => run lib f body (a::env) rest
    | App q g x, _ => run lib f g env ((if q.live then run lib f x env [] else .erased)::args)
    | Let _ x body, _ => run lib f body (run lib f x env [] :: env) args
    | Tup _ a b, [] => .pair (run lib f a env []) (run lib f b env [])
    | Lab k, [] => .label k
    | Prj h, .pair a b :: rest => run lib f h env (a::b::rest)
    | Prj h, .bit b :: rest => run lib f h env (.label (if b then "True" else "False")::.label "()"::rest)
    | Mat k h m, .label j :: rest =>
      if j == k then run lib f h env rest else run lib f m env args
    | _, _ => .invalid

def library (bk : Book) := entries.filterMap fun (k,_) => (bk.get k).map fun d => (k,d.v)

theorem library_eq (ok : checks bk = true) : library bk = entries := by
  suffices ∀ es : List (String × Term), es ⊆ entries →
      es.filterMap (fun (k,_) => (bk.get k).map fun d => (k,d.v)) = es from this entries (by simp)
  intro es
  induction es with
  | nil => simp
  | cons e es ih =>
    rintro h
    rcases e with ⟨k,b⟩
    obtain ⟨d,g,rfl⟩ := Option.map_eq_some_iff.mp (checkedBody ok (h (by simp : (k,b) ∈ (k,b)::es)))
    simp [g, ih (fun _ a => h (List.mem_cons_of_mem _ a))]

def start (lib : List (String × Term)) (name : String) (args : List V) :=
  run lib 200 (Ref name) [] (args ++ [.erased, .closure (Lam Q1 (Var 0)) []])

def resume (lib : List (String × Term)) (request : V) (r : Protocol.Result) :=
  match request with
  | .ask _ _ _ _ _ _ (.closure body env) => run lib 240 body env [.box r]
  | _ => V.invalid

def randomStart (lib : List (String × Term)) := start lib "io.random__u32" []
def sleepStart (lib : List (String × Term)) (ms : Nat) := start lib "io.sleep" [.num ms]
def clockReply (s n : Nat) : Protocol.Result := ⟨0,0,timespec s n⟩

set_option maxRecDepth 4096
theorem workers (ok : checks bk = true) (r : Protocol.Result) :
    let t := start (library bk) "io.thread__count" []
    (∃ k, t = .ask (.num 0) (.num 1) (.num 0) (.num 0) (.num 0) (.list []) k) ∧
      resume (library bk) t r = .num 1 := by
  rw [library_eq ok]
  exact ⟨⟨_,rfl⟩,rfl⟩

theorem random_request (ok : checks bk = true) :
    ∃ k, randomStart (library bk) =
      .ask (.num 10) (.num 0) (.num 4) (.num 0) (.num 0) (.list []) k := by
  rw [library_eq ok]
  exact ⟨_,rfl⟩

theorem random_done (ok : checks bk = true) (a b c d : Nat) :
    resume (library bk) (randomStart (library bk)) ⟨0,4,[a,b,c,d]⟩ =
      .con "Done" (.num (unpack a b c d)) := by
  rw [library_eq ok]
  rfl

theorem sleep_request (ok : checks bk = true) (ms : Nat) :
    ∃ k, sleepStart (library bk) ms =
      .ask (.num 1) (.num 1) (.num 0) (.num 0) (.num 0) (.list []) k := by
  rw [library_eq ok]
  exact ⟨_,rfl⟩

theorem sleep_deadline (ok : checks bk = true) (ms s n : Nat) :
    ∃ k, resume (library bk) (sleepStart (library bk) ms) (clockReply s n) =
      .ask (.num 11) (.num 0) (.num 0) (.num 0) (.num 0) (.list (deadline ms s n)) k := by
  rw [library_eq ok]
  exact ⟨_,rfl⟩

def failureValue (code : Nat) := V.con "Fail" (.two "Tuple" (.num code) (.message code))

theorem random_failure (ok : checks bk = true) (e : Nat) (positive : 0 < e) :
    resume (library bk) (randomStart (library bk)) ⟨e,0,[]⟩ = failureValue e := by
  rw [library_eq ok]
  change failureValue (if e == 0 then 5 else e) = failureValue e
  simp [Nat.ne_of_gt positive]

theorem random_short (ok : checks bk = true) (n : Nat) (short : n < 4) (xs : List Nat) :
    resume (library bk) (randomStart (library bk)) ⟨0,n,xs⟩ = failureValue 5 := by
  rw [library_eq ok]
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> rfl

theorem sleep_complete (ok : checks bk = true) (ms s n : Nat) (r : Protocol.Result) :
    resume (library bk) (resume (library bk) (sleepStart (library bk) ms) (clockReply s n)) r =
      .nil "Unit" := by
  rw [library_eq ok]
  rfl

theorem clock_failed (ok : checks bk = true) (ms e : Nat) :
    ∃ k, resume (library bk) (sleepStart (library bk) ms) ⟨e,0,[]⟩ =
      .ask (.num 11) (.num 0) (.num 0) (.num 0) (.num 0) (.list (deadline ms 0 0)) k := by
  rw [library_eq ok]
  exact ⟨_,rfl⟩

def timeValue (t : Nat × Nat × Nat) :=
  V.two "Tuple" (.num t.1) (.two "Tuple" (.num t.2.1) (.num t.2.2))

theorem wall (ok : checks bk = true) (s n : Nat) (range : s < limit) (valid : n < billion) :
    let t := start (library bk) "io.wall" []
    (∃ k, t = .ask (.num 1) (.num 0) (.num 0) (.num 0) (.num 0) (.list []) k) ∧
    resume (library bk) t (clockReply s n) = timeValue (s / radix, s % radix, n) := by
  rw [library_eq ok, ← wall_exact range valid]
  exact ⟨⟨_,rfl⟩,rfl⟩

theorem monotonic (ok : checks bk = true) (s n : Nat) (range : s < limit) (valid : n < billion) :
    let t := start (library bk) "io.monotonic" []
    (∃ k, t = .ask (.num 1) (.num 1) (.num 0) (.num 0) (.num 0) (.list []) k) ∧
    resume (library bk) t (clockReply s n) = timeValue (s / radix, s % radix, n) := by
  rw [library_eq ok, ← wall_exact range valid]
  exact ⟨⟨_,rfl⟩,rfl⟩

theorem now (ok : checks bk = true) (s n : Nat) (valid : n < billion) (fits : s * billion + n < limit) :
    let t := start (library bk) "io.now" []
    (∃ k, t = .ask (.num 1) (.num 1) (.num 0) (.num 0) (.num 0) (.list []) k) ∧
    resume (library bk) t (clockReply s n) = .num (tick s n / million) := by
  rw [library_eq ok, ← now_exact valid fits]
  exact ⟨⟨_,rfl⟩,rfl⟩

def delay (x y : Nat) := if y < x then (x - y) / million + 1 else 0

private theorem rounded (x y : Nat) :
    x / million - y / million + (if (y / million ≤ x / million ∧ y % million < x % million) ∨
      (y / million < x / million ∧ x % million = y % million) then 1 else 0) = delay x y := by
  unfold delay
  split <;> split <;> omega

def pollMillis (s n t m : Nat) :=
  let last := milliseconds s n
  let current := milliseconds t m
  let correct := (decide (current ≤ last) && decide (load m % million < load n % million)) ||
    (decide (current < last) && (load n % million == load m % million))
  min (last - current + (if correct then 1 else 0)) 2147483647 % radix

theorem poll_exact (s n t m : Nat) (a : n < billion) (b : m < billion)
    (stop : s * billion + n < limit) (nowFits : t * billion + m < limit) :
    pollMillis s n t m = min (delay (tick s n) (tick t m)) 2147483647 := by
  have subsec (x y : Nat) (ok : x * billion + y < limit) : tick x y % million = y % million := by
    rw [tick, Nat.mod_eq_of_lt ok]; omega
  have cap (x : Nat) : min x 2147483647 < radix := Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide)
  simp only [pollMillis, now_exact a stop, now_exact b nowFits, load_exact,
    Nat.mod_eq_of_lt (show m < radix by omega), Nat.mod_eq_of_lt (show n < radix by omega),
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Nat.mod_eq_of_lt (cap _)]
  rw [← subsec s n stop, ← subsec t m nowFits, rounded]

theorem poll_timeout (ok : checks bk = true) (s n t m : Nat) (a : n < billion) (b : m < billion)
    (stop : s * billion + n < limit) (nowFits : t * billion + m < limit) :
    run (library bk) 200 (Ref "io.time__left") [] [.list (timespec s n), .list (timespec t m)] =
      .num (min (delay (tick s n) (tick t m)) 2147483647) := by
  rw [library_eq ok, ← poll_exact s n t m a b stop nowFits]
  rfl

theorem random_u32 (ok : checks bk = true) (w : Nat) (fits : w < radix) :
    resume (library bk) (randomStart (library bk)) ⟨0,4,le32 w⟩ = .con "Done" (.num w) := by
  unfold le32
  rw [random_done ok]
  change V.con "Done" (.num (load w)) = _
  rw [load_exact, Nat.mod_eq_of_lt fits]

theorem sleep (ok : checks bk = true) (ms s n : Nat) (word : ms < radix) (valid : n < billion)
    (fits : s * billion + n + ms * million < limit) (live : 0 < s * billion + n + ms * million) :
    let due := parked s n ms
    let req := resume (library bk) (sleepStart (library bk) ms) (clockReply s n)
    (∃ k, req = .ask (.num 11) (.num 0) (.num 0) (.num 0) (.num 0)
      (.list (timespec (due / billion) (due % billion))) k) ∧
    (∀ now, (due ≠ 0 ∧ due ≤ now) ↔ s * billion + n + ms * million ≤ now) ∧
    resume (library bk) req ⟨0,0,[]⟩ = .nil "Unit" := by
  refine ⟨?_,?_,sleep_complete ok _ _ _ _⟩
  · rw [← sleep_exact word valid fits]
    exact sleep_deadline ok ms s n
  · intro now
    simp only [parked, tick, Nat.mod_add_mod, Nat.mod_eq_of_lt fits]
    omega

theorem failed_clock_values (ok : checks bk = true) (e : Nat) :
    resume (library bk) (start (library bk) "io.wall" []) ⟨e,0,[]⟩ = timeValue (0,0,0) ∧
    resume (library bk) (start (library bk) "io.monotonic" []) ⟨e,0,[]⟩ = timeValue (0,0,0) ∧
    resume (library bk) (start (library bk) "io.now" []) ⟨e,0,[]⟩ = .num 0 := by
  rw [library_eq ok]
  exact ⟨rfl,rfl,rfl⟩

-- In the kernel relation, follow bind and both continuation applications to the first syscall.
private def bindK (g ty k : Term) :=
  sub (Env.sub [k,ty,g]) (Lam Q1
    (App Q1 (App Q0 (App Q1 (Var 3) (Var 0)) (Var 2)) (pass 2)))

private theorem bound {t a b f g ty k : Term} (ok : checks bk = true)
    (h : Reached bk t (App Q1 (App Q0 (App Q1 (App Q1 (App Q0 (App Q0 (Ref "IO.bind") a) b)
      (Lam Q0 (Lam Q1 f))) (Lam Q1 g)) ty) (Lam Q1 k))) :
    Reached bk t (inst (sub (Subst.up (Subst.one ty)) f) (bindK (Lam Q1 g) ty (Lam Q1 k))) := by
  let args : List Arg := [(Q0,a),(Q0,b),(Q1,Lam Q0 (Lam Q1 f)),(Q1,Lam Q1 g),(Q0,ty),(Q1,Lam Q1 k)]
  have vals : Values bk args :=
    .cons (by simp [Quan.live]) (.cons (by simp [Quan.live]) (.cons (fun _ => .lam)
      (.cons (fun _ => .lam) (.cons (by simp [Quan.live]) (.cons (fun _ => .lam) .nil)))))
  have step : Eval bk (spine (Ref "IO.bind") args) (App Q1 (App Q0 (Lam Q0 (Lam Q1 f)) ty)
      (bindK (Lam Q1 g) ty (Lam Q1 k))) :=
    reduce (checkedBody ok (body := bindBody) (by exact List.mem_cons_self)) vals rfl
  have p := Reached.next h step
  have q := Reached.next p (.app_f (.beta (p := Q0) (q := Q0) rfl (by simp [Quan.live]) (by simp)))
  exact .next q (.beta (p := Q1) (q := Q1) rfl (fun _ => .lam) (by simp))

private theorem partialCall {name : String} {body : Term} {args : List Arg}
    (h : (bk.get name).map Def.v = some body) (vs : Values bk args)
    (w : walk body [] args = .needsMore) : Value bk (spine (Ref name) args) := by
  obtain ⟨d,get,rfl⟩ := Option.map_eq_some_iff.mp h
  exact .call get vs (walk_sound (o := none) w)

def query (j a b : Nat) (data : List Nat) : Query :=
  ⟨u32Term j,u32Term a,u32Term b,u32Term 0,u32Term 0,listTerm data⟩

private theorem linuxArgs {j a b : Nat} {t ty k x : Term} (ok : checks bk = true)
    (proto : Protocol.checks bk = true) (job : j ∈ literals) (arg : b ∈ literals)
    (ha : Reached bk x (u32Term a))
    (h : Reached bk t (spine (Ref "io.linux") [(Q1,lit j),(Q1,x),(Q1,lit b),(Q1,lit 0),
      (Q1,lit 0),(Q1,listTerm []),(Q0,ty),(Q1,k)])) :
    Reached bk t (spine (Ref "io.linux") ((query j a b []).args ty k)) := by
  have g := lookupBody proto (name := "io.linux") (body := linuxBody) List.mem_cons_self
  have p := partialCall g (args := []) .nil rfl
  have q := partialCall g (args := [(Q1,u32Term j)]) (.cons (fun _ => numValue _) .nil) rfl
  have r := partialCall g (args := [(Q1,u32Term j),(Q1,u32Term a)])
    (.cons (fun _ => numValue _) (.cons (fun _ => numValue _) .nil)) rfl
  have s := partialCall g (args := [(Q1,u32Term j),(Q1,u32Term a),(Q1,u32Term b)])
    (.cons (fun _ => numValue _) (.cons (fun _ => numValue _) (.cons (fun _ => numValue _) .nil))) rfl
  have v := partialCall g (args := [(Q1,u32Term j),(Q1,u32Term a),(Q1,u32Term b),(Q1,u32Term 0)])
    (.cons (fun _ => numValue _) (.cons (fun _ => numValue _) (.cons (fun _ => numValue _)
      (.cons (fun _ => numValue _) .nil)))) rfl
  have zero := literal ok (n := 0) (by decide)
  have h1 := Reached.next h (.app_f (.app_f (.app_f (.app_f (.app_f (.app_f (.app_f
    (.app_x p rfl (literal ok job)))))))))
  have h2 : Reached bk t (spine (Ref "io.linux") [(Q1,u32Term j),(Q1,u32Term a),(Q1,lit b),
      (Q1,lit 0),(Q1,lit 0),(Q1,listTerm []),(Q0,ty),(Q1,k)]) := by
    generalize u32Term a = y at ha ⊢
    clear r s v
    induction ha with
    | initial => exact h1
    | next _ e ih => exact .next ih (.app_f (.app_f (.app_f (.app_f (.app_f (.app_f (.app_x q rfl e)))))))
  have h3 := Reached.next h2 (.app_f (.app_f (.app_f (.app_f (.app_f (.app_x r rfl (literal ok arg)))))))
  have h4 := Reached.next h3 (.app_f (.app_f (.app_f (.app_f (.app_x s rfl zero)))))
  exact .next h4 (.app_f (.app_f (.app_f (.app_x v rfl zero))))

private def target (body : Term) (args : List Arg) :=
  match walk body [] args with
  | .reaches t => some t
  | _ => none

private theorem unfolded {body : Term} {name : String} {args : List Arg}
    (h : (bk.get name).map Def.v = some body) (vs : Values bk args)
    (w : (target body args).isSome = true) :
    Reached bk (spine (Ref name) args) ((target body args).get w) := by
  apply Reached.next .initial
  apply reduce h vs
  generalize eq : target body args = x at *
  cases x with
  | none => contradiction
  | some t =>
    unfold target at eq
    split at eq <;> simp_all

def invokeTerm (t ty k : Term) := App Q1 (App Q0 t ty) (Lam Q1 k)

theorem workers_kernel (ok : checks bk = true) (proto : Protocol.checks bk = true) (k : Term) :
    ∃ body, Reached bk (invokeTerm (Ref "io.thread__count") unit k)
      (spine (Ref "io.linux") ((query 0 1 0 []).args unit (Lam Q1 body))) := by
  have h := unfolded (checkedBody ok (name := "io.thread__count") (body := workersBody) (by decide))
    (args := [(Q0,unit),(Q1,Lam Q1 k)]) (.cons (by simp [Quan.live]) (.cons (fun _ => .lam) .nil)) rfl
  have e := bound ok h
  exact ⟨_, linuxArgs (j := 0) (a := 1) (b := 0) ok proto (by decide) (by decide)
    (.next .initial (literal ok (by decide))) e⟩

theorem entropy_kernel (ok : checks bk = true) (proto : Protocol.checks bk = true) (k : Term) :
    ∃ body, Reached bk (invokeTerm (Ref "io.random__u32") unit k)
      (spine (Ref "io.linux") ((query 10 0 4 []).args unit (Lam Q1 body))) := by
  have h := unfolded (checkedBody ok (name := "io.random__u32") (body := randomBody) (by decide))
    (args := [(Q0,unit),(Q1,Lam Q1 k)]) (.cons (by simp [Quan.live]) (.cons (fun _ => .lam) .nil)) rfl
  have e := bound ok h
  exact ⟨_, linuxArgs (j := 10) (a := 0) (b := 4) ok proto (by decide) (by decide)
    (.next .initial (literal ok (by decide))) e⟩

theorem sleep_kernel (ok : checks bk = true) (proto : Protocol.checks bk = true) (ms : Nat) (k : Term) :
    ∃ body, Reached bk (invokeTerm (call "io.sleep" (u32Term ms)) unit k)
      (spine (Ref "io.linux") ((query 1 1 0 []).args unit (Lam Q1 body))) := by
  have h := unfolded (checkedBody ok (name := "io.sleep") (body := sleepBody) (by decide))
    (args := [(Q1,u32Term ms),(Q0,unit),(Q1,Lam Q1 k)])
    (.cons (fun _ => numValue _) (.cons (by simp [Quan.live]) (.cons (fun _ => .lam) .nil))) rfl
  have e := bound ok h
  have clock := checkedBody ok (name := "io.clock") (body := clockBody) (by decide)
  have one := literal ok (n := 1) (by decide)
  have a := Reached.next e (.app_f (.app_f (.app_x (partialCall clock (args := []) .nil rfl) rfl one)))
  have b := follow a (unfolded clock (args := [(Q1,u32Term 1),(Q0,unit),(Q1,Lam Q1 _)])
    (.cons (fun _ => numValue _) (.cons (by simp [Quan.live]) (.cons (fun _ => .lam) .nil))) rfl)
  have c := bound ok b
  exact ⟨_, linuxArgs (j := 1) (a := 1) (b := 0) ok proto (by decide) (by decide) .initial c⟩

private theorem exchange {t t' : Term} {j a b : Nat} (proto : Protocol.checks bk = true)
    (enter : Eval bk t t')
    (sent : ∃ body, Reached bk t' (spine (Ref "io.linux") ((query j a b []).args unit (Lam Q1 body)))) :
    ∃ body, ∀ r : Protocol.Result, Driver bk (finish t) [(query j a b [],r)] (finish (inst body r.box)) := by
  obtain ⟨body,s⟩ := sent
  refine ⟨body, fun r => Protocol.trace proto (.ask (follow (.next .initial enter) s) ?_
    (.stop (.next .initial (.beta rfl (fun _ => boxedValue r) (by simp)))))⟩
  exact .cons (fun _ => numValue _) (.cons (fun _ => numValue _) (.cons (fun _ => numValue _)
    (.cons (fun _ => numValue _) (.cons (fun _ => numValue _) (.cons (fun _ => dataValue _)
      (.cons (by simp [Quan.live]) (.cons (fun _ => .lam) .nil)))))))

theorem workers_driver (ok : checks bk = true) (proto : Protocol.checks bk = true) {d : Def}
    (linked : bk.get "IO.thread__count" = some d) (k : Term) :
    ∃ body, ∀ r : Protocol.Result, Driver bk (finish (invokeTerm (Ref "IO.thread__count") unit k))
      [(query 0 1 0 [],r)] (finish (inst body r.box)) :=
  exchange proto (.app_f (.app_f (alias ok (name := "thread__count") (by decide) linked)))
    (workers_kernel ok proto k)

theorem random_driver (ok : checks bk = true) (proto : Protocol.checks bk = true) {d : Def}
    (linked : bk.get "IO.random__u32" = some d) (k : Term) :
    ∃ body, ∀ r : Protocol.Result, Driver bk (finish (invokeTerm (Ref "IO.random__u32") unit k))
      [(query 10 0 4 [],r)] (finish (inst body r.box)) :=
  exchange proto (.app_f (.app_f (alias ok (name := "random__u32") (by decide) linked)))
    (entropy_kernel ok proto k)

theorem sleep_driver (ok : checks bk = true) (proto : Protocol.checks bk = true) {d : Def}
    (linked : bk.get "IO.sleep" = some d) (ms : Nat) (k : Term) :
    ∃ body, ∀ r : Protocol.Result, Driver bk (finish (invokeTerm (call "IO.sleep" (u32Term ms)) unit k))
      [(query 1 1 0 [],r)] (finish (inst body r.box)) :=
  exchange proto (.app_f (.app_f (.app_f (alias ok (name := "sleep") (by decide) linked))))
    (sleep_kernel ok proto ms k)

end Primitives
