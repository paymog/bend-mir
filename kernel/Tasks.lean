import Protocol

namespace Tasks
open Term Quan Evaluation Protocol Numeric

variable {bk : Book} {x y : Term} {xs ys : List Term}

def two (tag : String) (a b : Term) := Tup Q1 (Lab tag) (Tup Q1 a (Tup Q1 b (Lab "()")))
abbrev queue := two "DriverQueue"
abbrev cell := two "Con"
def found (task q : Term) := cons "Some" (two "Tuple" task q)
def items : List Term → Term
  | [] => nilTag "Nil"
  | t :: ts => cell t (items ts)

def pairCase (t : Term) := Prj (Lam Q1 (Prj (Lam Q1 (Mat "()" t Efq))))
def listCase (n c : Term) := Prj (Mat "Nil" (Mat "()" n Efq) (Mat "Con" (pairCase c) Efq))
def appendBody := Prj (Mat "DriverQueue" (pairCase (Lam Q1 (queue (Var 2) (cell (Var 0) (Var 1))))) Efq)
def takeBody := listCase (nilTag "None") (found (Var 1) (queue (Var 0) (nilTag "Nil")))
def rev (t : Term) := App Q1 (App Q0 (App Q0 (Ref "List.reverse") (Lab "Q1")) (Ref "DriverTask")) t
def go (q ty t acc : Term) := App Q1 (App Q1 (App Q0 (App Q0 (Ref "List.reverse.go") q) ty) t) acc
def revBody := Lam Q0 (Lam Q0 (Lam Q1 (go (Var 2) (Var 1) (Var 0) (nilTag "Nil"))))
def goBody := Lam Q0 (Lam Q0 (listCase (Lam Q1 (Var 0))
  (Lam Q1 (go (Var 4) (Var 3) (Var 1) (cell (Var 2) (Var 0))))))
def backCase (t : Term) := Prj (Lam Q1 (Mat "()" t Efq))
def nextBody := Prj (Mat "DriverQueue" (Prj (listCase
  (backCase (call "io.take__task" (rev (Var 0)))) (backCase (found (Var 2) (queue (Var 1) (Var 0)))))) Efq)

def unpack : Nat → Term → Term
  | 0, t => Lam Q1 t
  | n+1, t => Prj (Lam Q1 (unpack n t))

def rawBody := Lam Q1 (Prj (Mat "Reply" (unpack 3 (Lam Q0 (Lam Q1
  (App Q1 (Var 6) (Tup Q1 (Var 5) (Tup Q1 (Var 4) (Var 3))))))) Efq))
def taskBody := Lam Q1 (Lam Q0 (Lam Q1 (App Q1 (Var 2) (nilTag "Unit"))))
def viewBody := Lam Q1 (call "io.action" (launch (Var 0)))
def forked (a b : Term) := two "Forked" (call "io.task" a) (call "io.task" b)
def requesting (q : Query) (k : Term) := Tup Q1 (Lab "Requesting") (Tup Q1 q.job (Tup Q1 q.a
  (Tup Q1 q.b (Tup Q1 q.c (Tup Q1 q.d (Tup Q1 q.data (Tup Q1 (cons "ResumeTask"
    (call "io.continue" k)) (Lab "()"))))))))
def actionBody := Prj (Mat "io.mail" (unpack 1 (cons "Mailing" (Var 1))) (Mat "Emit" (Lam Q1 (nilTag "Finished"))
  (Mat "io.done" (Lam Q1 (nilTag "Finished"))
  (Mat "Exit" (unpack 1 (cons "Exiting" (Var 1)))
  (Mat "Halt" (unpack 2 (two "Failed" (Var 2) (Var 1)))
  (Mat "io.fork" (unpack 2 (forked (Var 2) (Var 1)))
  (Mat "io.linux" (unpack 7 (requesting ⟨Var 7,Var 6,Var 5,Var 4,Var 3,Var 2⟩ (Var 1))) Efq)))))))

def work (t : Term) := cons "RunTask" (Lam Q0 (Lam Q1 (App Q1 (App Q0 t (Var 1))
  (Lam Q1 (App Q1 (Var 1) (Var 0))))))
def place (t : Term) := Prj (Mat "DriverQueue" (pairCase (Lam Q1 t)) Efq)
def continueBody := Prj (Mat "Zero" (Mat "()" (place (two "Tuple" (width 63)
  (queue (Var 2) (cell (work (Var 2)) (Var 1))))) Efq)
  (Mat "Succ" (Prj (Lam Q1 (Mat "()" (place (two "Tuple" (Var 3)
    (queue (cell (work (Var 2)) (Var 2)) (Var 1)))) Efq))) Efq))

def deliver (id value k : Term) := Tup Q1 (Lab "Deliver") (Tup Q1 id (Tup Q1 value (Tup Q1 k (Lab "()"))))
def callback (k : Term) := Lam Q1 (Lam Q0 (Lam Q1 (App Q1 k (Var 2))))
def mail (q : Term) := Lam Q0 (Lam Q1 (cons "io.mail" q))
def putBody := Lam Q1 (Lam Q1 (mail (deliver (Var 3) (Var 2) (callback (Var 3)))))
def getBody := Lam Q1 (mail (two "Receive" (Var 2) (callback (Var 3))))
def allocateBody := Lam Q0 (Lam Q1 (mail (two "Allocate" (Var 2) (callback (Var 3)))))
def shutBody := Lam Q0 (Lam Q1 (mail (two "Shut" (Var 2)
  (Lam Q0 (Lam Q1 (App Q1 (Var 2) (nilTag "Unit")))))))

def timed (id item ms k : Term) := Tup Q1 (Lab "Timed")
  (Tup Q1 id (Tup Q1 item (Tup Q1 ms (Tup Q1 k (Lab "()")))))
def timedBody := Lam Q1 (Lam Q1 (Lam Q1 (mail (timed (Var 4) (Var 3) (Var 2) (callback (Var 3))))))

def entries := [("io.mail__timed",timedBody),
  ("io.mail__put",putBody), ("io.mail__get",getBody), ("io.allocate",allocateBody), ("io.shut",shutBody),
  ("io.enqueue",appendBody), ("io.take__task",takeBody), ("io.next__task",nextBody),
  ("List.reverse",revBody), ("List.reverse.go",goBody), ("io.task",taskBody), ("io.view",viewBody),
  ("io.action",actionBody), ("io.continue",rawBody), ("io.continue__task",continueBody)]

def checks (bk : Book) := entries.all fun (k,t) => decide ((bk.get k).map Def.v = some t)

theorem lookup (ok : checks bk = true) {k : String} {t : Term} (mem : (k,t) ∈ entries) :
    (bk.get k).map Def.v = some t := of_decide_eq_true (List.all_eq_true.mp ok _ mem)

attribute [local simp] entries

def AllValues (bk : Book) (ts : List Term) := ∀ a ∈ ts, Value bk a

theorem twoValue (k : String) (a : Value bk x) (b : Value bk y) : Value bk (two k x y) :=
  .tup (fun _ => .lab) (.tup (fun _ => a) (.tup (fun _ => b) .lab))

theorem itemsValue (h : AllValues bk xs) : Value bk (items xs) := by
  induction xs with
  | nil => exact .tup (fun _ => .lab) .lab
  | cons x xs ih => exact twoValue _ (h x (by simp)) (ih fun a ha => h a (by simp [ha]))

def fifo (front back : List Term) := queue (items front) (items back)
def order (front back : List Term) := front ++ back.reverse

theorem enqueue (ok : checks bk = true) (f : AllValues bk xs) (b : AllValues bk ys) (v : Value bk x) :
    Eval bk (App Q1 (call "io.enqueue" (fifo xs ys)) x) (fifo xs (x :: ys)) ∧
    order xs (x :: ys) = order xs ys ++ [x] := by
  refine ⟨?_, by simp [order]⟩
  exact reduce (args := [(Q1,fifo xs ys),(Q1,x)]) (lookup ok (t := appendBody) (by simp))
    (.cons (fun _ => twoValue _ (itemsValue f) (itemsValue b)) (.cons (fun _ => v) .nil)) rfl

def reverseAcc (ts acc : List Term) := go (Lab "Q1") (Ref "DriverTask") (items ts) (items acc)

theorem reversed (ok : checks bk = true) (f : AllValues bk xs) (b : AllValues bk ys) :
    Reached bk (reverseAcc xs ys) (items (xs.reverse ++ ys)) := by
  have args (u v : List Term) (hu : AllValues bk u) (hv : AllValues bk v) :
      Values bk [(Q0,Lab "Q1"),(Q0,Ref "DriverTask"),(Q1,items u),(Q1,items v)] :=
    .cons (by simp [Quan.live]) (.cons (by simp [Quan.live])
      (.cons (fun _ => itemsValue hu) (.cons (fun _ => itemsValue hv) .nil)))
  induction xs generalizing ys with
  | nil => exact .next .initial (reduce (lookup ok (t := goBody) (by simp)) (args [] ys f b) rfl)
  | cons x xs ih =>
    have one : Eval bk (reverseAcc (x::xs) ys) (reverseAcc xs (x::ys)) :=
      reduce (lookup ok (t := goBody) (by simp)) (args (x::xs) ys f b) rfl
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    apply follow (.next .initial one)
    apply ih (fun a ha => f a (by simp [ha]))
    intro a ha
    rcases List.mem_cons.mp ha with rfl|h
    · exact f _ (by simp)
    · exact b a h

theorem takeValue (ok : checks bk = true) : Value bk (Ref "io.take__task") := by
  have get := lookup ok (k := "io.take__task") (t := takeBody) (by simp)
  obtain ⟨d,g,e⟩ := Option.map_eq_some_iff.mp get
  refine Value.call (xs := []) g .nil ?_
  rw [e]; exact walk_sound (o := none) rfl

theorem underTake (ok : checks bk = true) (h : Reached bk x y) :
    Reached bk (call "io.take__task" x) (call "io.take__task" y) := by
  induction h with
  | initial => exact .initial
  | next _ e ih => exact .next ih (.app_x (takeValue ok) rfl e)

def pop (xs : List Term) := match xs with
  | [] => nilTag "None"
  | a::as => found a (fifo as [])

theorem take (ok : checks bk = true) (vs : AllValues bk xs) :
    Eval bk (call "io.take__task" (items xs)) (pop xs) := by
  refine reduce (args := [(Q1,items xs)]) (lookup ok (t := takeBody) (by simp))
    (.cons (fun _ => itemsValue vs) .nil) ?_
  cases xs <;> rfl

theorem rotate (ok : checks bk = true) (vs : AllValues bk ys) :
    Reached bk (call "io.next__task" (fifo [] ys)) (pop ys.reverse) := by
  have first : Eval bk (call "io.next__task" (fifo [] ys)) (call "io.take__task" (rev (items ys))) :=
    reduce (args := [(Q1,fifo [] ys)]) (lookup ok (t := nextBody) (by simp))
      (.cons (fun _ => twoValue _ (itemsValue (xs := []) (by simp [AllValues])) (itemsValue vs)) .nil) rfl
  have second : Eval bk (rev (items ys)) (reverseAcc ys []) :=
    reduce (args := [(Q0,Lab "Q1"),(Q0,Ref "DriverTask"),(Q1,items ys)]) (lookup ok (t := revBody) (by simp))
      (.cons (by simp [Quan.live]) (.cons (by simp [Quan.live]) (.cons (fun _ => itemsValue vs) .nil))) rfl
  have rest := reversed (ys := []) ok vs (by simp [AllValues])
  rw [List.append_nil] at rest
  exact .next (follow (.next .initial first) (underTake ok (follow (.next .initial second) rest)))
    (take ok (by simpa [AllValues] using vs))

inductive Dequeued (xs : List Term) : Term → Prop
  | empty : xs = [] → Dequeued xs (nilTag "None")
  | first (a : Term) (front back : List Term) : xs = a :: order front back →
      Dequeued xs (found a (fifo front back))

theorem dequeue (ok : checks bk = true) (f : AllValues bk xs) (b : AllValues bk ys) :
    ∃ result, Reached bk (call "io.next__task" (fifo xs ys)) result ∧ Dequeued (order xs ys) result := by
  cases xs with
  | nil =>
    refine ⟨_, rotate ok b, ?_⟩
    simp only [order, List.nil_append]
    cases ys.reverse with
    | nil => exact .empty rfl
    | cons a as => exact .first a as [] (by simp [order])
  | cons a as =>
    refine ⟨_, .next .initial ?_, .first a as ys rfl⟩
    exact reduce (args := [(Q1,fifo (a::as) ys)]) (lookup ok (t := nextBody) (by simp))
      (.cons (fun _ => twoValue _ (itemsValue f) (itemsValue b)) .nil) rfl

theorem view (ok : checks bk = true) (v : Value bk x) :
    Eval bk (call "io.view" x) (call "io.action" (launch x)) :=
  reduce (args := [(Q1,x)]) (lookup ok (t := viewBody) (by simp)) (.cons (fun _ => v) .nil) rfl

theorem finished (ok : checks bk = true) : Eval bk (call "io.action" doneTask) (nilTag "Finished") :=
  reduce (args := [(Q1,doneTask)]) (lookup ok (t := actionBody) (by simp))
    (.cons (fun _ => .tup (fun _ => .lab) .lab) .nil) rfl

theorem forkAction (ok : checks bk = true) (child : Value bk x) (parent : Value bk y) :
    Eval bk (call "io.action" (fork x y)) (forked x y) :=
  reduce (args := [(Q1,fork x y)]) (lookup ok (t := actionBody) (by simp))
    (.cons (fun _ => twoValue _ child parent) .nil) rfl

theorem startTask (ok : checks bk = true) (v : Value bk x) :
    Eval bk (launch (call "io.task" x)) (App Q1 x (nilTag "Unit")) :=
  reduce (args := [(Q1,x),(Q0,Ref "Unit"),(Q1,Lam Q1 doneTask)]) (lookup ok (t := taskBody) (by simp))
    (.cons (fun _ => v) (.cons (by simp [Quan.live]) (.cons (fun _ => .lam) .nil))) rfl

theorem linuxAction (ok : checks bk = true) (q : Query) (v : Value bk (q.packet x)) :
    Eval bk (call "io.action" (q.packet x)) (requesting q (answer x)) :=
  reduce (args := [(Q1,q.packet x)]) (lookup ok (t := actionBody) (by simp)) (.cons (fun _ => v) .nil) rfl

theorem unbox (ok : checks bk = true) (v : Value bk x) (r : Result) :
    Eval bk (launch (App Q1 (call "io.continue" x) r.box)) (App Q1 x r.raw) := by
  have box : Value bk r.box := .tup (fun _ => .lab) (.tup (fun _ => numValue _)
    (.tup (fun _ => numValue _) (.tup (fun _ => dataValue _) .lab)))
  exact reduce (args := [(Q1,x),(Q1,r.box),(Q0,Ref "Unit"),(Q1,Lam Q1 doneTask)])
    (lookup ok (t := rawBody) (by simp))
    (.cons (fun _ => v) (.cons (fun _ => box) (.cons (by simp [Quan.live]) (.cons (fun _ => .lam) .nil)))) rfl

def resumeAt (n : Nat) (front back : List Term) (task : Term) :=
  spine (Ref "io.continue__task") [(Q1,width n),(Q1,fifo front back),(Q1,task)]

def resumed (task : Term) := work (ren Nat.succ (ren Nat.succ task))

def scheduled (front back : List Term) (task : Term) : Nat → Term
  | 0 => two "Tuple" (width 63) (fifo front (resumed task :: back))
  | n+1 => two "Tuple" (width n) (fifo (resumed task :: front) back)

set_option maxRecDepth 4096 in
theorem quantum (ok : checks bk = true) (n : Nat) (f : AllValues bk xs) (b : AllValues bk ys) (v : Value bk x) :
    Eval bk (resumeAt n xs ys x) (scheduled xs ys x n) := by
  have natVal : Value bk (width n) := by
    induction n with
    | zero => exact .tup (fun _ => .lab) .lab
    | succ n ih => exact .tup (fun _ => .lab) (.tup (fun _ => ih) .lab)
  refine reduce (args := [(Q1,width n),(Q1,fifo xs ys),(Q1,x)]) (lookup ok (t := continueBody) (by simp))
    (.cons (fun _ => natVal) (.cons (fun _ => twoValue _ (itemsValue f) (itemsValue b)) (.cons (fun _ => v) .nil))) ?_
  cases n <;> rfl

theorem reply_preserved (ok : checks bk = true) (p : Protocol.checks bk = true)
    (v : Value bk x) (r : Result) :
    Reached bk (launch (App Q1 (call "io.continue" (answer x)) r.box))
      (finish (App Q1 x r.box)) :=
  .next (.next .initial (unbox ok (waiting p v) r)) (replyStep p r v)

theorem haltAction (ok : checks bk = true) (c : Value bk x) (m : Value bk y) :
    Eval bk (call "io.action" (halt x y)) (two "Failed" x y) :=
  reduce (args := [(Q1,halt x y)]) (lookup ok (t := actionBody) (by simp))
    (.cons (fun _ => twoValue _ c m) .nil) rfl

theorem exitAction (ok : checks bk = true) (c : Value bk x) :
    Eval bk (call "io.action" (exit x)) (cons "Exiting" x) :=
  reduce (args := [(Q1,exit x)]) (lookup ok (t := actionBody) (by simp))
    (.cons (fun _ => .tup (fun _ => .lab) (.tup (fun _ => c) .lab)) .nil) rfl

theorem mailAction (ok : checks bk = true) (v : Value bk x) :
    Eval bk (call "io.action" (cons "io.mail" x)) (cons "Mailing" x) :=
  reduce (args := [(Q1,cons "io.mail" x)]) (lookup ok (t := actionBody) (by simp))
    (.cons (fun _ => .tup (fun _ => .lab) (.tup (fun _ => v) .lab)) .nil) rfl

def lifted (k : Term) := callback (ren Nat.succ (ren Nat.succ (ren Nat.succ k)))

theorem send (ok : checks bk = true) (id : Value bk x) (item : Value bk y) {k R : Term} (c : Value bk k) :
    Eval bk (spine (Ref "io.mail__put") [(Q1,x),(Q1,y),(Q0,R),(Q1,k)])
      (cons "io.mail" (deliver x y (lifted k))) :=
  reduce (args := [(Q1,x),(Q1,y),(Q0,R),(Q1,k)]) (lookup ok (t := putBody) (by simp))
    (.cons (fun _ => id) (.cons (fun _ => item) (.cons (by simp [Quan.live]) (.cons (fun _ => c) .nil)))) rfl

theorem receive (ok : checks bk = true) (id : Value bk x) {k R : Term} (c : Value bk k) :
    Eval bk (spine (Ref "io.mail__get") [(Q1,x),(Q0,R),(Q1,k)])
      (cons "io.mail" (two "Receive" x (lifted k))) :=
  reduce (args := [(Q1,x),(Q0,R),(Q1,k)]) (lookup ok (t := getBody) (by simp))
    (.cons (fun _ => id) (.cons (by simp [Quan.live]) (.cons (fun _ => c) .nil))) rfl

theorem allocate (ok : checks bk = true) (room : Value bk x) {a k R : Term} (c : Value bk k) :
    Eval bk (spine (Ref "io.allocate") [(Q0,a),(Q1,x),(Q0,R),(Q1,k)])
      (cons "io.mail" (two "Allocate" x (lifted k))) :=
  reduce (args := [(Q0,a),(Q1,x),(Q0,R),(Q1,k)]) (lookup ok (t := allocateBody) (by simp))
    (.cons (by simp [Quan.live]) (.cons (fun _ => room) (.cons (by simp [Quan.live]) (.cons (fun _ => c) .nil)))) rfl

theorem shut (ok : checks bk = true) (id : Value bk x) {a k R : Term} (c : Value bk k) :
    Eval bk (spine (Ref "io.shut") [(Q0,a),(Q1,x),(Q0,R),(Q1,k)])
      (cons "io.mail" (two "Shut" x (Lam Q0 (Lam Q1 (App Q1 (ren Nat.succ (ren Nat.succ k)) (nilTag "Unit")))))) :=
  reduce (args := [(Q0,a),(Q1,x),(Q0,R),(Q1,k)]) (lookup ok (t := shutBody) (by simp))
    (.cons (by simp [Quan.live]) (.cons (fun _ => id) (.cons (by simp [Quan.live]) (.cons (fun _ => c) .nil)))) rfl

theorem timedRequest (ok : checks bk = true) (id : Value bk x) (item : Value bk y) {ms k R : Term}
    (duration : Value bk ms) (c : Value bk k) :
    Eval bk (spine (Ref "io.mail__timed") [(Q1,x),(Q1,y),(Q1,ms),(Q0,R),(Q1,k)])
      (cons "io.mail" (timed x y ms (lifted k))) :=
  reduce (args := [(Q1,x),(Q1,y),(Q1,ms),(Q0,R),(Q1,k)]) (lookup ok (t := timedBody) (by simp))
    (.cons (fun _ => id) (.cons (fun _ => item) (.cons (fun _ => duration)
      (.cons (by simp [Quan.live]) (.cons (fun _ => c) .nil))))) rfl

end Tasks
