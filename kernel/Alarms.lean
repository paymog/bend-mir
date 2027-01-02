import Tasks

namespace Alarms
open Term Quan Numeric Evaluation Protocol Tasks

abbrev tuple := two "Tuple"
abbrev cut := two "Cut"
abbrev flag (b : Bool) := nilTag (if b then "True" else "False")
def pending (id stamp k : Term) := Tup Q1 (Lab "Pending") (Tup Q1 id (Tup Q1 stamp (Tup Q1 k (Lab "()"))))

def choose (yes no : Term) := Prj (Mat "True" (Mat "()" yes Efq) (Mat "False" (Mat "()" no Efq) Efq))
def wrap (k item : Term) := Lam Q0 (Lam Q1 (App Q1 (App Q0
  (App Q1 (call "io.timeout__waiter" k) item) (Var 1)) (Lam Q1 (App Q1 (Var 1) (Var 0)))))
def later (k item : Term) := wrap (ren Nat.succ (ren Nat.succ k)) (ren Nat.succ (ren Nat.succ item))

def pop (n : Nat) (t : Term) := Nat.repeat (Lam Q1) n (Prj (Mat "Tuple" (pairCase t) Efq))
def receiver := choose
  (pop 3 (tuple (Var 1) (cons "Some" (wrap (Var 4) (nilTag "None")))))
  (pop 3 (tuple (cell (pending (Var 4) (Var 3) (Var 2)) (Var 1)) (Var 0)))
def sender := choose
  (pop 4 (tuple (Var 1) (cons "Some" (wrap (Var 4) (cons "Some" (Var 7))))))
  (pop 4 (tuple (cell (two "Sender" (Var 5) (pending (Var 4) (Var 3) (Var 2))) (Var 1)) (Var 0)))

def cutBody := Prj (Mat "True" (Mat "()" (Lam Q1 (Prj (Mat "Cut"
  (Prj (Prj (Mat "False" (Mat "()" (backCase (cut (flag true) (Var 0))) Efq)
    (Lam Q1 (Lam Q1 (backCase (cut (Tup Q1 (Var 2) (Var 1)) (cell (Var 3) (Var 0))))))))) Efq))) Efq)
  (Lam Q1 (Lam Q1 (Lam Q1 (Prj (Mat "Cut" (pairCase (cut (Var 1) (cell (Var 2) (Var 0)))) Efq))))))

def resume (k result : Term) := Lam Q0 (Lam Q1 (App Q1 (App Q0
  (App Q1 k (two "Answered" (flag true) result)) (Var 1)) (Lam Q1 (App Q1 (Var 1) (Var 0)))))
def timeoutBody := Prj (Mat "Wake" (Prj (Lam Q1 (Mat "()" (Lam Q1 (resume (Var 3) (Var 2))) Efq))) Efq)

def entries := [("io.timeout__waiter", timeoutBody), ("io.pop__sender", sender), ("io.pop__receiver", receiver), ("io.cut__timer", cutBody)]
def checks (bk : Book) := entries.all fun (k,t) => decide ((bk.get k).map Def.v = some t)
variable {bk : Book} {id stamp k item tail task : Term}

theorem lookup (ok : checks bk = true) {k : String} {t : Term} (mem : (k,t) ∈ entries) :
    (bk.get k).map Def.v = some t := of_decide_eq_true (List.all_eq_true.mp ok _ mem)

attribute [local simp] entries

theorem flagValue (b : Bool) : Value bk (flag b) := .tup (fun _ => .lab) .lab

theorem timeout (ok : checks bk = true) (v : Value bk k) (x : Value bk item) (R : Term) (w : Value bk task) :
    Eval bk (spine (Ref "io.timeout__waiter") [(Q1,cons "Wake" k),(Q1,item),(Q0,R),(Q1,task)])
      (App Q1 (App Q0 (App Q1 k (two "Answered" (flag true) item)) R)
        (Lam Q1 (App Q1 (ren Nat.succ task) (Var 0)))) :=
  reduce (lookup ok (t := timeoutBody) (by simp))
    (.cons (fun _ => .tup (fun _ => .lab) (.tup (fun _ => v) .lab))
      (.cons (fun _ => x) (.cons (by simp [Quan.live]) (.cons (fun _ => w) .nil)))) rfl

theorem receive (ok : checks bk = true) (hit : Bool) (i : Value bk id) (s : Value bk stamp) (v : Value bk k)
    (tl : Value bk tail) (w : Value bk task) :
    Eval bk (spine (Ref "io.pop__receiver") [(Q1,flag hit),(Q1,id),(Q1,stamp),(Q1,k),(Q1,tuple tail task)])
      (if hit then tuple tail (cons "Some" (later k (nilTag "None"))) else tuple (cell (pending id stamp k) tail) task) := by
  apply reduce (lookup ok (t := receiver) (by simp))
    (.cons (fun _ => flagValue hit) (.cons (fun _ => i) (.cons (fun _ => s)
      (.cons (fun _ => v) (.cons (fun _ => twoValue _ tl w) .nil)))))
  cases hit <;> rfl

theorem send (ok : checks bk = true) (hit : Bool) (x : Value bk item) (i : Value bk id) (s : Value bk stamp) (v : Value bk k)
    (tl : Value bk tail) (w : Value bk task) :
    Eval bk (spine (Ref "io.pop__sender") [(Q1,flag hit),(Q1,item),(Q1,id),(Q1,stamp),(Q1,k),(Q1,tuple tail task)])
      (if hit then tuple tail (cons "Some" (later k (cons "Some" item))) else tuple (cell (two "Sender" item (pending id stamp k)) tail) task) := by
  apply reduce (lookup ok (t := sender) (by simp))
    (.cons (fun _ => flagValue hit) (.cons (fun _ => x) (.cons (fun _ => i) (.cons (fun _ => s)
      (.cons (fun _ => v) (.cons (fun _ => twoValue _ tl w) .nil))))))
  cases hit <;> rfl

theorem cancel (ok : checks bk = true) (hit removed : Bool) (v : Value bk task) (tl : Value bk tail) :
    Eval bk (spine (Ref "io.cut__timer") [(Q1,flag hit),(Q1,task),(Q1,cut (flag removed) tail)])
      (if hit && !removed then cut (flag true) tail else cut (flag removed) (cell task tail)) := by
  apply reduce (lookup ok (t := cutBody) (by simp))
    (.cons (fun _ => flagValue hit) (.cons (fun _ => v) (.cons (fun _ => twoValue _ (flagValue removed) tl) .nil)))
  cases hit <;> cases removed <;> rfl


-- A stop flag suppresses the tail scan only in forward storage.
def scan (p : Term → Bool) (front : Bool) : List Term → Bool → Bool × List Term
  | xs, true => (false, xs)
  | [], false => (false, [])
  | x::xs, false =>
    let r := scan p front xs (front && p x)
    if p x && !r.1 then (true, r.2) else (r.1, x :: r.2)

theorem forward (p : Term → Bool) (xs : List Term) :
    scan p true xs false = (xs.any p, xs.eraseP p) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [scan, h, ih, List.eraseP]

theorem backward (p : Term → Bool) (xs : List Term) :
    scan p false xs false = (xs.reverse.any p, (xs.reverse.eraseP p).reverse) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [scan, Bool.false_and, ih, List.reverse_cons, List.eraseP_append, List.any_append]
    cases a : xs.reverse.any p with
    | false =>
      rw [List.eraseP_of_forall_not (List.any_eq_false.mp a)]
      cases h : p x <;> simp [List.eraseP, h]
    | true => simp

def remove (p : Term → Bool) (f b : List Term) :=
  let (found, front) := scan p true f false
  (front, if found then b else (scan p false b false).2)

theorem fifo_cancel (p : Term → Bool) (f b : List Term) :
    order (remove p f b).1 (remove p f b).2 = (order f b).eraseP p := by
  rw [remove, forward, backward]
  cases a : f.any p <;> simp [order, List.eraseP_append, a]
  simpa using List.any_eq_false.mp a

abbrev report (r : Bool × List Term) := cut (flag r.1) (items r.2)

theorem scanned (ok : checks bk = true) (p : Term → Bool) (front : Bool) (x : Term) (xs : List Term)
    (v : Value bk x) (vs : AllValues bk xs) :
    Eval bk (spine (Ref "io.cut__timer") [(Q1,flag (p x)), (Q1,x),
      (Q1,report (scan p front xs (front && p x)))]) (report (scan p front (x :: xs) false)) := by
  have sub : ∀ (l : List Term) (d : Bool), (scan p front l d).2 ⊆ l := by
    intro l
    induction l with
    | nil => intro d; cases d <;> simp [scan]
    | cons y ys ih =>
      intro d
      cases d with
      | true => simp [scan]
      | false =>
        have t := ih (front && p y)
        rw [scan]
        dsimp only
        split
        · exact List.subset_cons_of_subset _ t
        · exact List.cons_subset_cons _ t
  have tv := itemsValue (xs := (scan p front xs (front && p x)).2) (bk := bk)
    (fun y hy => vs y (sub xs _ hy))
  have h := cancel ok (p x) (scan p front xs (front && p x)).1 v tv
  conv => rhs; arg 1; rw [scan]; dsimp only
  split
  · rename_i e; rw [ite_eq_left e] at h; exact h
  · rename_i e; rw [ite_eq_right e] at h; exact h

end Alarms
