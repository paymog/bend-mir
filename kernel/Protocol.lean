import Responses

namespace Protocol
open Term Quan Numeric Evaluation Responses
variable {bk : Book} {t u v k : Term}

abbrev call (name : String) (arg : Term) := App Q1 (Ref name) arg
abbrev finish := call "io.finish"
abbrev answer := call "io.answer"
abbrev exit (code : Term) := cons "Exit" code
abbrev halt (code message : Term) := Tup Q1 (Lab "Halt") (Tup Q1 code (Tup Q1 message (Lab "()")))
abbrev tell (data cont : Term) := App Q1 (call "io.tell" data) cont
abbrev acknowledged (code : Term) := Lam Q1 (App Q1 (call "io.ack" (ren Nat.succ code)) (Var 0))
abbrev status := call "io.status"
abbrev diagnostic (message : Term) := App Q1 (call "io.utf8" message) (Ref "io.line")

def linuxBody := Lam Q1 (Lam Q1 (Lam Q1 (Lam Q1 (Lam Q1 (Lam Q1 (Lam Q0 (Lam Q1
  (request (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (answer (Var 0))))))))))

def answerBody := Lam Q1 (Prj (Lam Q1 (Prj (Lam Q1 (Lam Q1
  (finish (App Q1 (Var 3) (Tup Q1 (Lab "Reply") (Tup Q1 (Var 2) (Tup Q1 (Var 1) (Tup Q1 (Var 0) (Lab "()"))))))))))))

def finishBody := Prj (Mat "Emit" (Lam Q1 (exit (Ref "io.zero")))
  (Mat "Exit" (Prj (Lam Q1 (Lam Q1 (status (Var 1)))))
    (Mat "Halt" (Prj (Lam Q1 (Prj (Lam Q1 (Lam Q1
      (tell (diagnostic (Var 1)) (Lam Q1 (App Q1 (call "io.ack" (Var 3)) (Var 0)))))))))
      (Lam Q1 (Lam Q1 (Tup Q1 (Var 1) (Var 0)))))))

def tellBody := Lam Q1 (Lam Q1 (request (Ref "io.zero") (Ref "io.second") (Ref "io.zero")
  (Ref "io.zero") (Ref "io.zero") (Var 1) (Var 0)))

def emitBody := Lam Q1 (cons "Emit" (Var 0))

def exitBody := Prj (Mat "True" (Lam Q1 (Lam Q1 (exit (Var 0))))
  (Mat "False" (Lam Q1 (Lam Q1 (tell (Ref "io.refusal") (Lam Q1 (exit (Ref "io.first")))))) Efq))

def checkCode (t : Term) := App Q1 (call "U32.is__lt" t) (Ref "io.statuses")
def dispatch (valid code : Term) := App Q1 (call "io.exit" valid) code
def statusBody := Lam Q2 (dispatch (checkCode (Var 0)) (Var 0))

def fork (child parent : Term) := Tup Q1 (Lab "io.fork") (Tup Q1 child (Tup Q1 parent (Lab "()")))
def doneTask := nilTag "io.done"
def launch (act : Term) := App Q1 (App Q0 act (Ref "Unit")) (Lam Q1 doneTask)
def spawnBody := Lam Q0 (Lam Q1 (Lam Q0 (Lam Q1 (fork (Lam Q1 (launch (Var 3)))
  (Lam Q1 (App Q1 (Var 1) (nilTag "Unit")))))))

def bodies : List (String × Term) :=
  [("io.linux", linuxBody), ("io.answer", answerBody), ("io.finish", finishBody), ("io.tell", tellBody),
   ("io.emit", emitBody), ("io.exit", exitBody), ("io.status", statusBody), ("io.zero", Ref "U32.lit0"),
   ("U32.lit0", u32Term 0), ("io.statuses", Ref "U32.lit256"), ("U32.lit256", u32Term 256),
   ("io.first", Ref "U32.lit1"), ("U32.lit1", u32Term 1), ("io.second", Ref "U32.lit2"), ("U32.lit2", u32Term 2), ("io.spawn", spawnBody)]

def checks (bk : Book) : Bool :=
  bodies.all fun (name, body) => decide ((bk.get name).map Def.v = some body)

theorem lookupBody (ok : checks bk = true) {name : String} {body : Term}
    (mem : (name, body) ∈ bodies) :
    (bk.get name).map Def.v = some body := of_decide_eq_true (List.all_eq_true.mp ok _ mem)

theorem reduce {name : String} {body : Term} {args : List Arg}
    (get : (bk.get name).map Def.v = some body) (vs : Values bk args)
    (w : walk body [] args = .reaches t) : Eval bk (spine (Ref name) args) t := by
  obtain ⟨d,g,rfl⟩ := Option.map_eq_some_iff.mp get
  exact .call g vs (walk_sound (o := some _) w)

attribute [local simp] bodies

theorem spawn (ok : checks bk = true) (A R : Term) (act : Value bk t) (parent : Value bk k) :
    Eval bk (spine (Ref "io.spawn") [(Q0,A),(Q1,t),(Q0,R),(Q1,k)])
      (fork (Lam Q1 (launch (ren Nat.succ t))) (Lam Q1 (App Q1 (ren Nat.succ k) (nilTag "Unit")))) := by
  refine reduce (lookupBody ok (body := spawnBody) (by simp))
    (.cons (by simp [Quan.live]) (.cons (fun _ => act) (.cons (by simp [Quan.live]) (.cons (fun _ => parent) .nil)))) ?_
  rfl

theorem finishFork (ok : checks bk = true) (h : Value bk (fork t u)) :
    Eval bk (finish (fork t u)) (fork t u) :=
  reduce (args := [(Q1,fork t u)]) (lookupBody ok (body := finishBody) (by simp)) (.cons (fun _ => h) .nil) rfl

theorem finishTask (ok : checks bk = true) : Eval bk (finish doneTask) doneTask :=
  reduce (args := [(Q1,doneTask)]) (lookupBody ok (body := finishBody) (by simp))
    (.cons (fun _ => .tup (fun _ => .lab) .lab) .nil) rfl

theorem emitCall (ok : checks bk = true) (h : Value bk t) :
    Eval bk (call "io.emit" t) (cons "Emit" t) :=
  reduce (args := [(Q1,t)]) (lookupBody ok (body := emitBody) (by simp)) (.cons (fun _ => h) .nil) rfl

theorem validate (ok : checks bk = true) (h : Value bk t) (data : Data t) :
    Eval bk (status t) (dispatch (checkCode t) t) := by
  refine reduce (args := [(Q1,t)]) (lookupBody ok (body := statusBody) (by simp)) (.cons (fun _ => h) .nil) ?_
  simp [statusBody, dispatch, checkCode, call, walk, accepts, Quan.live, data_iff.mpr data, sub, Env.sub, spine]

theorem validCode (ok : checks bk = true) (h : Value bk t) :
    Eval bk (dispatch (nilTag "True") t) (exit t) :=
  reduce (args := [(Q1,nilTag "True"),(Q1,t)]) (lookupBody ok (body := exitBody) (by simp))
    (.cons (fun _ => .tup (fun _ => .lab) .lab) (.cons (fun _ => h) .nil)) rfl

theorem invalidCode (ok : checks bk = true) (h : Value bk t) :
    Eval bk (dispatch (nilTag "False") t) (tell (Ref "io.refusal") (Lam Q1 (exit (Ref "io.first")))) :=
  reduce (args := [(Q1,nilTag "False"),(Q1,t)]) (lookupBody ok (body := exitBody) (by simp))
    (.cons (fun _ => .tup (fun _ => .lab) .lab) (.cons (fun _ => h) .nil)) rfl

theorem waiting (ok : checks bk = true) (vk : Value bk k) : Value bk (answer k) := by
  have get := lookupBody ok (name := "io.answer") (body := answerBody) (by simp)
  obtain ⟨d,g,e⟩ := Option.map_eq_some_iff.mp get
  refine Value.call (xs := [(Q1,k)]) g (.cons (fun _ => vk) .nil) ?_
  rw [e]; exact walk_sound (o := none) rfl

theorem finishing (ok : checks bk = true) : Value bk (Ref "io.finish") := by
  have get := lookupBody ok (name := "io.finish") (body := finishBody) (by simp)
  obtain ⟨d,g,e⟩ := Option.map_eq_some_iff.mp get
  refine Value.call (xs := []) g .nil ?_
  rw [e]; exact walk_sound (o := none) rfl

theorem emitStep (ok : checks bk = true) (h : Value bk t) :
    Eval bk (finish (cons "Emit" t)) (exit (Ref "io.zero")) := by
  exact reduce (args := [(Q1,cons "Emit" t)]) (lookupBody ok (body := finishBody) (by simp))
    (.cons (fun _ => .tup (fun _ => .lab) (.tup (fun _ => h) .lab)) .nil) rfl

theorem exitStep (ok : checks bk = true) (h : Value bk t) :
    Eval bk (finish (exit t)) (status t) := by
  exact reduce (args := [(Q1,exit t)]) (lookupBody ok (body := finishBody) (by simp))
    (.cons (fun _ => .tup (fun _ => .lab) (.tup (fun _ => h) .lab)) .nil) rfl

theorem haltStep (ok : checks bk = true) (h : Value bk t) (m : Value bk u) :
    Eval bk (finish (halt t u)) (tell (diagnostic u) (acknowledged t)) := by
  exact reduce (args := [(Q1,halt t u)]) (lookupBody ok (body := finishBody) (by simp))
    (.cons (fun _ => .tup (fun _ => .lab) (.tup (fun _ => h) (.tup (fun _ => m) .lab))) .nil) rfl

theorem stderr (ok : checks bk = true) (data : Value bk t) (cont : Value bk k) :
    Eval bk (tell t k) (request (Ref "io.zero") (Ref "io.second") (Ref "io.zero") (Ref "io.zero") (Ref "io.zero") t k) := by
  exact reduce (args := [(Q1,t),(Q1,k)]) (lookupBody ok (body := tellBody) (by simp))
    (.cons (fun _ => data) (.cons (fun _ => cont) .nil)) rfl

structure Query where
  job : Term
  a : Term
  b : Term
  c : Term
  d : Term
  data : Term

def Query.args (q : Query) (ty k : Term) : List Arg :=
  [(Q1,q.job),(Q1,q.a),(Q1,q.b),(Q1,q.c),(Q1,q.d),(Q1,q.data),(Q0,ty),(Q1,k)]

def Query.packet (q : Query) (k : Term) := request q.job q.a q.b q.c q.d q.data (answer k)

theorem submit (ok : checks bk = true) (q : Query) (ty : Term) (args : Values bk (q.args ty k)) :
    Eval bk (spine (Ref "io.linux") (q.args ty k)) (q.packet k) := by
  exact reduce (lookupBody ok (body := linuxBody) (by simp)) args rfl

theorem forward (ok : checks bk = true) (q : Query) (h : Value bk (q.packet k)) :
    Eval bk (finish (q.packet k)) (q.packet k) := by
  exact reduce (args := [(Q1,q.packet k)]) (lookupBody ok (body := finishBody) (by simp))
    (.cons (fun _ => h) .nil) rfl

structure Result where
  error : Nat
  value : Nat
  data : List Nat

def Result.raw (r : Result) := reply r.error r.value r.data
def Result.box (r : Result) := Tup Q1 (Lab "Reply") (Tup Q1 (u32Term r.error)
  (Tup Q1 (u32Term r.value) (Tup Q1 (listTerm r.data) (Lab "()"))))

theorem wordValue (bits : List Bool) : Value bk (wordOf bits) := by
  induction bits with
  | nil => exact .tup (fun _ => .lab) .lab
  | cons b bs ih => exact .tup (fun _ => .lab) (.tup (fun _ => .tup (fun _ => .lab) .lab) (.tup (fun _ => ih) .lab))

theorem numValue (x : Nat) : Value bk (u32Term x) := .tup (fun _ => .lab) (.tup (fun _ => wordValue _) .lab)

theorem dataValue (xs : List Nat) : Value bk (listTerm xs) := by
  induction xs with
  | nil => exact .tup (fun _ => .lab) .lab
  | cons x xs ih => exact .tup (fun _ => .lab) (.tup (fun _ => numValue x) (.tup (fun _ => ih) .lab))

theorem replyStep (ok : checks bk = true) (r : Result) (vk : Value bk k) :
    Eval bk (App Q1 (answer k) r.raw) (finish (App Q1 k r.box)) := by
  have rawValue : Value bk r.raw := .tup (fun _ => numValue _) (.tup (fun _ => numValue _) (dataValue _))
  exact reduce (args := [(Q1,k),(Q1,r.raw)]) (lookupBody ok (body := answerBody) (by simp))
    (.cons (fun _ => vk) (.cons (fun _ => rawValue) .nil)) rfl

-- The host applies the parked continuation to a boxed reply. The driver passes a raw pair instead.
inductive Host (bk : Book) : Term → List (Query × Result) → Term → Prop
  | stop {t u : Term} : Reached bk t u → Host bk t [] u
  | ask {t k u ty : Term} {q : Query} {r : Result} {rest} :
      Reached bk t (spine (Ref "io.linux") (q.args ty k)) → Values bk (q.args ty k) →
      Host bk (App Q1 k r.box) rest u → Host bk t ((q,r) :: rest) u

inductive Driver (bk : Book) : Term → List (Query × Result) → Term → Prop
  | stop {t u : Term} : Reached bk t u → Driver bk t [] u
  | ask {t k u : Term} {q : Query} {r : Result} {rest} : Reached bk t (q.packet k) → Value bk (q.packet k) →
      Driver bk (App Q1 (answer k) r.raw) rest u → Driver bk t ((q,r) :: rest) u

theorem underFinish (ok : checks bk = true) (h : Reached bk t u) : Reached bk (finish t) (finish u) := by
  induction h with
  | initial => exact .initial
  | next _ e ih => exact .next ih (.app_x (finishing ok) rfl e)

theorem follow (h : Reached bk t u) (s : Reached bk u v) : Reached bk t v := by
  induction s with
  | initial => exact h
  | next _ e ih => exact .next ih e

theorem packetValue (ok : checks bk = true) {q : Query} {ty : Term} (args : Values bk (q.args ty k)) :
    Value bk (q.packet k) ∧ Value bk k := by
  cases args with | cons job tail =>
  cases tail with | cons a tail =>
  cases tail with | cons b tail =>
  cases tail with | cons c tail =>
  cases tail with | cons d tail =>
  cases tail with | cons data tail =>
  cases tail with | cons _ tail =>
  cases tail with | cons vk _ =>
  exact ⟨.tup (fun _ => .lab) (.tup job (.tup a (.tup b (.tup c (.tup d (.tup data
    (.tup (fun _ => waiting ok (vk rfl)) .lab))))))), vk rfl⟩

theorem trace {events} (ok : checks bk = true) (host : Host bk t events u) : Driver bk (finish t) events (finish u) := by
  suffices ∀ x, Reached bk x (finish t) → Driver bk x events (finish u) from this _ .initial
  induction host with
  | stop h => exact fun _ s => .stop (follow s (underFinish ok h))
  | @ask t k u ty q r rest h args _ ih =>
    intro x s
    have ⟨packet,vk⟩ := packetValue ok args
    have sent := Reached.next h (submit ok q ty args)
    exact .ask (.next (follow s (underFinish ok sent)) (forward ok q packet)) packet
      (ih _ (.next .initial (replyStep ok r vk)))

theorem appendStep {events} (d : Driver bk t events u) (e : Eval bk u v) : Driver bk t events v := by
  induction d with
  | stop h => exact .stop (.next h e)
  | ask h p _ ih => exact .ask h p (ih e)

theorem normalExit {events} (ok : checks bk = true) (host : Host bk t events (cons "Emit" u))
    (h : Value bk u) : Driver bk (finish t) events (exit (u32Term 0)) := by
  have d := appendStep (trace ok host) (emitStep ok h)
  have zero : Eval bk (Ref "io.zero") (Ref "U32.lit0") :=
    reduce (args := []) (lookupBody ok (body := Ref "U32.lit0") (by simp)) .nil rfl
  have lit : Eval bk (Ref "U32.lit0") (u32Term 0) :=
    reduce (args := []) (lookupBody ok (body := u32Term 0) (by simp)) .nil rfl
  exact appendStep (appendStep d (.tup_b (fun _ => .lab) (.tup_a rfl zero)))
    (.tup_b (fun _ => .lab) (.tup_a rfl lit))

end Protocol
