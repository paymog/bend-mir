import Protocol

namespace Channels
open Term Quan Numeric Protocol

abbrev Types := List Term

def tag (i : Nat) := "channel." ++ toString i

def index (bk : Book) (a : Term) : StateM Types Nat := fun ts =>
  let i := ts.findIdx (fun t => t == a || sameType bk t a)
  (i, if i = ts.length then ts ++ [a] else ts)

def pack (i : Nat) := Lam Q1 (cons (tag i) (Var 0))

def arms (a : Term) (i : Nat) (js : List Nat) :=
  let other := Lam Q1 (App Q1 (App Q1 (App Q0 (Ref "IO.die") a) (Ref "U32.lit1")) (nilTag "SNil"))
  let take := Prj (Lam Q1 (Lam Q1 (App Q1 (App Q0 (Ref "IO.pure") a) (Var 1))))
  js.foldr (fun j rest => Mat (tag j) (if tag i == tag j then take else other) rest) Efq

def unpack (a : Term) (i : Nat) (ts : Types) := Prj (arms a i (List.range ts.length))

def operations := [("Chan.send", "io.mail__send"), ("Chan.recv", "io.mail__recv"),
  ("Chan.try__send", "io.mail__try__send"), ("Chan.try__recv", "io.mail__try__recv")]

def apply (target : String) (a : Term) (i : Nat) (ts : Types) :=
  let r := App Q0 (Ref target) a
  App Q1 (if target.endsWith "__send" then App Q1 r (pack i) else r) (unpack a i ts)

def expand (bk : Book) (ts : Types) (recur : Term → StateM Types Term) (k : String) (a : Term) : StateM Types Term := do
  let orig := App Q0 (Ref k) a
  if ren Nat.succ a != a then return orig
  if let some target := operations.lookup k then
    if (bk.get k).any (·.o) then return apply target a (← index bk a) ts
  if ["IO.fork", "IO.fork.go", "IO.join", "IO.join.go", "IO.within"].contains k then
    if let some d := bk.get k then
      if d.o then return orig
      if let Lam Q0 f := d.v then
        if let All Q0 _ ty := d.T then return Ann (← recur (inst f a)) (inst ty a)
  return orig

def rewrite (bk : Book) (ts : Types) : Nat → Term → StateM Types Term
  | 0, t => pure t
  | n+1, t => do
    let go := rewrite bk ts n
    match t with
    | App Q0 (Ref k) a => expand bk ts go k a
    | App q f x => return App q (← go f) (← go x)
    | Ann x ty => return Ann (← go x) ty
    | Let q v b => return Let q (← go v) (← go b)
    | Lam q f => return Lam q (← go f)
    | Tup q a b => return Tup q (← go a) (← go b)
    | Prj h => return Prj (← go h)
    | Mat k a b => return Mat k (← go a) (← go b)
    | Rwt e p f => return Rwt (← go e) p (← go f)
    | _ => return t

def transform (bk user : Book) (ts : Types) : StateM Types (List Def) := bk.defs.mapM fun d => do
  if d.k == "DriverPayload.arms" then
    let arms := ts.zipIdx.foldr (fun (a,i) rest => Mat (tag i) (Sig Q1 a unitTy) rest) Efq
    return {d with T := All Q1 (Enu ((List.range ts.length).map tag)) T1, v := arms}
  if d.k == "DriverPayload" then
    return {d with v := Sig Q1 (Enu ((List.range ts.length).map tag)) (call "DriverPayload.arms" (Var 0))}
  if d.o || (user.get d.k).isNone then return d
  return {d with v := ← rewrite bk ts FUEL d.v}

def specialize (bk user : Book) : Except String Book := do
  if (user.get "Chan").isNone then return bk
  let (_,ts) := (transform bk user []).run []
  if ts.isEmpty then return bk
  let (defs,seen) := (transform bk user ts).run []
  unless seen == ts do throw "inconsistent channel payload types"
  let out := Book.of defs
  out.check
  return out

open Evaluation

private theorem decodeArms (a x : Term) (i : Nat) (js : List Nat) (mem : i ∈ js) :
    walk (arms a i js) [] [(Q1,Lab (tag i)), (Q1,Tup Q1 x (Lab "()"))] =
      .reaches (App Q1 (App Q0 (Ref "IO.pure") (sub (Env.sub [Lab "()", x]) a)) x) := by
  unfold arms
  induction js with
  | nil => simp at mem
  | cons j js ih =>
    simp only [List.foldr_cons, walk, Quan.live, ite_true]
    by_cases eq : tag i = tag j
    · simp only [eq, beq_self_eq_true, ite_true]
      rfl
    · have ne : i ≠ j := fun e => eq (congrArg tag e)
      simp only [eq, ite_false]
      exact ih ((List.mem_cons.mp mem).resolve_left ne)

theorem roundTrip (a x : Term) (i : Nat) (ts : Types) (valid : i < ts.length) (closed : Closed a) :
    walk (unpack a i ts) [] [(Q1,cons (tag i) x)] = .reaches (App Q1 (App Q0 (Ref "IO.pure") a) x) := by
  have h := decodeArms a x i (List.range ts.length) (List.mem_range.mpr valid)
  rw [closed] at h
  exact h

theorem delivered (bk : Book) (a x : Term) (i : Nat) (ts : Types) (valid : i < ts.length) (closed : Closed a) :
    Pars bk (App Q1 (unpack a i ts) (cons (tag i) x)) (App Q1 (App Q0 (Ref "IO.pure") a) x) := by
  have w := walk_sound (bk := bk) (o := some (App Q1 (App Q0 (Ref "IO.pure") a) x)) (roundTrip a x i ts valid closed)
  obtain ⟨v,h,e|⟨e,_⟩⟩ := walk_pars' w <;> cases e
  rw [env_nil, sub_var] at h
  exact h

theorem transfer (bk : Book) (a x : Term) (i : Nat) (ts : Types) (valid : i < ts.length) (closed : Closed a) :
    Pars bk (App Q1 (unpack a i ts) (App Q1 (pack i) x)) (App Q1 (App Q0 (Ref "IO.pure") a) x) := by
  have p : Par bk (App Q1 (pack i) x) (cons (tag i) x) :=
    Par.beta (f := cons (tag i) (Var 0)) par_refl par_refl
  exact .step (.app par_refl p) (delivered bk a x i ts valid closed)

theorem indexed (bk : Book) (a : Term) (ts : Types) :
    let (i,more) := (index bk a).run ts
    i < more.length ∧ ts <+: more := by
  let i := ts.findIdx (fun t => t == a || sameType bk t a)
  have le : i ≤ ts.length := List.findIdx_le_length
  change i < (if i = ts.length then ts ++ [a] else ts).length ∧ ts <+: (if i = ts.length then ts ++ [a] else ts)
  split
  · simp_all
  · exact ⟨Nat.lt_of_le_of_ne le (by assumption), List.prefix_refl ts⟩

theorem mismatch (a x : Term) (i j : Nat) (ts : Types) (valid : j < ts.length)
    (different : tag i ≠ tag j) (closed : Closed a) :
    walk (unpack a i ts) [] [(Q1,cons (tag j) x)] = .reaches
      (App Q1 (App Q1 (App Q0 (Ref "IO.die") a) (Ref "U32.lit1")) (nilTag "SNil")) := by
  have mem := List.mem_range.mpr valid
  unfold unpack
  generalize List.range ts.length = js at mem ⊢
  induction js with
  | nil => simp at mem
  | cons k ks ih =>
    unfold arms at *
    simp only [List.foldr_cons, walk, cons, Quan.live, ite_true] at *
    by_cases eq : tag j = tag k
    · have ne : tag i ≠ tag k := fun e => different (e.trans eq.symm)
      simp only [eq, ne, beq_iff_eq, ite_false, ite_true]
      exact congrArg (fun t => Outcome.reaches (App Q1 (App Q1 (App Q0 (Ref "IO.die") t) (Ref "U32.lit1")) (nilTag "SNil"))) (closed (Env.sub [Tup Q1 x (Lab "()")]))
    · have ne : j ≠ k := fun e => eq (congrArg tag e)
      simp only [eq, ite_false]
      exact ih ((List.mem_cons.mp mem).resolve_left ne)

end Channels
