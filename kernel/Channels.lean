import Protocol
import Projection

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

structure Work where
  types : Types := []
  names : List (Term × String) := []
  pending : List Def := []
  active : List (String × List Arg) := []

def wrappers (user : Book) := user.defs.foldl (fun ks d =>
    if !d.o && (Projection.refs d.v).any ks.contains then d.k :: ks else ks)
  (operations.map Prod.fst)

def specializeArgs : List Arg → Term → Term → Option (Term × Term)
  | [], v, ty => some (v,ty)
  | (Q0,x) :: xs, Lam Q0 f, All Q0 _ ty =>
    if ren Nat.succ x == x then specializeArgs xs (inst f x) (inst ty x) else none
  | _, _, _ => none

theorem erasedArgs (bk : Book) (xs : List Arg) (v ty body result : Term)
    (ok : specializeArgs xs v ty = some (body,result)) : Pars bk (spine v xs) body := by
  induction xs generalizing v ty with
  | nil => simp [specializeArgs] at ok; rw [ok.1]; exact .refl
  | cons arg xs ih =>
    cases arg with
    | mk q x =>
      cases q <;> try contradiction
      cases v <;> try contradiction
      case Lam p f =>
        cases p <;> try contradiction
        cases ty <;> try contradiction
        case All q a t =>
          cases q <;> try contradiction
          simp only [specializeArgs] at ok
          split at ok <;> try contradiction
          exact .step (par_spine (a := App Q0 (Lam Q0 f) x) (.beta par_refl par_refl)) (ih _ _ ok)

private theorem restore (t : Term) (xs : List Arg) :
    spine (unspine t xs).1 (unspine t xs).2 = spine t xs := by
  induction t generalizing xs <;> try rfl
  case App q f x ih _ => exact ih ((q,x) :: xs)

theorem wrapper (bk : Book) (orig : Term) (k : String) (d : Def) (xs : List Arg) (body result : Term)
    (call : unspine orig [] = (Ref k,xs)) (found : bk.get k = some d) (typed : bk.WellTyped)
    (ok : specializeArgs xs d.v d.T = some (body,result)) : Pars bk orig body := by
  have h := restore orig []
  rw [call] at h
  change spine (Ref k) xs = orig at h
  rw [← h]
  exact .step (par_spine (.delta found (typed _ _ found).2.2)) (erasedArgs bk xs _ _ _ _ ok)

def expand (bk : Book) (ks : List String) (ts : Types) (recur : Term → StateM Work Term)
    (orig : Term) : StateM Work (Option Term) := do
  let (Ref k, (Q0,a) :: more) := orig.unspine [] | return none
  unless ks.contains k && ren Nat.succ a == a do return none
  let some d := bk.get k | return none
  if d.o then
    let some target := operations.lookup k | return none
    unless more.isEmpty do return none
    let (i,types) := index bk a (← get).types
    modify fun s => {s with types}
    return some (apply target a i ts)
  let some (body,ty) := specializeArgs ((Q0,a) :: more) d.v d.T | return none
  if let Lam Q0 _ := body then return none
  let s ← get
  if let some name := s.names.lookup orig then return some (Ref name)
  let args := (Q0,a) :: more
  -- Recursion can rearrange closed arguments, but cannot grow the set of types.
  if let some initial := s.active.lookup k then
    unless args.all initial.contains && !s.active.contains (k,args) do return none
    set {s with active := (k,args) :: s.active}
    let v ← recur body
    modify fun w => {w with active := s.active}
    return some v
  let name := "/channel/" ++ toString s.names.length
  -- Register before descending so a recursive call reuses the same definition.
  set {s with names := (orig,name) :: s.names, active := (k,args) :: s.active}
  let v ← recur body
  modify fun w => {w with pending := ⟨name,ty,v,false⟩ :: w.pending, active := s.active}
  return some (Ref name)

def rewrite (bk : Book) (ks : List String) (ts : Types) : Nat → Term → StateM Work Term
  | 0, t => pure t
  | n+1, t => do
    let go := rewrite bk ks ts n
    match t with
    | App Q0 f a =>
      if let some r ← expand bk ks ts go t then return r
      return App Q0 (← go f) a
    | App q f x => return App q (← go f) (← go x)
    | Ann x ty => return Ann (← go x) ty
    | Let q v b => return Let q (← go v) (← go b)
    | Lam q f => return Lam q (← go f)
    | Tup q a b => return Tup q (← go a) (← go b)
    | Prj h => return Prj (← go h)
    | Mat k a b => return Mat k (← go a) (← go b)
    | Rwt e p f => return Rwt (← go e) p (← go f)
    | _ => return t

def change (bk user : Book) (ks : List String) (ts : Types) (d : Def) : StateM Work Def := do
  if d.k == "DriverPayload.arms" then
    let arms := ts.zipIdx.foldr (fun (a,i) rest => Mat (tag i) (Sig Q1 a unitTy) rest) Efq
    return {d with T := All Q1 (Enu ((List.range ts.length).map tag)) T1, v := arms}
  if d.k == "DriverPayload" then
    return {d with v := Sig Q1 (Enu ((List.range ts.length).map tag)) (call "DriverPayload.arms" (Var 0))}
  if d.o || (user.get d.k).isNone then return d
  return {d with v := ← rewrite bk ks ts FUEL d.v}

def transform (bk user : Book) (ks : List String) (ts : Types) : List Def × Types := Id.run do
  let mut work : Work := {}
  let mut defs := []
  for d in bk.defs do
    let (e,w) := change bk user ks ts d work
    defs := e :: (w.pending ++ defs)
    work := {w with pending := []}
  return (defs.reverse,work.types)

def specialize (bk user : Book) : Except String Book := do
  if (user.get "Chan").isNone then return bk
  let ks := wrappers user
  let (_,ts) := transform bk user ks []
  if ts.isEmpty then return bk
  let (defs,seen) := transform bk user ks ts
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

theorem stable (bk : Book) (a : Term) (ts final : Types)
    (more : (index bk a ts).2 <+: final) :
    index bk a final = ((index bk a ts).1, final) ∧ (index bk a ts).1 < final.length := by
  let p := fun t => t == a || sameType bk t a
  have le : ts.findIdx p ≤ ts.length := List.findIdx_le_length
  have found : final.findIdx p = ts.findIdx p ∧ ts.findIdx p < final.length := by
    obtain ⟨suffix,rfl⟩ := more
    simp only [index, show (fun t => t == a || sameType bk t a) = p from rfl]
    by_cases h : ts.findIdx p = ts.length
    · rw [ite_eq_left h, List.append_assoc, List.findIdx_append, h, ite_eq_right (Nat.lt_irrefl _)]
      simp [p, List.findIdx_cons]
    · have lt := Nat.lt_of_le_of_ne le h
      simp only [ite_eq_right h,
        List.findIdx_append, ite_eq_left lt, List.length_append]
      exact ⟨trivial,by omega⟩
  have lt : final.findIdx p < final.length := found.1.symm ▸ found.2
  exact ⟨Prod.ext found.1 (ite_eq_right (Nat.ne_of_lt lt)),found.2⟩

theorem laterTransfer (bk : Book) (a x : Term) (ts final : Types)
    (more : (index bk a ts).2 <+: final) (closed : Closed a) :
    Pars bk (App Q1 (unpack a (index bk a final).1 final) (App Q1 (pack (index bk a ts).1) x))
      (App Q1 (App Q0 (Ref "IO.pure") a) x) := by
  have ⟨same,valid⟩ := stable bk a ts final more
  rw [same]
  exact transfer bk a x _ final valid closed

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
