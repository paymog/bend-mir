import Evaluation

namespace Responses
open Term Quan Numeric Evaluation
variable {bk : Book} {a b t u v A B T : Term}

def op := App Q0 (Ref "IO.OP") (Ref "Unit")
def opArms := App Q0 (Ref "IO.OP.arms") (Ref "Unit")
def bytes := App Q0 (App Q0 (Ref "List") (Lab "Q2")) (Ref "U32")
def byteArms := App Q0 (App Q0 (Ref "List.arms") (Lab "Q2")) (Ref "U32")
def raw := Sig Q1 (Ref "U32") (Sig Q1 (Ref "U32") bytes)
def callback := All Q1 (Ref "io.Raw") op
def fields := Sig Q1 (Ref "U32") (Sig Q1 (Ref "U32") (Sig Q1 (Ref "U32")
  (Sig Q1 (Ref "U32") (Sig Q1 (Ref "U32") (Sig Q1 bytes (Sig Q1 callback unitTy))))))

def checks (bk : Book) : Bool :=
  natBase bk && wordBase bk &&
  sameType bk op (Sig Q1 (Enu ["Emit", "Halt", "Exit", "io.linux", "io.fork", "io.done", "io.mail"]) (App Q1 opArms (Var 0))) &&
  sameType bk (App Q1 opArms (Lab "io.linux")) fields &&
  sameType bk (Ref "io.Raw") raw &&
  sameType bk bytes (Sig Q1 (Enu ["Nil", "Con"]) (App Q1 byteArms (Var 0))) &&
  sameType bk (App Q1 byteArms (Lab "Nil")) unitTy &&
  sameType bk (App Q1 byteArms (Lab "Con")) (Sig Q1 (Ref "U32") (Sig Q1 bytes unitTy))

structure Runtime (bk : Book) : Prop where
  num : Base bk
  sigs : ∀ d ∈ bk.defs, signature (operands d.k) d.T = true
  io : Conv bk op (Sig Q1 (Enu ["Emit", "Halt", "Exit", "io.linux", "io.fork", "io.done", "io.mail"]) (App Q1 opArms (Var 0)))
  linux : Conv bk (App Q1 opArms (Lab "io.linux")) fields
  reply : Conv bk (Ref "io.Raw") raw
  list : Conv bk bytes (Sig Q1 (Enu ["Nil", "Con"]) (App Q1 byteArms (Var 0)))
  nil : Conv bk (App Q1 byteArms (Lab "Nil")) unitTy
  con : Conv bk (App Q1 byteArms (Lab "Con")) (Sig Q1 (Ref "U32") (Sig Q1 bytes unitTy))
  base : BaseChecked bk

theorem runtime (ok : bk.WellTyped) (reps : checks bk = true)
    (sigs : ∀ d ∈ bk.defs, signature (operands d.k) d.T = true) : Runtime bk := by
  simp only [checks, Bool.and_eq_true] at reps
  obtain ⟨⟨⟨⟨⟨⟨⟨n,w⟩,i⟩,l⟩,r⟩,b⟩,e⟩,c⟩ := reps
  have num := (checked ok n).2 w
  have sees : Sees bk bk := fun k d h => ⟨d.o,h,(num.wt _ _ h).2.2⟩
  have cv {x y} (h : sameType bk x y = true) : Conv bk x y := conv_sound sees h
  exact ⟨num,sigs,cv i,cv l,cv r,cv b,cv e,cv c,fun _ => by simp [numericBase,n,w]⟩

theorem unitTyped : Typed bk [] (Lab "()") unitTy := .lab (by simp)

theorem bitTyped (r : Runtime bk) (b : Bool) :
    Typed bk [] (nilTag (if b then "True" else "False")) (Ref "Bool") := by
  refine .conv ?_ (.conv (csym r.num.bool))
  cases b
  · exact .tup (.lab (by simp)) (.conv unitTyped (.conv (csym r.num.off)))
  · exact .tup (.lab (by simp)) (.conv unitTyped (.conv (csym r.num.on)))

theorem wordTyped (r : Runtime bk) (n x : Nat) (le : n ≤ 32) :
    Typed bk [] (wordOf (toBits n x)) (wordTy n) := by
  induction n generalizing x with
  | zero =>
    refine .conv ?_ (.conv (csym r.num.empty))
    exact .tup (.lab (by simp)) (.conv unitTyped (.conv (csym r.num.nil)))
  | succ n ih =>
    obtain ⟨tag,body⟩ := r.num.cell n (by omega)
    refine .conv ?_ (.conv (csym tag))
    refine .tup (.lab (by simp)) ?_
    simp only [inst, sub, widthClosed n _, Subst.one]
    refine .conv ?_ (.conv (csym body))
    refine .tup (bitTyped r _) ?_
    simp only [inst, sub, wordTy, widthClosed n _, unitTy]
    exact .tup (ih (x / 2) (by omega)) unitTyped

theorem numberTyped (r : Runtime bk) (n : Nat) : Typed bk [] (u32Term n) (Ref "U32") := by
  refine .conv ?_ (.conv (csym r.num.u32))
  refine .tup (.lab (by simp)) ?_
  refine .conv ?_ (.conv (csym r.num.wrap))
  exact .tup (wordTyped r 32 n (by decide)) unitTyped

def listTerm : List Nat → Term
  | [] => nilTag "Nil"
  | x :: xs => Tup Q1 (Lab "Con") (Tup Q1 (u32Term x) (Tup Q1 (listTerm xs) (Lab "()")))

theorem listTyped (r : Runtime bk) (xs : List Nat) : Typed bk [] (listTerm xs) bytes := by
  induction xs with
  | nil =>
    refine .conv ?_ (.conv (csym r.list))
    exact .tup (.lab (by simp)) (.conv unitTyped (.conv (csym r.nil)))
  | cons x xs ih =>
    refine .conv ?_ (.conv (csym r.list))
    refine .tup (.lab (by simp)) ?_
    refine .conv ?_ (.conv (csym r.con))
    exact .tup (numberTyped r x) (.tup ih unitTyped)

def reply (err value : Nat) (data : List Nat) :=
  Tup Q1 (u32Term err) (Tup Q1 (u32Term value) (listTerm data))

theorem replyTyped (r : Runtime bk) (err value : Nat) (data : List Nat) :
    Typed bk [] (reply err value data) (Ref "io.Raw") := by
  refine .conv ?_ (.conv (csym r.reply))
  exact .tup (numberTyped r err) (.tup (numberTyped r value) (listTyped r data))

theorem parts (h : Typed bk [] (Tup Q1 a b) T) (c : Conv bk T (Sig Q1 A B)) :
    Typed bk [] a A ∧ Typed bk [] b (inst B a) := by
  obtain ⟨_,⟨_,_,rfl,ha,hb⟩,fit,_⟩ := gen h
  obtain ⟨_,ca,cb⟩ := conv_sig (fits_conv fit c (by simp [former]))
  exact ⟨.conv ha (.conv ca), .conv hb (.conv (conv_sub cb))⟩

def request (j a b c d data k : Term) :=
  Tup Q1 (Lab "io.linux") (Tup Q1 j (Tup Q1 a (Tup Q1 b (Tup Q1 c (Tup Q1 d
    (Tup Q1 data (Tup Q1 k (Lab "()"))))))))

theorem resume (r : Runtime bk) (typed : Typed bk [] t op) {j a b c d data k : Term}
    (run : Evaluates bk t (request j a b c d data k)) (err value : Nat) (xs : List Nat) :
    Typed bk [] (App Q1 k (reply err value xs)) op := by
  have eval := extend .initial run
  have endTy : Typed bk [] (request j a b c d data k) op := by
    generalize request j a b c d data k = endTerm at eval ⊢
    induction eval with
    | initial => exact typed
    | next _ e ih => exact pars_sr r.num.wt ih (eval_pars (fun k d g => (r.num.wt k d g).2.2) e)
  have h := (parts endTy r.io).2
  have h := (parts h r.linux).2
  have h := (parts h crefl).2
  have h := (parts h crefl).2
  have h := (parts h crefl).2
  have h := (parts h crefl).2
  have h := (parts h crefl).2
  have hk := (parts h crefl).1
  exact Typed.app (B := op) hk (replyTyped r err value xs)

inductive Active (bk : Book) : Term → Prop
  | start : Active bk (Ref "io.start")
  | answer {t j a b c d data k} : Active bk t → Evaluates bk t (request j a b c d data k) →
      ∀ err value xs, Active bk (App Q1 k (reply err value xs))

theorem safe {start : Def} (r : Runtime bk) (get : bk.get "io.start" = some start) (type : start.T = op)
    (active : Active bk t) (run : Evaluates bk t v) : allFit run = true := by
  apply all_fit r.num.wt r.base r.sigs (T := op) _ run
  clear run
  induction active with
  | start =>
    have h := Typed.ref (Γ := []) (σ := Var) get
    rwa [sub_var, type] at h
  | answer _ step err value xs ih => exact resume r ih step err value xs

end Responses
