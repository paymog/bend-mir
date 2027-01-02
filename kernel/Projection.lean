import Responses

namespace Projection
open Term Quan Evaluation Numeric Responses

-- The output may include additional library definitions. No reachable call may use one of them.
def refs : Term → List String
  | Ref k => [k]
  | Ann a b | Let _ a b | Term.Min a b | All _ a b | App _ a b | Sig _ a b | Tup _ a b | Mat _ a b => refs a ++ refs b
  | Typ a | Lam _ a | Prj a => refs a
  | Eql a b c | Rwt a b c => refs a ++ refs b ++ refs c
  | Var _ | Enu _ | Lab _ | Efq | Rfl => []

variable {names : List String} {a b t u v : Term} {full out : Book}

def covered (names : List String) (t : Term) := ∀ k ∈ refs t, k ∈ names

def args (names : List String) (xs : List Arg) := ∀ x ∈ xs, covered names x.2

def checks (full out : Book) (names : List String) : Bool :=
  names.contains "io.start" && names.all fun k =>
    match full.get k, out.get k with
    | some d, some e => !d.o && decide (d.v = e.v) && (refs d.v).all names.contains
    | _, _ => false

theorem found (ok : checks full out names = true) {k : String} (mem : k ∈ names) :
    (full.get k).map Def.v = (out.get k).map Def.v ∧ ∀ d, full.get k = some d → covered names d.v := by
  simp only [checks, Bool.and_eq_true] at ok
  have test := List.all_eq_true.mp ok.2 k mem
  cases f : full.get k <;> cases g : out.get k <;> simp [f,g,List.all_eq_true] at test
  exact ⟨by simp [test.1.2], fun d e => by cases e; exact test.2⟩

@[simp] theorem pair {xs ys : List String} : (∀ k ∈ xs ++ ys, k ∈ names) ↔
    (∀ k ∈ xs, k ∈ names) ∧ (∀ k ∈ ys, k ∈ names) := by simp [or_imp, forall_and]

@[simp] theorem coversRen (r : Ren) : refs (ren r t) = refs t := by
  induction t generalizing r <;> simp [ren, refs, *]

theorem up {s : Subst} (h : ∀ i, covered names (s i)) : ∀ i, covered names (Subst.up s i) := by
  intro i; cases i with
  | zero => simp [covered, Subst.up, refs]
  | succ n => unfold covered; rw [Subst.up,coversRen]; exact h n

theorem substitute {s : Subst} (h : ∀ i, covered names (s i)) (ct : covered names t) : covered names (sub s t) := by
  induction t generalizing s <;> simp only [covered, sub, refs, pair] at ct ⊢ <;> try assumption
  case Var => apply h
  case Lam ih => exact ih (up h) ct
  case Typ ih | Prj ih => exact ih h ct
  case Let ih jh | All ih jh | Sig ih jh => exact ⟨ih h ct.1,jh (up h) ct.2⟩
  case Ann ih jh | Min ih jh | App ih jh | Tup ih jh | Mat ih jh => exact ⟨ih h ct.1,jh h ct.2⟩
  case Eql ih jh kh => exact ⟨⟨ih h ct.1.1,jh h ct.1.2⟩,kh h ct.2⟩
  case Rwt ih jh kh => exact ⟨⟨ih h ct.1.1,jh (up (up h)) ct.1.2⟩,kh h ct.2⟩

theorem bound {e : Env} (h : ∀ x ∈ e, covered names x) : ∀ i, covered names (Env.sub e i) := by
  induction e with
  | nil => simp [Env.sub, covered, refs]
  | cons x xs ih =>
    intro i; cases i with
    | zero => exact h x (by simp)
    | succ i => exact ih (fun y m => h y (by simp [m])) i

@[simp] theorem argsCons {x : Arg} {xs : List Arg} : args names (x :: xs) ↔ covered names x.2 ∧ args names xs := by
  simp [args]

@[simp] theorem spineClosed {xs : List Arg} : covered names (spine t xs) ↔ covered names t ∧ args names xs := by
  induction xs generalizing t with
  | nil => simp [args, spine]
  | cons x xs ih => cases x; rw [spine, ih, argsCons]; simp only [covered, refs, pair, and_assoc]

theorem walked {e : Env} {xs : List Arg} {o : Option Term} (w : Walk full t e xs o)
    (ct : covered names t) (ce : ∀ x ∈ e, covered names x) (cx : args names xs) :
    ∀ y, o = some y → covered names y := by
  induction w with
  | lam _ _ _ ih => exact ih ct (by simp only [List.forall_mem_cons]; exact ⟨(argsCons.mp cx).1,ce⟩) (argsCons.mp cx).2
  | prj _ _ ih =>
    obtain ⟨p,tail⟩ := argsCons.mp cx
    simp only [covered, refs, pair] at p
    exact ih ct (by assumption) (argsCons.mpr ⟨p.1,argsCons.mpr ⟨p.2,tail⟩⟩)
  | hit _ _ ih => simp only [covered, refs, pair] at ct; exact ih ct.1 ce (argsCons.mp cx).2
  | miss _ _ _ ih => simp only [covered, refs, pair] at ct; exact ih ct.2 ce cx
  | app _ _ ih => simp only [covered, refs, pair] at ct; exact ih ct.1 ce (argsCons.mpr ⟨bound ce _,cx⟩)
  | need => simp
  | done => intro y eq; cases eq; exact spineClosed.mpr ⟨substitute (bound ce) ct,cx⟩

theorem sameValue (ok : checks full out names = true) (ct : covered names t) :
    isValue full t = isValue out t ∧ ∀ xs, isPartialCall full t xs = isPartialCall out t xs := by
  induction t <;> simp only [covered,refs,pair] at ct <;> simp [isValue,isPartialCall]
  case Ref k => simp [lookup, (found ok (ct k (by simp))).1]
  case App q f x ihf ihx => simp [(ihf ct.1).2, (ihx ct.2).1]
  case Tup q a b iha ihb => simp [(iha ct.1).1,(ihb ct.2).1]

theorem sameArgs (ok : checks full out names = true) {xs : List Arg} (cx : args names xs) :
    areValues full xs = areValues out xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x; rw [areValues, areValues, (sameValue ok (argsCons.mp cx).1).1, ih (argsCons.mp cx).2]

theorem transfer (ok : checks full out names = true) (s : Step full t u) (ct : covered names t) :
    covered names u ∧ ∃ e : Step out t u, stepFits e = stepFits s := by
  induction s with
  | @calls k body xs result g vs w =>
    obtain ⟨key,cx⟩ := spineClosed.mp ct
    have ⟨same,closed⟩ := found ok (key k (by simp [refs]))
    rw [lookup] at g
    have g' := same.symm.trans g
    rw [Option.map_eq_some_iff] at g
    obtain ⟨d,getD,rfl⟩ := g
    exact ⟨walked (full := full) (walk_sound (o := some result) w) (closed d getD) (by simp) cx _ rfl,
      .calls (by rw [lookup]; exact g') ((sameArgs ok cx).symm.trans vs) w, rfl⟩
  | applies vr ac =>
    simp only [covered, refs,pair] at ct
    exact ⟨substitute (bound (by simp [show covered names _ from ct.2])) ct.1,
      .applies (by unfold ready at *; rw [← (sameValue ok ct.2).1]; exact vr) ac, rfl⟩
  | lets vr ac =>
    simp only [covered,refs,pair] at ct
    exact ⟨substitute (bound (by simp [show covered names _ from ct.1])) ct.2,
      .lets (by unfold ready at *; rw [← (sameValue ok ct.1).1]; exact vr) ac, rfl⟩
  | splits l h =>
    have cv := (sameValue ok (t := Tup _ _ _) (show covered names _ from (pair.mp ct).2)).1
    simp only [covered,refs,pair] at ct ⊢
    exact ⟨⟨⟨ct.1,ct.2.1⟩,ct.2.2⟩,.splits l (cv.symm.trans h),rfl⟩
  | hits l h => exact ⟨(pair.mp (pair.mp ct).1).1,.hits l h,rfl⟩
  | misses l h => exact ⟨pair.mpr ⟨(pair.mp (pair.mp ct).1).2,(pair.mp ct).2⟩,.misses l h,rfl⟩
  | unannotate => exact ⟨(pair.mp ct).1,.unannotate,rfl⟩
  | casts => exact ⟨(pair.mp ct).2,.casts,rfl⟩
  | meets i j => exact ⟨by simp [covered,refs],.meets i j,rfl⟩
  | in_function _ ih => obtain ⟨c,e,h⟩ := ih (pair.mp ct).1; exact ⟨pair.mpr ⟨c,(pair.mp ct).2⟩,.in_function e,h⟩
  | in_first l _ ih => obtain ⟨c,e,h⟩ := ih (pair.mp ct).1; exact ⟨pair.mpr ⟨c,(pair.mp ct).2⟩,.in_first l e,h⟩
  | in_left _ ih => obtain ⟨c,e,h⟩ := ih (pair.mp ct).1; exact ⟨pair.mpr ⟨c,(pair.mp ct).2⟩,.in_left e,h⟩
  | in_let l _ ih => obtain ⟨c,e,h⟩ := ih (pair.mp ct).1; exact ⟨pair.mpr ⟨c,(pair.mp ct).2⟩,.in_let l e,h⟩
  | in_proof _ ih =>
    obtain ⟨c,e,h⟩ := ih (pair.mp (pair.mp ct).1).1
    exact ⟨pair.mpr ⟨pair.mpr ⟨c,(pair.mp (pair.mp ct).1).2⟩,(pair.mp ct).2⟩,.in_proof e,h⟩
  | in_argument f l _ ih =>
    obtain ⟨c,e,h⟩ := ih (pair.mp ct).2
    exact ⟨pair.mpr ⟨(pair.mp ct).1,c⟩,.in_argument ((sameValue ok (pair.mp ct).1).1.symm.trans f) l e,h⟩
  | @in_second q x _ _ f _ ih =>
    obtain ⟨c,e,h⟩ := ih (pair.mp ct).2
    have r : ready out q x = true := by unfold ready at f ⊢; rw [← (sameValue ok (t := x) (pair.mp ct).1).1]; exact f
    exact ⟨pair.mpr ⟨(pair.mp ct).1,c⟩,.in_second r e,h⟩
  | in_right f _ ih =>
    obtain ⟨c,e,h⟩ := ih (pair.mp ct).2
    exact ⟨pair.mpr ⟨(pair.mp ct).1,c⟩,.in_right ((sameValue ok (pair.mp ct).1).1.symm.trans f) e,h⟩

theorem run (ok : checks full out names = true) (h : Evaluates full t u) (ct : covered names t) :
    covered names u ∧ ∃ e : Evaluates out t u, allFit e = allFit h := by
  induction h with
  | done => exact ⟨ct,.done,rfl⟩
  | step s _ ih =>
    obtain ⟨c,e,f⟩ := transfer ok s ct
    obtain ⟨v,r,g⟩ := ih c
    exact ⟨v,.step e r,by simp only [allFit,f,g]⟩

theorem wordRefs (bs : List Bool) : refs (wordOf bs) = [] := by
  induction bs <;> simp [wordOf, nilTag, refs, *]

theorem listRefs (xs : List Nat) : refs (listTerm xs) = [] := by
  induction xs <;> simp [listTerm, nilTag, u32Term, cons, refs, wordRefs, *]

theorem active (ok : checks full out names = true) (a : Active full t) : covered names t ∧ Active out t := by
  induction a with
  | start =>
    simp only [checks, Bool.and_eq_true, List.contains_iff_mem] at ok
    exact ⟨by simp [covered, refs, ok.1], .start⟩
  | answer _ h err val xs ih =>
    obtain ⟨packet,e,_⟩ := run ok h ih.1
    simp only [request, covered, refs, pair] at packet
    refine ⟨?_, .answer ih.2 e err val xs⟩
    simp only [covered, reply, u32Term, cons, refs, wordRefs, listRefs, List.append_nil]
    exact packet.2.2.2.2.2.2.2.1

theorem safe {start : Def} (runtime : Runtime full)
    (get : full.get "io.start" = some start) (type : start.T = op)
    (ok : checks out full names = true) (a : Active out t) (h : Evaluates out t v) : allFit h = true := by
  have ⟨ct,origin⟩ := active ok a
  obtain ⟨_,e,same⟩ := run ok h ct
  exact same.symm.trans (Responses.safe runtime get type origin e)

def select (bk : Book) : Except String Book := do
  let mut seen : Std.HashSet String := {}
  let mut todo := ["io.start"]
  let mut defs := []
  for _ in [:bk.defs.length + 1] do
    if todo.isEmpty then break
    let mut next := []
    for name in todo do
      if seen.contains name then continue
      let some d := bk.get name | throw s!"missing definition: {name}"
      if d.o then throw s!"unsupported opaque definition: {name}"
      seen := seen.insert name
      defs := d :: defs
      next := refs d.v ++ next
    todo := next
  let out := Book.of defs.reverse
  let names := out.defs.map Def.k
  unless checks bk out names && checks out bk names do throw "incomplete program projection"
  return out

end Projection
