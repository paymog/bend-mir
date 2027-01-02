import Link
import Loops
import Projection

namespace Pool
open Term Quan Numeric

variable (p : Book)

def expand : Term → Term
  | Ref k => ((p.get k).map Def.v).getD (Ref k)
  | Ann a b => Ann (expand a) (expand b)
  | Let q a b => Let q (expand a) (expand b)
  | Typ a => Typ (expand a)
  | Term.Min a b => Term.Min (expand a) (expand b)
  | All q a b => All q (expand a) (expand b)
  | Lam q a => Lam q (expand a)
  | App q a b => App q (expand a) (expand b)
  | Sig q a b => Sig q (expand a) (expand b)
  | Tup q a b => Tup q (expand a) (expand b)
  | Prj a => Prj (expand a)
  | Mat k a b => Mat k (expand a) (expand b)
  | Eql a b c => Eql (expand a) (expand b) (expand c)
  | Rwt a b c => Rwt (expand a) (expand b) (expand c)
  | a => a

def packet : Term → Bool
  | Tup .. => true
  | _ => false

def checks (src dst : Book) := dst.defs.all fun d =>
  match p.get d.k with
  | some e => packet d.v && decide (e.v = d.v) && decide (expand p d.v = d.v) && decide (ren Nat.succ d.v = d.v)
  | none => (src.get d.k).any fun e => decide (e.v = expand p d.v)

variable {p src dst : Book} {k : String} {t u : Term}

structure Valid (p src dst : Book) : Prop where
  ok : checks p src dst = true
  present : ∀ k d, p.get k = some d → dst.get k = some d

theorem found (h : Valid p src dst) {d : Def} (g : dst.get k = some d) :
    (p.get k = some d ∧ packet d.v = true ∧ expand p d.v = d.v ∧ Closed d.v) ∨
    (p.get k = none ∧ ∃ e, src.get k = some e ∧ e.v = expand p d.v) := by
  rw [get_find] at g
  have key : d.k = k := by simpa using (List.find?_some g)
  have a := List.all_eq_true.mp h.ok d (List.mem_of_find?_eq_some g)
  rw [key] at a
  cases b : p.get k with
  | none => right; exact ⟨rfl, by cases c : src.get k <;> simp [b,c] at a ⊢ <;> assumption⟩
  | some e =>
    have z := h.present k e b
    rw [get_find, g] at z
    cases z
    simp [b] at a
    exact .inl ⟨rfl,a.1.1,a.1.2,ren_closed a.2⟩

variable (h : Valid p src dst)
include h

theorem fresh {d : Def} (g : p.get k = some d) : packet d.v = true ∧ Closed d.v := by
  rcases found h (h.present _ _ g) with a|a
  · exact ⟨a.2.1,a.2.2.2⟩
  · simp [g] at a

theorem rename (r : Ren) (t : Term) : expand p (ren r t) = ren r (expand p t) := by
  induction t generalizing r <;> simp [expand,ren, *]
  case Ref k =>
    cases g : p.get k with
    | none => rfl
    | some d => exact (closed_ren (fresh h g).2).symm

theorem substitute (s : Subst) (t : Term) : expand p (sub s t) = sub (expand p ∘ s) (expand p t) := by
  have up (f : Subst) : expand p ∘ Subst.up f = Subst.up (expand p ∘ f) := by
    funext i; cases i with
    | zero => rfl
    | succ i => exact rename h _ _
  induction t generalizing s <;> simp [expand,sub, *]
  case Ref k =>
    cases g : p.get k with
    | none => rfl
    | some d => exact ((fresh h g).2 _).symm

theorem instantiate (f x : Term) : expand p (inst f x) = inst (expand p f) (expand p x) := by
  rw [inst,substitute h,inst]; congr 1; funext i; cases i <;> rfl

theorem shape (k : String) : expand p (Ref k) = Ref k ∨ ∃ q a b, expand p (Ref k) = Tup q a b := by
  simp only [expand]
  cases g : p.get k with
  | none => exact .inl rfl
  | some d =>
    right
    simp only [Option.map_some,Option.getD_some]
    have ok := (fresh h g).1
    generalize d.v = v at *
    cases v <;> try contradiction
    exact ⟨_,_,_,rfl⟩

theorem head (t : Term) : (expand p t).takes = t.takes := by
  cases t <;> try rfl
  case Ref k =>
    rcases shape h k with eq|⟨_,_,_,eq⟩ <;> rw [eq] <;> rfl

theorem heads (t : Term) : Evaluation.takes (expand p t) = Evaluation.takes t := by
  induction t <;> try rfl
  case App ih _ => exact ih
  case Ref k =>
    rcases shape h k with eq|⟨_,_,_,eq⟩ <;> rw [eq] <;> rfl

theorem node_eq (t : Term) : (expand p t).node = t.node := by
  cases t <;> try rfl
  case Ref k =>
    rcases shape h k with eq|⟨_,_,_,eq⟩ <;> rw [eq] <;> rfl
  case App q f a =>
    cases a <;> try rfl
    case Var => simp [node,expand,← Evaluation.headTakes,heads h]
    case Ref k =>
      rw [expand]; rcases shape h k with eq|⟨_,_,_,eq⟩ <;> rw [eq] <;> rfl

def args (p : Book) (xs : List Arg) := xs.map fun a => (a.1,expand p a.2)

omit h in
theorem data_ok (d : Data t) : Data (expand p t) := by
  induction d with
  | lab => exact .lab
  | rfl => exact .rfl
  | tup _ _ a b => exact .tup a b

omit h in
theorem spine_eq (t : Term) (xs : List Arg) : expand p (spine t xs) = spine (expand p t) (args p xs) := by
  induction xs generalizing t with
  | nil => rfl
  | cons a xs ih => cases a; rw [spine,ih]; rfl

omit h in
theorem env (e : Env) : expand p ∘ Env.sub e = Env.sub (e.map (expand p)) := by
  induction e with
  | nil => rfl
  | cons x xs ih =>
    funext i; cases i with
    | zero => rfl
    | succ i => exact congrFun ih i

theorem walked {e : Env} {xs : List Arg} {o : Option Term} (w : Walk dst t e xs o) :
    Walk src (expand p t) (e.map (expand p)) (args p xs) (o.map (expand p)) := by
  induction w with
  | lam l d _ ih => exact .lam l (fun f => data_ok (d f)) ih
  | prj l _ ih => exact .prj l ih
  | hit l _ ih => exact .hit l ih
  | miss l n _ ih => exact .miss l n ih
  | app n _ ih =>
    simp only [args,List.map_cons,← Function.comp_apply (f := expand p) (g := Env.sub _),env] at ih
    exact .app ((node_eq h _).trans n) ih
  | need f => exact .need ((head h _).trans f)
  | done f => simp only [Option.map_some,spine_eq,substitute h,env]; exact .done ((node_eq h _).trans f)

omit h in
theorem literal {xs : List Arg} {o : Option Term} (v : packet t = true) (w : Walk dst t [] xs o) :
    o = some (spine t xs) := by
  cases t <;> try contradiction
  cases w with
  | need f => contradiction
  | done => rw [env_nil,sub_var]

theorem value (v : Value dst t) : Value src (expand p t) := by
  induction v using Value.rec (motive_2 := fun xs _ => Values src (args p xs)) with
  | @call k d xs g _ w ih =>
    rcases found h g with a|⟨b,e,ge,eq⟩
    · cases literal a.2.1 w
    · rw [spine_eq,expand,b]; exact .call ge ih (eq.symm ▸ walked h w : Walk src e.v [] (args p xs) none)
  | tup _ _ a b => exact .tup a b
  | cons _ _ a b => exact .cons a b
  | nil => exact .nil
  | _ => simp only [expand]; constructor

theorem values {xs : List Arg} (v : Values dst xs) : Values src (args p xs) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => cases v with | cons a b => exact .cons (fun f => value h (a f)) (ih b)

def nodes : Term → Nat
  | Ann a b | Let _ a b | Term.Min a b | All _ a b | App _ a b | Sig _ a b | Tup _ a b | Mat _ a b => nodes a + nodes b + 1
  | Typ a | Lam _ a | Prj a => nodes a + 1
  | Eql a b c | Rwt a b c => nodes a + nodes b + nodes c + 1
  | _ => 0

omit h in
theorem larger (v : packet t = true) (k : String) (xs : List Arg) : nodes (spine (Ref k) xs) < nodes (spine t xs) := by
  suffices ∀ a b, nodes a < nodes b → nodes (spine a xs) < nodes (spine b xs) by
    apply this; cases t <;> first | contradiction | simp [nodes]
  induction xs with
  | nil => exact fun _ _ f => f
  | cons x xs ih =>
    intro a b lt
    cases x; rw [spine,spine]; apply ih; simp only [nodes]; omega

omit h in
theorem monotone (t : Term) : nodes t ≤ nodes (expand p t) := by
  induction t <;> simp only [expand,nodes] <;> omega

def gap (p : Book) (t : Term) := nodes (expand p t) - nodes t

omit h in
theorem shrinks (eq : expand p t = expand p u) (lt : nodes t < nodes u) : gap p u < gap p t := by
  have le := monotone (p := p) u
  unfold gap; rw [eq]; omega

theorem step (v : Eval dst t u) : (expand p t = expand p u ∧ nodes t < nodes u) ∨ Eval src (expand p t) (expand p u) := by
  induction v with
  | ann => exact .inr .ann
  | app_f _ ih => exact ih.imp (fun ⟨eq,lt⟩ => ⟨by simp only [expand,eq],by simp only [nodes]; omega⟩) .app_f
  | app_x a l _ ih => exact ih.imp (fun ⟨eq,lt⟩ => ⟨by simp only [expand,eq],by simp only [nodes]; omega⟩) (.app_x (value h a) l)
  | beta l a d => rw [instantiate h]; exact .inr (.beta l (fun f => value h (a f)) (fun f => data_ok (d f)))
  | split l a => exact .inr (.split l (value h a))
  | hit l => exact .inr (.hit l)
  | miss l n => exact .inr (.miss l n)
  | @call k d xs r g a w =>
    simp only [spine_eq,expand]
    rcases found h g with b|⟨b,e,ge,eq⟩
    · have eq := Option.some.inj (literal b.2.1 w)
      rw [b.1,eq,spine_eq,b.2.2.1]; exact .inl ⟨rfl,larger b.2.1 k xs⟩
    · rw [b]; right; apply Eval.call ge (values h a); rw [eq]; exact walked h w
  | lett l _ ih => exact ih.imp (fun ⟨eq,lt⟩ => ⟨by simp only [expand,eq],by simp only [nodes]; omega⟩) (.lett l)
  | unlet a d => rw [instantiate h]; exact .inr (.unlet (fun f => value h (a f)) (fun f => data_ok (d f)))
  | tup_a l _ ih => exact ih.imp (fun ⟨eq,lt⟩ => ⟨by simp only [expand,eq],by simp only [nodes]; omega⟩) (.tup_a l)
  | tup_b a _ ih => exact ih.imp (fun ⟨eq,lt⟩ => ⟨by simp only [expand,eq],by simp only [nodes]; omega⟩) (.tup_b (fun f => value h (a f)))
  | rwt _ ih => exact ih.imp (fun ⟨eq,lt⟩ => ⟨by simp only [expand,eq],by simp only [nodes]; omega⟩) .rwt
  | cast => exact .inr .cast
  | min_a _ ih => exact ih.imp (fun ⟨eq,lt⟩ => ⟨by simp only [expand,eq],by simp only [nodes]; omega⟩) .min_a
  | min_b a _ ih => exact ih.imp (fun ⟨eq,lt⟩ => ⟨by simp only [expand,eq],by simp only [nodes]; omega⟩) (.min_b (value h a))
  | meet i j =>
    simp [QS] at i j
    rcases i with rfl|rfl|rfl <;> rcases j with rfl|rfl|rfl <;> right <;> exact .meet (by simp [QS]) (by simp [QS])

-- An infinite computation cannot consist only of extra literal lookups.
theorem simulate (ev : Eval dst t u) :
    Eval src (expand p t) (expand p u) ∨ (expand p t = expand p u ∧ gap p u < gap p t) := by
  rcases step h ev with ⟨eq,lt⟩|a
  · exact .inr ⟨eq,shrinks eq lt⟩
  · exact .inl a

theorem run {v : Term} (ev : Evaluation.Evaluates dst t v) : Reached src (expand p t) (expand p v) := by
  suffices ∀ x, Reached src x (expand p t) → Reached src x (expand p v) from this _ .initial
  induction ev with
  | done => exact fun _ r => r
  | step s _ ih =>
    intro x r
    apply ih x
    rcases simulate h (Evaluation.step_sound s) with a|⟨eq,_⟩
    · exact .next r a
    · rw [← eq]; exact r

open Evaluation Responses

omit h in
theorem word (n : Nat) : expand p (u32Term n) = u32Term n := by
  have bits (xs : List Bool) : expand p (wordOf xs) = wordOf xs := by
    induction xs <;> simp [wordOf,nilTag,expand, *]
  simp [u32Term,cons,expand,bits]

omit h in
theorem list_expands (xs : List Nat) : expand p (listTerm xs) = listTerm xs := by
  induction xs <;> simp [listTerm,nilTag,expand,word, *]

omit h in
theorem raw (e v : Nat) (xs : List Nat) : expand p (reply e v xs) = reply e v xs := by
  simp [reply,expand,word,list_expands]

theorem active (start : p.get "io.start" = none) (a : Active dst t) : Active src (expand p t) := by
  induction a with
  | start => simp [expand,start]; exact .start
  | answer _ ev err v xs ih =>
    rw [expand,raw]
    have r := run h ev
    simp only [request,expand] at r
    obtain ⟨s⟩ := evaluates_iff.mpr r
    exact .answer ih s err v xs

structure Exchange where
  job : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  bytes : List Nat
  result : Protocol.Result

def Exchange.packet (e : Exchange) (k : Term) := request (u32Term e.job) (u32Term e.a)
  (u32Term e.b) (u32Term e.c) (u32Term e.d) (listTerm e.bytes) k

inductive Trace (bk : Book) : Term → List Exchange → Nat → Prop
  | exit {t status} : Evaluates bk t (cons "Exit" (u32Term status)) → Trace bk t [] status
  | ask {t k e rest status} : Evaluates bk t (Exchange.packet e k) →
      Trace bk (App Q1 k e.result.raw) rest status → Trace bk t (e :: rest) status

theorem trace {out : Book} {names : List String} {events : List Exchange} {status : Nat}
    (start : p.get "io.start" = none) (sel : Projection.checks out dst names = true)
    (exec : Trace out (Ref "io.start") events status) : Trace src (Ref "io.start") events status := by
  suffices ∀ {x es n}, Trace out x es n → Active out x → Trace src (expand p x) es n by
    simpa [expand,start] using this exec .start
  intro x es n tr
  induction tr with
  | exit ev =>
    intro a
    obtain ⟨_,s,_⟩ := Projection.run sel ev (Projection.active sel a).1
    have r := run h s
    simp only [cons,expand,word] at r
    obtain ⟨s⟩ := evaluates_iff.mpr r
    exact .exit s
  | @ask t k e rest n ev _ ih =>
    intro a
    obtain ⟨_,s,_⟩ := Projection.run sel ev (Projection.active sel a).1
    have r := run h s
    simp only [Exchange.packet,request,expand,word,list_expands] at r
    have tail := ih (.answer a ev e.result.error e.result.value e.result.data)
    simp only [expand,Protocol.Result.raw,raw] at tail
    obtain ⟨s⟩ := evaluates_iff.mpr r
    exact .ask (k := expand p k) s tail

omit h

def verified (p src dst : Book) := checks p src dst && p.defs.all fun d => decide (dst.get d.k = some d)

theorem valid (ok : verified p src dst = true) : Valid p src dst := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨a, ?_⟩
  intro k d g
  rw [get_find] at g
  have key : d.k = k := by simpa using (List.find?_some g)
  simpa [key] using List.all_eq_true.mp b d (List.mem_of_find?_eq_some g)

private def chars : Term → Option (List String)
  | Tup Q1 (Lab "SNil") (Lab "()") => some []
  | Tup Q1 (Lab "SCon") (Tup Q1 (Tup Q1 (Lab "Chr") (Tup Q1 (Ref k) (Lab "()"))) (Tup Q1 xs (Lab "()"))) =>
    (chars xs).map (k :: ·)
  | _ => none

private structure Strings where
  shared : Bool := false
  keys : Std.HashMap (List String) String := {}
  defs : List Def := []

-- Literal patterns duplicate the entire failure branch at each mismatching bit.
private def intern (name : String) : Term → StateM Strings Term
  | t@(Tup Q1 (Lab "SCon") b) => do
    if let some key := chars t then
      let s ← get
      if let some k := s.keys[key]? then
        set { s with shared := true }
        return Ref k
      let k := "/pool/" ++ name ++ "." ++ toString s.keys.size
      set { s with keys := s.keys.insert key k, defs := ⟨k,Ref "String",t,false⟩ :: s.defs }
      return Ref k
    return Tup Q1 (Lab "SCon") (← intern name b)
  | Ann a b => return Ann (← intern name a) b
  | Let q a b => return Let q (← intern name a) (← intern name b)
  | Lam q a => return Lam q (← intern name a)
  | App q a b => return App q (← intern name a) (← intern name b)
  | Tup q a b => return Tup q (← intern name a) (← intern name b)
  | Prj a => return Prj (← intern name a)
  | Mat k a b => return Mat k (← intern name a) (← intern name b)
  | Rwt a b c => return Rwt a b (← intern name c)
  | a => pure a

def share (original user : Book) : Except String Book := do
  let mut defs := []
  let mut extra := []
  for d in original.defs do
    if (user.get d.k).isSome && !d.o then
      let (v,s) := (intern d.k d.v).run {}
      if s.shared then
        defs := {d with v} :: (s.defs ++ defs)
        extra := s.defs ++ extra
        continue
    defs := d :: defs
  let core ← Loops.link "io." original
  if extra.isEmpty then return core
  let out := Book.of defs.reverse
  let pool := Book.of extra
  out.check
  let shared ← Loops.link "io." out
  unless (pool.get "io.start").isNone && verified pool core shared do throw "invalid literal sharing"
  return shared

end Pool
