import BendTT

open Term Quan
namespace Numeric

variable {bk : Book} {t a b T A B : Term}

def unitTy := Enu ["()"]
def nilTag (tag : String) := Tup Q1 (Lab tag) (Lab "()")
def cons (tag : String) (x : Term) := Tup Q1 (Lab tag) (Tup Q1 x (Lab "()"))

def width : Nat → Term
  | 0 => nilTag "Zero"
  | n+1 => cons "Succ" (width n)

def wordTy (n : Nat) := App Q1 (Ref "Word") (width n)

def tagged (k : String) (tags : List String) := Sig Q1 (Enu tags) (App Q1 (Ref (k ++ ".arms")) (Var 0))

def arm (k tag : String) := App Q1 (Ref (k ++ ".arms")) (Lab tag)

def wordBody (n : Nat) := Sig Q1 (Ref "Bool") (Sig Q1 (wordTy n) unitTy)

def wordArm (n : Nat) := App Q1 (App Q0 (Ref "Word.Con.arms") (width n)) (Lab "WCon")

def wordCons (n : Nat) := Sig Q1 (Enu ["WCon"]) (App Q1 (App Q0 (Ref "Word.Con.arms") (width n)) (Var 0))

def sameType (bk : Book) (x y : Term) := (Term.conv bk true 10000 x y).1

def natBase (bk : Book) : Bool :=
  sameType bk (Ref "Nat") (tagged "Nat" ["Zero", "Succ"]) &&
  sameType bk (arm "Nat" "Zero") unitTy && sameType bk (arm "Nat" "Succ") (Sig Q1 (Ref "Nat") unitTy)

def wordBase (bk : Book) : Bool :=
  sameType bk (Ref "Bool") (tagged "Bool" ["False", "True"]) &&
  sameType bk (arm "Bool" "False") unitTy && sameType bk (arm "Bool" "True") unitTy &&
  sameType bk (Ref "U32") (tagged "U32" ["U32"]) &&
  sameType bk (arm "U32" "U32") (Sig Q1 (wordTy 32) unitTy) &&
  sameType bk (wordTy 0) (tagged "Word.Nil" ["WNil"]) && sameType bk (arm "Word.Nil" "WNil") unitTy &&
  (List.range 32).all fun n => sameType bk (wordTy (n+1)) (wordCons n) && sameType bk (wordArm n) (wordBody n)

structure NatBase (bk : Book) : Prop where
  wt : Book.WellTyped bk
  nat : Conv bk (Ref "Nat") (tagged "Nat" ["Zero", "Succ"])
  zero : Conv bk (arm "Nat" "Zero") unitTy
  succ : Conv bk (arm "Nat" "Succ") (Sig Q1 (Ref "Nat") unitTy)

structure Base (bk : Book) : Prop extends NatBase bk where
  bool : Conv bk (Ref "Bool") (tagged "Bool" ["False", "True"])
  off : Conv bk (arm "Bool" "False") unitTy
  on : Conv bk (arm "Bool" "True") unitTy
  u32 : Conv bk (Ref "U32") (tagged "U32" ["U32"])
  wrap : Conv bk (arm "U32" "U32") (Sig Q1 (wordTy 32) unitTy)
  empty : Conv bk (wordTy 0) (tagged "Word.Nil" ["WNil"])
  nil : Conv bk (arm "Word.Nil" "WNil") unitTy
  cell : ∀ n, n < 32 → Conv bk (wordTy (n+1)) (wordCons n) ∧ Conv bk (wordArm n) (wordBody n)

theorem checked (ok : bk.check = .ok ()) (base : natBase bk = true) :
    NatBase bk ∧ (wordBase bk = true → Base bk) := by
  have wt := (book_check bk ok).1
  have sees : Sees bk bk := fun k d h => ⟨d.o, h, (wt _ _ h).2.2⟩
  have cv {x y} (h : sameType bk x y = true) : Conv bk x y := conv_sound sees h
  simp only [natBase, Bool.and_eq_true] at base
  obtain ⟨⟨n,z⟩,s⟩ := base
  have natural : NatBase bk := ⟨wt, cv n, cv z, cv s⟩
  refine ⟨natural, fun words => ?_⟩
  simp only [wordBase, Bool.and_eq_true, List.all_eq_true, List.mem_range] at words
  obtain ⟨⟨⟨⟨⟨⟨⟨b,f⟩,t⟩,u⟩,w⟩,e⟩,l⟩,c⟩ := words
  exact ⟨natural, cv b, cv f, cv t, cv u, cv w, cv e, cv l,
    fun i h => ⟨cv (c i h).1, cv (c i h).2⟩⟩

theorem pair (wt : Book.WellTyped bk) (v : Value bk t) (h : Typed bk [] t T) (c : Conv bk T (Sig Q1 A B)) :
    ∃ x y, t = Tup Q1 x y ∧ Value bk x ∧ Value bk y ∧ Typed bk [] x A ∧ Typed bk [] y (inst B x) := by
  have f := value_form wt v h c nofun
  cases v <;> simp [tform, former, ↓tform_call] at f
  obtain ⟨_, ⟨_, _, rfl, ha, hb⟩, fit, _⟩ := gen h
  obtain ⟨rfl, ca, cb⟩ := conv_sig (fits_conv fit c (by simp [former]))
  exact ⟨_, _, rfl, ‹Q1.live = true → _› rfl, ‹Value bk _›, .conv ha (.conv ca), .conv hb (.conv (conv_sub cb))⟩

theorem unit (wt : Book.WellTyped bk) (v : Value bk t) (h : Typed bk [] t T) (c : Conv bk T unitTy) : t = Lab "()" := by
  obtain ⟨k, hk, rfl⟩ := canon_enu wt v h c
  simp [List.mem_singleton.mp hk]

theorem nat (base : NatBase bk) (v : Value bk t) (h : Typed bk [] t (Ref "Nat")) : ∃ n, t = width n := by
  induction t using (measure (sizeOf : Term → Nat)).wf.induction with
  | _ t ih =>
    obtain ⟨x,y,e,vx,vy,hx,hy⟩ := pair base.wt v h base.nat
    obtain ⟨k,hk,rfl⟩ := canon_enu base.wt vx hx crefl
    change Typed bk [] y (arm "Nat" k) at hy
    simp at hk
    rcases hk with rfl | rfl
    · exact ⟨0, by rw [e, unit base.wt vy hy base.zero]; rfl⟩
    · obtain ⟨a,b,rfl,va,vb,ha,hb⟩ := pair base.wt vy hy base.succ
      obtain ⟨n,rfl⟩ := ih a (by subst t; change sizeOf a < _; simp; omega) va ha
      exact ⟨n+1, by rw [e, unit base.wt vb hb crefl]; rfl⟩

inductive WordValue : Nat → Term → Prop
  | nil : WordValue 0 (nilTag "WNil")
  | con : k ∈ ["False", "True"] → WordValue n xs →
      WordValue (n+1) (Tup Q1 (Lab "WCon") (Tup Q1 (nilTag k) (Tup Q1 xs (Lab "()"))))

theorem bit (base : Base bk) (v : Value bk t) (h : Typed bk [] t (Ref "Bool")) :
    ∃ k, k ∈ ["False", "True"] ∧ t = nilTag k := by
  obtain ⟨x,y,rfl,vx,vy,hx,hy⟩ := pair base.wt v h base.bool
  obtain ⟨k,hk,rfl⟩ := canon_enu base.wt vx hx crefl
  refine ⟨k, hk, ?_⟩
  change Typed bk [] y (arm "Bool" k) at hy
  have c : Conv bk (arm "Bool" k) unitTy := by
    simp at hk; rcases hk with rfl | rfl; exact base.off; exact base.on
  rw [unit base.wt vy hy c]; rfl

theorem widthClosed (n : Nat) : (width n).Closed := by
  intro σ; induction n generalizing σ <;> simp [width, nilTag, cons, sub, *]

theorem word (base : Base bk) (n : Nat) (le : n ≤ 32) (v : Value bk t) (h : Typed bk [] t (wordTy n)) : WordValue n t := by
  induction n generalizing t with
  | zero =>
    obtain ⟨x,y,rfl,vx,vy,hx,hy⟩ := pair base.wt v h base.empty
    obtain ⟨k,hk,rfl⟩ := canon_enu base.wt vx hx crefl
    obtain rfl := List.mem_singleton.mp hk
    rw [unit base.wt vy hy base.nil]; exact .nil
  | succ n ih =>
    have ⟨c,s⟩ := base.cell n (by omega)
    obtain ⟨x,y,rfl,vx,vy,hx,hy⟩ := pair base.wt v h c
    obtain ⟨k,hk,rfl⟩ := canon_enu base.wt vx hx crefl
    obtain rfl := List.mem_singleton.mp hk
    simp only [inst, sub, widthClosed n _, Subst.one] at hy
    obtain ⟨a,b,rfl,va,vb,ha,hb⟩ := pair base.wt vy hy s
    obtain ⟨j,hj,rfl⟩ := bit base va ha
    simp only [inst, sub, wordTy, widthClosed n _, unitTy] at hb
    obtain ⟨p,q,rfl,vp,vq,hp,hq⟩ := pair base.wt vb hb crefl
    rw [unit base.wt vq hq crefl]; exact .con hj (ih (by omega) vp hp)

theorem u32 (base : Base bk) (v : Value bk t) (h : Typed bk [] t (Ref "U32")) :
    ∃ w, t = cons "U32" w ∧ WordValue 32 w := by
  obtain ⟨x,y,rfl,vx,vy,hx,hy⟩ := pair base.wt v h base.u32
  obtain ⟨k,hk,rfl⟩ := canon_enu base.wt vx hx crefl
  obtain rfl := List.mem_singleton.mp hk
  obtain ⟨w,b,rfl,vw,vb,hw,hb⟩ := pair base.wt vy hy base.wrap
  exact ⟨w, by rw [unit base.wt vb hb crefl]; rfl, word base 32 (by decide) vw hw⟩

def operands (k : String) : List String :=
  if ["U32.shl", "U32.shr", "U32.to__nat"].contains k then ["U32"]
  else if ["U32.from__nat", "Nat.double"].contains k then ["Nat"]
  else if ["U32.shln", "U32.shrn"].contains k then ["U32", "Nat"]
  else if ["U32.add", "U32.sub", "U32.mul", "U32.cmp", "U32.and", "U32.or", "U32.xor", "U32.div", "U32.mod"].contains k then ["U32", "U32"]
  else if ["Nat.add", "Nat.sub", "Nat.mul", "Nat.cmp", "Nat.div", "Nat.mod", "Nat.divmod"].contains k then ["Nat", "Nat"]
  else []

def numericBase (bk : Book) : Bool :=
  natBase bk && (!(bk.defs.any fun d => (operands d.k).contains "U32") || wordBase bk)

def signature : List String → Term → Bool
  | [], _ => true
  | k :: ks, All q (Ref j) B => q.live && decide (j = k) && signature ks B
  | _, _ => false

def shape (k : String) (x : Term) : Prop :=
  (k = "Nat" → ∃ n, x = width n) ∧ (k = "U32" → ∃ w, x = cons "U32" w ∧ WordValue 32 w)

def matchesArgs : List String → List Arg → Prop
  | k :: ks, (_, x) :: xs => shape k x ∧ matchesArgs ks xs
  | _, _ => True

theorem signature_sub (ks : List String) (σ : Subst) (h : signature ks T = true) :
    signature ks (sub σ T) = true := by
  induction ks generalizing σ T with
  | nil => rfl
  | cons k ks ih =>
    unfold signature at h
    split at h <;> simp_all [signature, sub]

theorem refType {k : String} {d : Def} {Γ : List Term} (get : bk.get k = some d) (h : Typed bk Γ (Ref k) T) :
    ∃ σ, Fits bk (sub σ d.T) T := by
  generalize e : Ref k = t at h
  induction h <;> cases e
  case ref h => cases get.symm.trans h; exact ⟨_, .conv crefl⟩
  case conv _ ih => obtain ⟨σ,s⟩ := ih rfl; exact ⟨σ,.trans s ‹Fits _ _ _›⟩

theorem head {k : String} {ks : List String} (s : signature (k :: ks) T = true) :
    ∃ q B, T = All q (Ref k) B ∧ q.live = true ∧ signature ks B = true := by
  unfold signature at s
  split at s <;> simp_all
  exact ⟨_,_,⟨rfl,rfl⟩,s.1.1,s.2⟩

theorem arguments (base : NatBase bk) (ks : List String) (xs : List Arg) {f : Term}
    (words : "U32" ∈ ks → Base bk)
    (vs : Values bk xs)
    (h : Typed bk [] (spine f xs) T)
    (principal : ∀ {V}, Typed bk [] f V → ∃ W, signature ks W = true ∧ Fits bk W V) :
    matchesArgs ks xs := by
  induction ks generalizing f xs T with
  | nil => trivial
  | cons k ks ih =>
    cases xs with
    | nil => trivial
    | cons arg xs =>
      obtain ⟨q,x⟩ := arg
      cases vs with | cons vx vs =>
        have ⟨A,B,hf,hx⟩ := spine_arg (xs := xs) (f := f) (q := q) (x := x) h
        obtain ⟨W,s,fit⟩ := principal hf
        obtain ⟨p,_,rfl,live,_⟩ := head s
        obtain ⟨rfl,fa,fb⟩ := fits_all fit
        have value := vx live
        have typed := Typed.conv hx fa
        refine ⟨⟨fun e => nat base value (e ▸ typed), fun e =>
          u32 (words (List.mem_cons.mpr (.inl e.symm))) value (e ▸ typed)⟩, ?_⟩
        refine ih xs (f := App p f x) (fun m => words (List.mem_cons.mpr (.inr m))) vs h ?_
        intro V hv
        obtain ⟨_,⟨A',B',rfl,hf',_⟩,fit',_⟩ := gen hv
        obtain ⟨W',s',fit''⟩ := principal hf'
        obtain ⟨_,_,rfl,_,tail⟩ := head s'
        exact ⟨_, signature_sub ks (Subst.one x) tail, .trans (fits_sub (fits_all fit'').2.2) fit'⟩

-- Only these positions can contain a call in a single Eval step.
inductive Position : Term → Term → Prop
  | here : Position z z
  | fn : Position x z → Position (App q x y) z
  | arg : Position y z → Position (App q x y) z
  | bound : Position x z → Position (Let q x y) z
  | fst : Position x z → Position (Tup q x y) z
  | snd : Position y z → Position (Tup q x y) z
  | proof : Position x z → Position (Rwt x p y) z
  | left : Position x z → Position (Min x y) z
  | right : Position y z → Position (Min x y) z

theorem subterm {Γ : List Term} (h : Typed bk Γ t T) (pos : Position t a) : ∃ U, Typed bk Γ a U := by
  induction h <;> first
    | exact ‹Position _ _ → ∃ _, Typed _ _ _ _› pos
    | cases pos <;> solve
      | constructor; constructor! <;> assumption
      | grind

inductive Reached (bk : Book) (start : Term) : Term → Prop
  | initial : Reached bk start start
  | next : Reached bk start s → Eval bk s u → Reached bk start u

theorem safe {start : Term} {k : String} {d : Def} {xs : List Arg}
    (ok : bk.check = .ok ()) (base : numericBase bk = true)
    (get : bk.get k = some d) (sg : signature (operands k) d.T = true)
    (h : Typed bk [] start T) (steps : Reached bk start t)
    (pos : Position t (spine (Ref k) xs)) (vs : Values bk xs) : matchesArgs (operands k) xs := by
  have ⟨wt,lv⟩ := book_check bk ok
  have ht : Typed bk [] t T := by
    clear pos
    induction steps with
    | initial => exact h
    | next _ e ih => exact pars_sr wt ih (eval_pars lv.1 e)
  obtain ⟨_,hc⟩ := subterm ht pos
  obtain ⟨hn, hw⟩ := Bool.and_eq_true _ _ |>.mp base
  obtain ⟨natural, words⟩ := checked ok hn
  refine arguments natural _ xs (f := Ref k) ?_ vs hc ?_
  · intro mem
    apply words
    have found := get
    rw [get_find] at found
    have key := List.find?_some found
    change (d.k == k) = true at key
    have used : (bk.defs.any fun d => (operands d.k).contains "U32") = true :=
      List.any_eq_true.mpr ⟨d, List.mem_of_find?_eq_some found, by simp [eq_of_beq key, mem]⟩
    rw [used] at hw
    exact hw
  intro V hv
  obtain ⟨σ,fit⟩ := refType get hv
  exact ⟨_, signature_sub _ σ sg, fit⟩

end Numeric
