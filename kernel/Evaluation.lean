import Operators

-- A Lean interpretation of Bend.antt on kernel syntax. The transcription and the
-- interpretation of AnTT primitives are trusted, not an import of AnTT proofs.
-- The common equations for live, field, rename, substitute, bound and spine
-- use Quan.live, Quan.fld, Term.ren, Term.sub, Env.sub and Term.spine directly.
namespace Evaluation
open Term Quan Numeric

section
variable {bk : Book} {t x : Term} {q p : Quan} {xs : List Arg} {e : Env} {o : Option Term}

def bodies (bk : Book) := bk.defs.map fun d => (d.k, d.v)

def get : List (String × Term) → String → Option Term
  | [], _ => none
  | (j, v) :: rest, k => if j == k then some v else get rest k

theorem lookup (k : String) : get (bodies bk) k = (bk.get k).map Def.v := by
  rw [get_find, bodies]
  induction bk.defs with
  | nil => rfl
  | cons d ds ih => cases h : d.k == k <;> simp [get, List.find?, h, ih]

def takes : Term → Bool
  | App _ g _ => takes g
  | Lam .. | Prj .. | Mat .. | Efq => true
  | _ => false

theorem headTakes (t : Term) (xs : List Arg) : takes t = (unspine t xs).1.takes := by
  induction t generalizing xs <;> try rfl
  case App r g a ih _ => exact ih ((r,a) :: xs)

def isData : Term → Bool
  | Lab _ | Rfl => true
  | Tup r a b => (if r.live then isData a else true) && isData b
  | _ => false

theorem data_iff : isData t = true ↔ Data t := by
  induction t <;> simp [isData, *] <;> first | exact fun h => nomatch h | constructor
  · rintro ⟨a,b⟩; exact .tup (by grind) b
  · intro h; cases h; exact ⟨by grind, by assumption⟩

def accepts : Quan → Quan → Term → Bool
  | Q0, r, _ => !r.live
  | Q1, r, _ => r.live
  | Q2, r, a => r.live && isData a

theorem accepts_iff : accepts p q x = true ↔ p.live = q.live ∧ (p = Q2 → Data x) := by
  cases p <;> cases q <;> simp [accepts, Quan.live, data_iff]

inductive Outcome where
  | needsMore | stuck | reaches (t : Term)

def outcome : Option Term → Outcome
  | none => .needsMore
  | some a => .reaches a

def walk : Term → Env → List Arg → Outcome
  | Lam _ _, _, [] | Prj _, _, [] | Mat .., _, [] | Efq, _, [] => .needsMore
  | Lam p g, env, (r, a) :: rest => if accepts p r a then walk g (a :: env) rest else .stuck
  | Prj h, env, (r, Tup s a b) :: rest =>
    if r.live then walk h env ((s.fld r, a) :: (r, b) :: rest) else .stuck
  | Mat k h m, env, (r, Lab j) :: rest =>
    if r.live then if j = k then walk h env rest else walk m env ((r, Lab j) :: rest) else .stuck
  | Prj _, _, _ | Mat .., _, _ | Efq, _, _ => .stuck
  | App r g (Var i), env, args =>
    if takes g then walk g env ((r, env.sub i) :: args)
    else .reaches (spine (sub env.sub (App r g (Var i))) args)
  | a, env, args => .reaches (spine (sub env.sub a) args)

theorem walk_complete (h : Walk bk t e xs o) : walk t e xs = outcome o := by
  induction h with
  | lam l d _ ih => simp [walk, accepts_iff.mpr ⟨l,d⟩, ih]
  | prj l _ ih | hit l _ ih => simp [walk, l, ih]
  | miss l n _ ih => simp [walk, l, n, ih]
  | app n _ ih => rw [node] at n; simp [walk, headTakes _ [], n, ih]
  | need h => cases ‹Term› <;> first | rfl | contradiction
  | @done a env args n =>
    cases a <;> try rfl
    case App r g a =>
      cases a <;> try rfl
      rw [node] at n
      simp [walk, headTakes _ [], n, outcome]
    all_goals contradiction

theorem walk_sound (h : walk t e xs = outcome o) : Walk bk t e xs o := by
  induction t generalizing e xs with
  | Lam p g ih =>
    cases xs with
    | nil => cases o <;> first | exact .need rfl | contradiction
    | cons a rest =>
      rw [walk] at h
      split at h
      · rename_i acc
        have ⟨l,d⟩ := accepts_iff.mp acc
        exact .lam l d (ih h)
      · cases o <;> contradiction
  | Prj g ih =>
    cases xs with
    | nil => cases o <;> first | exact .need rfl | contradiction
    | cons a rest =>
      obtain ⟨r,a⟩ := a
      cases a <;> try (cases o <;> contradiction)
      rw [walk] at h
      split at h
      · exact .prj ‹_› (ih h)
      · cases o <;> contradiction
  | Mat k a b iha ihb =>
    cases xs with
    | nil => cases o <;> first | exact .need rfl | contradiction
    | cons arg rest =>
      obtain ⟨r,arg⟩ := arg
      cases arg <;> try (cases o <;> contradiction)
      rw [walk] at h
      split at h
      · split at h
        · subst_vars; exact .hit ‹_› (iha h)
        · exact .miss ‹_› ‹_› (ihb h)
      · cases o <;> contradiction
  | Efq => cases xs <;> cases o <;> first | exact .need rfl | contradiction
  | App r g a ih _ =>
    cases a <;> try (cases o <;> cases h; exact .done rfl)
    case Var i =>
      rw [walk, headTakes g []] at h
      split at h
      · exact .app ‹_› (ih h)
      · cases o <;> cases h; exact .done (Bool.eq_false_iff.mpr ‹_›)
  | _ => cases o <;> cases h; exact .done rfl

theorem walk_iff : walk t e xs = outcome o ↔ Walk bk t e xs o := ⟨walk_sound, walk_complete⟩

theorem stuck_iff : walk t e xs = .stuck ↔ ¬∃ result, Walk bk t e xs result := by
  constructor
  · rintro stuck ⟨result,w⟩
    rw [walk_complete w] at stuck
    cases result <;> contradiction
  · intro h
    cases w : walk t e xs with
    | stuck => rfl
    | needsMore => exact False.elim (h ⟨none, walk_sound w⟩)
    | reaches r => exact False.elim (h ⟨some r, walk_sound w⟩)

def waits : Option Term → List Arg → Bool
  | none, _ => false
  | some a, args => match walk a [] args with
    | .needsMore => true
    | _ => false

theorem waits_iff {k : String} : waits (get (bodies bk) k) xs = true ↔
    ∃ d, bk.get k = some d ∧ Walk bk d.v [] xs none := by
  rw [lookup]
  cases bk.get k with
  | none => simp [waits]
  | some d =>
    simp only [Option.map_some, Option.some.injEq, ← walk_iff, outcome, waits]
    cases w : walk d.v [] xs <;> simp [w]

mutual
  def isValue (bk : Book) : Term → Bool
    | App r g a => (if r.live then isValue bk a else true) && isPartialCall bk g [(r,a)]
    | Ref k => waits (get (bodies bk) k) []
    | Tup r a b => (if r.live then isValue bk a else true) && isValue bk b
    | Lam .. | Prj .. | Mat .. | Efq | Lab .. | Typ .. | All .. | Sig .. | Enu .. | Eql .. | Rfl => true
    | _ => false

  def isPartialCall (bk : Book) : Term → List Arg → Bool
    | App r g a, args => (if r.live then isValue bk a else true) && isPartialCall bk g ((r,a) :: args)
    | Ref k, args => waits (get (bodies bk) k) args
    | _, _ => false
end

def areValues (bk : Book) : List Arg → Bool
  | [] => true
  | (r,a) :: args => (if r.live then isValue bk a else true) && areValues bk args

theorem live_iff {b c : Bool} : (if b then c else true) = true ↔ (b = true → c = true) := by
  cases b <;> simp

theorem partial_sound (vs : Values bk xs) (h : isPartialCall bk t xs = true)
    (smaller : ∀ a : Term, sizeOf a < sizeOf t → isValue bk a = true → Value bk a) :
    Value bk (spine t xs) := by
  induction t generalizing xs <;> simp only [isPartialCall, Bool.and_eq_true, live_iff] at h <;>
    try contradiction
  case Ref k =>
    obtain ⟨_,g,w⟩ := waits_iff.mp h
    exact .call g vs w
  case App r g a ih _ =>
    apply ih (.cons (fun l => smaller a (by simp; omega) (h.1 l)) vs) h.2
    exact fun z lt => smaller z (by simp; omega)

theorem value_sound (h : isValue bk t = true) : Value bk t := by
  induction t using (measure (sizeOf : Term → Nat)).wf.induction with
  | _ t ih =>
    cases t <;> simp only [isValue, Bool.and_eq_true, live_iff] at h <;> try contradiction
    case App r g a =>
      have vs : Values bk [(r,a)] := .cons (fun l => ih a (by change sizeOf a < _; simp; omega) (h.1 l)) .nil
      exact partial_sound vs h.2 (fun z lt => ih z (by change sizeOf z < _; simp; omega))
    case Ref k =>
      obtain ⟨_,g,w⟩ := waits_iff.mp h
      exact .call g .nil w
    case Tup r a b =>
      exact .tup (fun l => ih a (by change sizeOf a < _; simp; omega) (h.1 l))
        (ih b (by change sizeOf b < _; simp; omega) h.2)
    all_goals constructor

theorem partial_spine (args : List Arg) :
    isPartialCall bk (spine t xs) args = (areValues bk xs && isPartialCall bk t (xs ++ args)) := by
  induction xs generalizing t with
  | nil => simp [spine,areValues]
  | cons a xs ih =>
    obtain ⟨r,a⟩ := a
    simp [spine, ih, isPartialCall, areValues, Bool.and_assoc, Bool.and_left_comm]

theorem value_complete (h : Value bk t) : isValue bk t = true := by
  induction h using Value.rec (motive_2 := fun args _ => areValues bk args = true) with
  | @call k d args g _ w ih =>
    have partialOk : isPartialCall bk (spine (Ref k) args) [] = true := by
      rw [partial_spine, ih, List.append_nil, isPartialCall, Bool.true_and]
      exact waits_iff.mpr ⟨_,g,w⟩
    generalize spine (Ref k) args = a at *
    cases a <;> first | rfl | exact partialOk | contradiction
  | tup _ _ ha hb | cons _ _ ha hb => simp only [isValue, areValues, Bool.and_eq_true, live_iff]; exact ⟨ha,hb⟩
  | _ => rfl

theorem value_iff : isValue bk t = true ↔ Value bk t := ⟨value_sound, value_complete⟩

theorem values_iff : areValues bk xs = true ↔ Values bk xs := by
  induction xs with
  | nil => exact ⟨fun _ => .nil, fun _ => rfl⟩
  | cons a xs ih =>
    obtain ⟨r,a⟩ := a
    rw [areValues, Bool.and_eq_true, live_iff, value_iff, ih]
    exact ⟨fun ⟨v,vs⟩ => .cons v vs, fun | .cons v vs => ⟨v,vs⟩⟩

def isQuantity (i : String) := i == "Q0" || i == "Q1" || i == "Q2"

def meet (i j : String) :=
  if i == "Q2" then j else if j == "Q2" then i else
  if i == "Q0" then i else if j == "Q0" then j else i

theorem quantity_iff {i : String} : isQuantity i = true ↔ i ∈ QS := by
  simp [isQuantity, QS, or_assoc]

theorem meet_eq {i j : String} (a : i ∈ QS) (b : j ∈ QS) :
    Lab (meet i j) = qmin (Lab i) (Lab j) := by
  simp [QS] at a b
  rcases a with rfl | rfl | rfl <;> rcases b with rfl | rfl | rfl <;> rfl

theorem bound_one (a : Term) : Env.sub [a] = Subst.one a := by
  funext i; cases i <;> rfl

def ready (bk : Book) (r : Quan) (a : Term) := if r.live then isValue bk a else true

theorem ready_iff : ready bk q x = true ↔ (q.live = true → Value bk x) := by
  rw [ready, live_iff, value_iff]

end

inductive Step (bk : Book) : Term → Term → Type
  | unannotate : Step bk (Ann x T) x
  | in_function : Step bk f g → Step bk (App q f x) (App q g x)
  | in_argument : isValue bk f = true → q.live = true → Step bk x y → Step bk (App q f x) (App q f y)
  | calls : get (bodies bk) k = some body → areValues bk xs = true → walk body [] xs = .reaches result →
      Step bk (spine (Ref k) xs) result
  | in_first : q.live = true → Step bk a c → Step bk (Tup q a b) (Tup q c b)
  | in_second : ready bk q a = true → Step bk b c → Step bk (Tup q a b) (Tup q a c)
  | applies : ready bk q x = true → accepts p q x = true →
      Step bk (App q (Lam p f) x) (sub (Env.sub [x]) f)
  | splits : q.live = true → isValue bk (Tup r a b) = true →
      Step bk (App q (Prj h) (Tup r a b)) (App q (App (r.fld q) h a) b)
  | hits : q.live = true → (j == k) = true → Step bk (App q (Mat k h m) (Lab j)) h
  | misses : q.live = true → (j == k) = false → Step bk (App q (Mat k h m) (Lab j)) (App q m (Lab j))
  | in_let : q.live = true → Step bk v w → Step bk (Let q v f) (Let q w f)
  | lets : ready bk q v = true → accepts q q v = true → Step bk (Let q v f) (sub (Env.sub [v]) f)
  | in_proof : Step bk a b → Step bk (Rwt a m f) (Rwt b m f)
  | casts : Step bk (Rwt Rfl m f) f
  | in_left : Step bk a c → Step bk (Term.Min a b) (Term.Min c b)
  | in_right : isValue bk a = true → Step bk b c → Step bk (Term.Min a b) (Term.Min a c)
  | meets : isQuantity i = true → isQuantity j = true →
      Step bk (Term.Min (Lab i) (Lab j)) (Lab (meet i j))

inductive Evaluates (bk : Book) : Term → Term → Type
  | done : Evaluates bk t t
  | step : Step bk t u → Evaluates bk u v → Evaluates bk t v

variable {bk : Book} {t u v : Term}

theorem step_sound (s : Step bk t u) : Eval bk t u := by
  induction s with
  | unannotate => exact .ann
  | in_function _ ih => exact .app_f ih
  | in_argument h l _ ih => exact .app_x (value_sound h) l ih
  | calls g vs w =>
    rw [lookup, Option.map_eq_some_iff] at g
    obtain ⟨_,d,rfl⟩ := g
    exact .call d (values_iff.mp vs) (walk_sound (o := some _) w)
  | in_first l _ ih => exact .tup_a l ih
  | in_second v _ ih => exact .tup_b (ready_iff.mp v) ih
  | applies v a =>
    rw [bound_one]
    obtain ⟨l,d⟩ := accepts_iff.mp a
    exact .beta l (ready_iff.mp v) d
  | splits l v => exact .split l (value_sound v)
  | hits l h => cases eq_of_beq h; exact .hit l
  | misses l h => exact .miss l (by simpa using h)
  | in_let l _ ih => exact .lett l ih
  | lets v a => rw [bound_one]; exact .unlet (ready_iff.mp v) (accepts_iff.mp a).2
  | in_proof _ ih => exact .rwt ih
  | casts => exact .cast
  | in_left _ ih => exact .min_a ih
  | in_right v _ ih => exact .min_b (value_sound v) ih
  | meets a b =>
    have i := quantity_iff.mp a
    have j := quantity_iff.mp b
    rw [meet_eq i j]; exact .meet i j

theorem step_iff : Nonempty (Step bk t u) ↔ Eval bk t u := by
  refine ⟨fun ⟨s⟩ => step_sound s, fun h => ?_⟩
  induction h with
  | ann => exact ⟨.unannotate⟩
  | app_f _ ih => obtain ⟨s⟩ := ih; exact ⟨.in_function s⟩
  | app_x v l _ ih => obtain ⟨s⟩ := ih; exact ⟨.in_argument (value_complete v) l s⟩
  | beta l v d =>
    simp only [inst, ← bound_one]
    exact ⟨.applies (ready_iff.mpr v) (accepts_iff.mpr ⟨l,d⟩)⟩
  | split l v => exact ⟨.splits l (value_complete v)⟩
  | hit l => exact ⟨.hits l (by simp)⟩
  | miss l n => exact ⟨.misses l (by simp [n])⟩
  | call g vs w => exact ⟨.calls (by rw [lookup, g]; rfl) (values_iff.mpr vs) (walk_complete w)⟩
  | lett l _ ih => obtain ⟨s⟩ := ih; exact ⟨.in_let l s⟩
  | unlet v d =>
    simp only [inst, ← bound_one]
    exact ⟨.lets (ready_iff.mpr v) (accepts_iff.mpr ⟨rfl,d⟩)⟩
  | tup_a l _ ih => obtain ⟨s⟩ := ih; exact ⟨.in_first l s⟩
  | tup_b v _ ih => obtain ⟨s⟩ := ih; exact ⟨.in_second (ready_iff.mpr v) s⟩
  | rwt _ ih => obtain ⟨s⟩ := ih; exact ⟨.in_proof s⟩
  | cast => exact ⟨.casts⟩
  | min_a _ ih => obtain ⟨s⟩ := ih; exact ⟨.in_left s⟩
  | min_b v _ ih => obtain ⟨s⟩ := ih; exact ⟨.in_right (value_complete v) s⟩
  | meet i j => rw [← meet_eq i j]; exact ⟨.meets (quantity_iff.mpr i) (quantity_iff.mpr j)⟩

theorem extend {start : Term} (r : Reached bk start t) (h : Evaluates bk t v) : Reached bk start v := by
  induction h with
  | done => exact r
  | step s _ ih => exact ih (.next r (step_sound s))

theorem evaluates_iff : Nonempty (Evaluates bk t v) ↔ Reached bk t v := by
  refine ⟨fun ⟨h⟩ => extend .initial h, fun h => ?_⟩
  suffices ∀ {z}, Evaluates bk v z → Nonempty (Evaluates bk t z) from this .done
  induction h with
  | initial => exact fun h => ⟨h⟩
  | next _ s ih => obtain ⟨s⟩ := step_iff.mpr s; exact fun h => ih (.step s h)

-- Little-endian words from Bits.antt, Words.antt and Recognize.antt.
def toBits : Nat → Nat → List Bool
  | 0, _ => []
  | n+1, a => (a % 2 == 1) :: toBits n (a / 2)

def worth : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * worth bs

def wordOf : List Bool → Term
  | [] => nilTag "WNil"
  | b :: bs => Tup Q1 (Lab "WCon")
      (Tup Q1 (nilTag (if b then "True" else "False")) (Tup Q1 (wordOf bs) (Lab "()")))

def bitsOf : Term → List Bool
  | Tup _ _ (Tup _ (Tup _ (Lab k) _) (Tup _ rest _)) => (k == "True") :: bitsOf rest
  | _ => []

def sizeOfNat : Term → Nat
  | Tup _ _ (Tup _ a _) => sizeOfNat a + 1
  | _ => 0

def numberOf : Term → Nat
  | Tup _ _ (Tup _ w _) => worth (bitsOf w) % 4294967296
  | _ => 0

def u32Term (n : Nat) := cons "U32" (wordOf (toBits 32 n))

theorem nat_exact (n : Nat) : sizeOfNat (width n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => change sizeOfNat (width n) + 1 = _; rw [ih]

theorem word_exact {n : Nat} (w : WordValue n t) :
    worth (bitsOf t) < 2 ^ n ∧ toBits n (worth (bitsOf t)) = bitsOf t ∧ wordOf (bitsOf t) = t := by
  induction w with
  | nil => exact ⟨by decide, rfl, rfl⟩
  | @con k n rest tag _ ih =>
    obtain ⟨small,back,form⟩ := ih
    simp at tag
    rcases tag with rfl | rfl <;>
      simp [nilTag, bitsOf, worth, Nat.pow_succ, toBits, wordOf, form, back,
        Nat.add_mul_div_left, Nat.add_mul_mod_self_left] <;> omega

theorem u32_exact (w : WordValue 32 t) :
    ∃ n, n < 4294967296 ∧ numberOf (cons "U32" t) % 4294967296 = n ∧ cons "U32" t = u32Term n := by
  obtain ⟨small,back,form⟩ := word_exact w
  refine ⟨_,small,?_,?_⟩
  · change worth (bitsOf t) % 4294967296 % 4294967296 = _
    rw [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt small]
  · rw [u32Term, back, form]

def isLabel (k : String) : Term → Bool
  | Lab j => j == k
  | _ => false

def isPair (a b : Term → Bool) : Term → Bool
  | Tup Q1 x y => a x && b y
  | _ => false

def isBit (b : Bool) := isPair (isLabel (if b then "True" else "False")) (isLabel "()")

def isWord : List Bool → Term → Bool
  | [] => isPair (isLabel "WNil") (isLabel "()")
  | b :: rest => isPair (isLabel "WCon") (isPair (isBit b) (isPair (isWord rest) (isLabel "()")))

def isWidth : Nat → Term → Bool
  | 0 => isPair (isLabel "Zero") (isLabel "()")
  | n+1 => isPair (isLabel "Succ") (isPair (isWidth n) (isLabel "()"))

def isU32 (n : Nat) := isPair (isLabel "U32") (isPair (isWord (toBits 32 n)) (isLabel "()"))

theorem label_iff {k : String} : isLabel k t = true ↔ t = Lab k := by
  cases t <;> simp [isLabel]

theorem pair_iff {a b : Term → Bool} {x y : Term}
    (ha : ∀ {s}, a s = true ↔ s = x) (hb : ∀ {s}, b s = true ↔ s = y) :
    isPair a b t = true ↔ t = Tup Q1 x y := by
  cases t <;> simp [isPair]
  case Tup r s u => cases r <;> simp [ha, hb]

theorem width_iff {n : Nat} : isWidth n t = true ↔ t = width n := by
  induction n generalizing t with
  | zero => exact pair_iff label_iff label_iff
  | succ n ih => exact pair_iff label_iff (pair_iff ih label_iff)

theorem word_iff {bs : List Bool} : isWord bs t = true ↔ t = wordOf bs := by
  induction bs generalizing t with
  | nil => exact pair_iff label_iff label_iff
  | cons b bs ih =>
    exact pair_iff label_iff (pair_iff (pair_iff label_iff label_iff) (pair_iff ih label_iff))

theorem u32_iff {n : Nat} : isU32 n t = true ↔ t = u32Term n :=
  pair_iff label_iff (pair_iff word_iff label_iff)

def isShape (k : String) (a : Term) : Bool :=
  if k = "Nat" then isWidth (sizeOfNat a) a
  else if k = "U32" then isU32 (numberOf a % 4294967296) a
  else true

theorem shape_exact {k : String} (h : shape k t) : isShape k t = true := by
  unfold isShape
  split
  · obtain ⟨n,rfl⟩ := h.1 ‹_›
    rw [nat_exact, width_iff]
  split
  · obtain ⟨w,rfl,hw⟩ := h.2 ‹_›
    obtain ⟨n,_,num,form⟩ := u32_exact hw
    rw [num, u32_iff]; exact form
  rfl

-- Big.fits tests unary arguments immediately and binary arguments only together.
def fitArgs : List String → List Arg → Bool
  | [a], x :: _ => isShape a x.2
  | a :: b :: _, x :: y :: _ => isShape a x.2 && isShape b y.2
  | _, _ => true

theorem fitArgs_of_matches {ks : List String} {xs : List Arg} (h : matchesArgs ks xs) :
    fitArgs ks xs = true := by
  cases ks with
  | nil => rfl
  | cons a ks =>
    cases xs with
    | nil => cases ks <;> rfl
    | cons x xs =>
      cases ks with
      | nil => exact shape_exact h.1
      | cons b ks =>
        cases xs with
        | nil => rfl
        | cons y ys =>
          rw [fitArgs, Bool.and_eq_true]
          exact ⟨shape_exact h.1, shape_exact h.2.1⟩

def stepFits : {a b : Term} → Step bk a b → Bool
  | _, _, .calls (k := k) (xs := args) _ _ _ => fitArgs (operands k) args
  | _, _, .in_function s | _, _, .in_argument _ _ s | _, _, .in_first _ s
  | _, _, .in_second _ s | _, _, .in_let _ s | _, _, .in_proof s
  | _, _, .in_left s | _, _, .in_right _ s => stepFits s
  | _, _, _ => true

def allFit : {a b : Term} → Evaluates bk a b → Bool
  | _, _, .done => true
  | _, _, .step s rest => stepFits s && allFit rest

variable {start T current : Term}

def BaseChecked (bk : Book) : Prop :=
  (bk.defs.any fun d => !(operands d.k).isEmpty) = true → numericBase bk = true

theorem step_fits (ok : bk.check = .ok ()) (base : BaseChecked bk)
    (sigs : ∀ d ∈ bk.defs, signature (operands d.k) d.T = true)
    (typed : Typed bk [] start T) (steps : Reached bk start current)
    (s : Step bk t u) (pos : ∀ z, Position t z → Position current z) : stepFits s = true := by
  induction s with
  | @calls k body args result g vs _ =>
    rw [stepFits]
    by_cases empty : operands k = []
    · rw [empty]; rfl
    rw [lookup, Option.map_eq_some_iff] at g
    obtain ⟨d,getD,rfl⟩ := g
    have found := getD
    rw [get_find] at found
    have key := List.find?_some found
    change (d.k == k) = true at key
    have eq := eq_of_beq key
    have mem := List.mem_of_find?_eq_some found
    have sg := sigs d mem
    rw [eq] at sg
    have num := base (List.any_eq_true.mpr ⟨d,mem,by simp [eq, empty]⟩)
    exact fitArgs_of_matches (safe ok num getD sg typed steps (pos _ .here) (values_iff.mp vs))
  | in_function _ ih => exact ih (fun z p => pos z (.fn p))
  | in_argument _ _ _ ih => exact ih (fun z p => pos z (.arg p))
  | in_first _ _ ih => exact ih (fun z p => pos z (.fst p))
  | in_second _ _ ih => exact ih (fun z p => pos z (.snd p))
  | in_let _ _ ih => exact ih (fun z p => pos z (.bound p))
  | in_proof _ ih => exact ih (fun z p => pos z (.proof p))
  | in_left _ ih => exact ih (fun z p => pos z (.left p))
  | in_right _ _ ih => exact ih (fun z p => pos z (.right p))
  | _ => rfl

theorem all_fit (ok : bk.check = .ok ()) (base : BaseChecked bk)
    (sigs : ∀ d ∈ bk.defs, signature (operands d.k) d.T = true)
    (typed : Typed bk [] start T) (run : Evaluates bk start v) : allFit run = true := by
  suffices ∀ {a b}, Reached bk start a → ∀ h : Evaluates bk a b, allFit h = true from this .initial run
  intro a b steps h
  induction h with
  | done => rfl
  | step s _ ih =>
    rw [allFit, Bool.and_eq_true]
    exact ⟨step_fits ok base sigs typed steps s (fun _ p => p),
      ih (.next steps (step_sound s))⟩

end Evaluation
