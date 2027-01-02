import Evaluation
import Limbs

namespace LimbTerms
open Term Quan Numeric Evaluation Limbs

variable {bk : Book} {x y : Big} {m n : Nat} {t : Term}

def cell (lo hi : Term) := Tup Q1 (Lab "Limb") (Tup Q1 lo (Tup Q1 hi (Lab "()")))

def encode : Big → Term
  | [] => nilTag "End"
  | a :: xs => cell (u32Term a) (encode xs)

private theorem word_number (k a : Nat) (h : a < 2^k) :
    worth (bitsOf (wordOf (toBits k a))) = a := by
  induction k generalizing a with
  | zero => simp at h; subst a; rfl
  | succ k ih =>
    rw [Nat.pow_succ] at h
    have tail := ih (a / 2) (by omega)
    by_cases e : a % 2 = 1 <;> simp [toBits, wordOf, nilTag, bitsOf, worth, e, tail] <;> omega

theorem number_u32 (h : n < 4294967296) : numberOf (u32Term n) = n := by
  change worth (bitsOf (wordOf (toBits 32 n))) % 4294967296 = n
  rw [word_number 32 n h, Nat.mod_eq_of_lt h]

private def extract : Term → Big
  | Tup _ _ (Tup _ a (Tup _ xs _)) => numberOf a :: extract xs
  | _ => []

private theorem extract_encode (h : Canonical x) : extract (encode x) = x := by
  induction x with
  | nil => rfl
  | cons a xs ih =>
    change numberOf (u32Term a) :: extract (encode xs) = _
    rw [number_u32 (Nat.lt_trans h.1 (by decide)), ih h.2.1]

theorem injective (hx : Canonical x) (hy : Canonical y) (e : encode x = encode y) : x = y := by
  rw [← extract_encode hx, e, extract_encode hy]

def digits (n : Nat) : Big :=
  if n = 0 then [] else n % 65536 :: digits (n / 65536)
termination_by n
decreasing_by omega

theorem digits_exact (n : Nat) : Represents (digits n) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [digits]; split
    · subst n; exact ⟨trivial, rfl⟩
    · obtain ⟨hc,hv⟩ := ih (n / 65536) (by omega)
      exact ⟨⟨by omega, hc, by omega⟩, by rw [value, hv]; omega⟩

def big (n : Nat) := encode (digits n)

theorem encode_exact (h : Represents x n) : encode x = big n := by
  obtain ⟨hc,hv⟩ := digits_exact n
  exact congrArg encode (unique h.1 hc (h.2.trans hv.symm))

theorem big_inj : big m = big n ↔ m = n := by
  obtain ⟨hm,em⟩ := digits_exact m
  obtain ⟨hn,en⟩ := digits_exact n
  exact ⟨fun e => em.symm.trans ((congrArg value (injective hm hn e)).trans en), congrArg big⟩

-- Compare the entire term: extracting numbers alone ignores tags, quantities and padding.
def decode (t : Term) : Option Big :=
  let n := value (extract t)
  if t = big n then some (digits n) else none

theorem decode_iff : decode t = some x ↔ Canonical x ∧ t = encode x := by
  constructor
  · simp only [decode]; split
    · intro e; cases Option.some.inj e
      exact ⟨(digits_exact _).1, by assumption⟩
    · simp
  · rintro ⟨hx,rfl⟩
    have d := digits_exact (value x)
    simp only [decode, big, extract_encode hx, unique d.1 hx d.2, ↓reduceIte]

theorem decode_big (n : Nat) : decode (big n) = some (digits n) :=
  decode_iff.mpr ⟨(digits_exact n).1, rfl⟩

def lower (t : Term) : Option Term :=
  if isWidth (sizeOfNat t) t then some (big (sizeOfNat t)) else none

theorem lower_iff {u : Term} : lower t = some u ↔ ∃ n, t = width n ∧ u = big n := by
  constructor
  · unfold lower; split
    · exact fun e => ⟨_, width_iff.mp ‹_›, (Option.some.inj e).symm⟩
    · simp
  · rintro ⟨n,rfl,rfl⟩; simp [lower, nat_exact, width_iff]

theorem lower_typed (base : NatBase bk) (v : Value bk t) (h : Typed bk [] t (Ref "Nat")) :
    lower t = some (big (sizeOfNat t)) := by
  obtain ⟨n,rfl⟩ := Numeric.nat base v h
  exact lower_iff.mpr ⟨n,rfl,by rw [nat_exact]⟩

theorem zero : big 0 = nilTag "End" := (encode_exact (x := []) ⟨trivial,rfl⟩).symm

theorem from_word (h : n < 4294967296) : encode (fromWord (numberOf (u32Term n))) = big n := by
  rw [number_u32 h]; exact encode_exact (fromWord_exact h)

theorem to_word (h : Represents x n) : u32Term (toWord x) = u32Term (n % 4294967296) := by
  rw [toWord_exact h.1, h.2]

def successor (t : Term) := (decode t).map (encode ∘ Limbs.succ)
def predecessor (t : Term) := (decode t).map (encode ∘ decrement)

theorem succ_exact (n : Nat) : successor (big n) = some (big (n+1)) := by
  rw [successor, decode_big, Option.map_some]
  obtain ⟨hc,hv⟩ := digits_exact n
  exact congrArg some (encode_exact (by simpa only [hv] using Limbs.succ_exact hc))

theorem pred_exact (n : Nat) : predecessor (big n) = some (big (n-1)) := by
  rw [predecessor, decode_big, Option.map_some]
  obtain ⟨hc,hv⟩ := digits_exact n
  exact congrArg some (encode_exact (by simpa only [hv] using Limbs.pred_exact hc))

theorem lower_zero : lower (nilTag "Zero") = some (nilTag "End") :=
  lower_iff.mpr ⟨0,rfl,zero.symm⟩

theorem lower_succ {u : Term} (h : lower t = some u) :
    lower (cons "Succ" t) = successor u ∧ predecessor (big (sizeOfNat t + 1)) = some u := by
  obtain ⟨n,rfl,rfl⟩ := lower_iff.mp h
  rw [nat_exact, succ_exact, pred_exact, Nat.add_sub_cancel]
  exact ⟨lower_iff.mpr ⟨n+1,rfl,rfl⟩,rfl⟩

private theorem word_data (bs : List Bool) : Data (wordOf bs) := by
  induction bs with
  | nil => exact .tup (fun _ => .lab) .lab
  | cons b bs ih =>
    exact .tup (fun _ => .lab) (.tup (fun _ => .tup (fun _ => .lab) .lab) (.tup (fun _ => ih) .lab))

theorem data (x : Big) : Data (encode x) := by
  induction x with
  | nil => exact .tup (fun _ => .lab) .lab
  | cons a xs ih =>
    have w : Data (u32Term a) := .tup (fun _ => .lab) (.tup (fun _ => word_data _) .lab)
    exact .tup (fun _ => .lab) (.tup (fun _ => w) (.tup (fun _ => ih) .lab))

theorem isValue (x : Big) : Value bk (encode x) := by
  suffices ∀ {t}, Data t → Value bk t from this (data x)
  intro t h
  induction h with
  | lab => exact .lab
  | rfl => exact .rfl
  | tup _ _ ha hb => exact .tup ha hb

private theorem typedTag {name tag : String} {tags : List String} {body ty fields : Term}
    (outer : Conv bk ty (tagged name tags)) (mem : tag ∈ tags)
    (inner : Conv bk (arm name tag) body) (h : Typed bk [] fields body) :
    Typed bk [] (Tup Q1 (Lab tag) fields) ty := by
  apply Typed.conv _ (.conv (csym outer))
  apply Typed.tup (.lab mem)
  exact .conv h (.conv (csym inner))

private theorem typedUnit : Typed bk [] (Lab "()") unitTy := .lab (by simp)

private theorem typedBit (base : Base bk) (b : Bool) :
    Typed bk [] (nilTag (if b then "True" else "False")) (Ref "Bool") := by
  cases b
  · exact typedTag base.bool (by simp) base.off typedUnit
  · exact typedTag base.bool (by simp) base.on typedUnit

private theorem typedWord (base : Base bk) (k : Nat) (hk : k ≤ 32) (a : Nat) :
    Typed bk [] (wordOf (toBits k a)) (wordTy k) := by
  induction k generalizing a with
  | zero => exact typedTag base.empty (by simp) base.nil typedUnit
  | succ k ih =>
    obtain ⟨c,s⟩ := base.cell k (by omega)
    have fields : Typed bk [] (Tup Q1 (nilTag (if a % 2 == 1 then "True" else "False"))
        (Tup Q1 (wordOf (toBits k (a / 2))) (Lab "()"))) (wordBody k) := by
      apply Typed.tup (typedBit base (a % 2 == 1))
      simp only [inst, Term.sub, wordTy, widthClosed k _, unitTy]
      exact .tup (ih (by omega) _) typedUnit
    apply Typed.conv _ (.conv (csym c))
    rw [toBits, wordOf]
    apply Typed.tup (.lab (by simp))
    simp only [inst, Term.sub, widthClosed k _, Subst.one]
    exact .conv fields (.conv (csym s))

theorem typedU32 (base : Base bk) (a : Nat) : Typed bk [] (u32Term a) (Ref "U32") :=
  typedTag base.u32 (by simp) base.wrap (.tup (typedWord base 32 (by decide) a) typedUnit)

-- The type name can be qualified by the importing book.
def fields (name : String) := Sig Q1 (Ref "U32") (Sig Q1 (Ref name) unitTy)

def check (bk : Book) (name : String) :=
  sameType bk (Ref name) (tagged name ["End", "Limb"]) &&
  sameType bk (arm name "End") unitTy && sameType bk (arm name "Limb") (fields name)

theorem typed (base : Base bk) {name : String} (ok : check bk name = true) (x : Big) :
    Typed bk [] (encode x) (Ref name) := by
  have sees : Sees bk bk := fun k d h => ⟨d.o, h, (base.wt _ _ h).2.2⟩
  have cv {x y} (h : sameType bk x y = true) : Conv bk x y := conv_sound sees h
  simp only [check, Bool.and_eq_true] at ok
  obtain ⟨⟨c,e⟩,l⟩ := ok
  induction x with
  | nil => exact typedTag (cv c) (by simp) (cv e) typedUnit
  | cons a xs ih =>
    exact typedTag (cv c) (by simp) (cv l) (.tup (typedU32 base a) (.tup ih typedUnit))

def isZeroBody := Prj (Mat "End" (Mat "()" (nilTag "True") Efq)
  (Mat "Limb" (Prj (Lam Q1 (Prj (Lam Q1 (Mat "()" (nilTag "False") Efq))))) Efq))

theorem is_zero (n : Nat) :
    Walk bk isZeroBody [] [(Q1, big n)] (some (nilTag (if n = 0 then "True" else "False"))) := by
  apply walk_sound
  cases n with
  | zero => rw [zero]; rfl
  | succ n => rw [big, digits, ite_eq_right (Nat.succ_ne_zero n), ite_eq_right (Nat.succ_ne_zero n)]; rfl

-- Restore one layer only. The successor branch binds a Big, not a unary tail.
def expose (t : Term) : Option Term := do
  let x ← decode t
  match x with
  | [] => some (nilTag "Zero")
  | _ :: _ => some (cons "Succ" (encode (decrement x)))

theorem expose_zero : expose (big 0) = some (width 0) := by
  rw [expose, decode_big, digits, ite_eq_left rfl]; rfl

theorem expose_succ (n : Nat) : expose (big (n+1)) = some (cons "Succ" (big n)) := by
  have e := pred_exact (n+1)
  rw [predecessor, decode_big, Option.map_some, Nat.add_sub_cancel] at e
  rw [expose, decode_big]
  rw [digits, ite_eq_right (Nat.succ_ne_zero n)] at e ⊢
  exact congrArg (fun t => some (cons "Succ" t)) (Option.some.inj e)

def natCase (z s : Term) := Prj (Mat "Zero" (Mat "()" z Efq)
  (Mat "Succ" (Prj (Lam Q1 (Mat "()" s Efq))) Efq))

variable {z s : Term} {env : Env} {args : List Arg} {out : Option Term}

theorem walk_zero :
    Walk bk (natCase z s) env ((Q1, width 0) :: args) out ↔ Walk bk z env args out := by
  rw [← walk_iff, ← walk_iff]; rfl

theorem walk_succ :
    Walk bk (natCase z s) env ((Q1, cons "Succ" t) :: args) out ↔
      Walk bk s (t :: env) args out := by
  rw [← walk_iff, ← walk_iff]; rfl

theorem match_exact (n : Nat) :
    (∃ u, expose (big n) = some u ∧ Walk bk (natCase z s) env ((Q1,u) :: args) out) ↔
      match n with
      | 0 => Walk bk z env args out
      | k+1 => Walk bk s (big k :: env) args out := by
  cases n <;> simp [expose_zero, expose_succ, walk_zero, walk_succ]

end LimbTerms
