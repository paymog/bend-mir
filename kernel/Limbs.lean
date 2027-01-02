import Std

namespace Limbs

local notation "B" => 65536
local notation "W" => 4294967296

-- End is []; the first entry is the low limb.
abbrev Big := List Nat

@[simp] def value : Big → Nat
  | [] => 0
  | a :: xs => a + B * value xs

@[simp] def Canonical : Big → Prop
  | [] => True
  | a :: xs => a < B ∧ Canonical xs ∧ 0 < a + B * value xs

def Represents (x : Big) (n : Nat) := Canonical x ∧ value x = n

theorem unique {x y : Big} (hx : Canonical x) (hy : Canonical y)
    (h : value x = value y) : x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp at * <;> omega
  | cons a xs ih =>
    cases y with
    | nil => simp at *; omega
    | cons b ys =>
      simp only [Canonical, value] at hx hy h
      rw [show a = b by omega, ih hx.2.1 hy.2.1 (by omega)]

def limb (a : Nat) (xs : Big) : Big :=
  if xs = [] ∧ a = 0 then [] else a :: xs

@[simp] theorem value_limb (a : Nat) (xs : Big) : value (limb a xs) = a + B * value xs := by
  unfold limb; split <;> simp_all

theorem canonical_limb {a : Nat} {xs : Big} (ha : a < B) (hx : Canonical xs) :
    Canonical (limb a xs) := by
  unfold limb; split
  · trivial
  · refine ⟨ha, hx, ?_⟩
    cases xs <;> simp at * <;> omega

theorem mask (s : Nat) : s &&& 65535 = s % B := Nat.and_two_pow_sub_one_eq_mod s 16

def fromWord (w : Nat) := limb (w &&& 65535) (limb (w / B) [])

def toWord : Big → Nat
  | [] => 0
  | [a] => a
  | a :: b :: _ => a + b * B

theorem fromWord_exact {w : Nat} (hw : w < W) : Represents (fromWord w) w := by
  unfold fromWord; rw [mask]
  exact ⟨canonical_limb (by omega) (canonical_limb (by omega) trivial), by simp; omega⟩

theorem toWord_exact {x : Big} (hx : Canonical x) : toWord x = value x % W := by
  match x with
  | [] => rfl
  | [_] | _ :: _ :: _ => simp only [Canonical, toWord, value] at *; omega

theorem word_roundtrip {w : Nat} (hw : w < W) : toWord (fromWord w) = w := by
  obtain ⟨hc, hv⟩ := fromWord_exact hw
  rw [toWord_exact hc, hv, Nat.mod_eq_of_lt hw]

def cmp : Big → Big → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys => match cmp xs ys with
    | .eq => compare a b
    | other => other

theorem cmp_exact {x y : Big} (hx : Canonical x) (hy : Canonical y) :
    cmp x y = compare (value x) (value y) := by
  induction x generalizing y with
  | nil => cases y <;> simp [cmp, Nat.compare_eq_ite_lt] at * <;> omega
  | cons a xs ih =>
    cases y with
    | nil => exact (Nat.compare_eq_gt.mpr hx.2.2).symm
    | cons b ys =>
      rw [cmp, ih hx.2.1 hy.2.1]
      simp only [Nat.compare_eq_ite_lt, value, Canonical] at *
      grind

-- The done flag is folded into a zero carry.
def propagate : Big → Nat → Big
  | [], c => if c = 0 then [] else [c]
  | a :: xs, c => if c = 0 then a :: xs else
      (a + c) % B :: propagate xs (if a + c < B then 0 else 1)

theorem propagate_exact {x : Big} {c : Nat} (hx : Canonical x) (hc : c < B) :
    Represents (propagate x c) (value x + c) := by
  induction x generalizing c with
  | nil => simp [propagate, Represents]; split <;> simp_all <;> omega
  | cons a xs ih =>
    rw [propagate]; split
    · subst c; exact ⟨hx, rfl⟩
    · obtain ⟨hk, hv⟩ := ih hx.2.1 (c := if a + c < B then 0 else 1) (by split <;> decide)
      simp only [Represents, Canonical, value, hk, hv, true_and] at *
      split <;> omega

def scaleAdd : Big → Big → Nat → Nat → Big
  | [], y, _, c => propagate y c
  | a :: xs, y, k, c =>
    let s := k * a + y.headD 0 + c
    s % B :: scaleAdd xs y.tail k (s / B)

theorem scale_fits {k a b c : Nat} (hk : k < B) (ha : a < B) (hb : b < B) (hc : c < B) :
    k * a + b + c < W := by
  have := Nat.mul_le_mul (show k ≤ 65535 by omega) (show a ≤ 65535 by omega)
  omega

theorem scaleAdd_exact {x y : Big} {k c : Nat} (hx : Canonical x) (hy : Canonical y)
    (hp : 0 < k) (hk : k < B) (hc : c < B) :
    Represents (scaleAdd x y k c) (k * value x + value y + c) := by
  induction x generalizing y c with
  | nil => simpa [scaleAdd] using propagate_exact hy hc
  | cons a xs ih =>
    have hb : y.headD 0 < B := by cases y <;> simp_all
    have ht : Canonical y.tail := by cases y <;> simp_all
    have he : value y = y.headD 0 + B * value y.tail := by cases y <;> simp
    let s := k * a + y.headD 0 + c
    have hs : s < W := scale_fits hk hx.1 hb hc
    obtain ⟨htail, hv⟩ := ih hx.2.1 ht (c := s / B) (by omega)
    have eq : s % B + B * value (scaleAdd xs y.tail k (s / B)) =
        k * value (a :: xs) + value y + c := by
      rw [hv, he, value, Nat.mul_add k, Nat.mul_left_comm k 65536]
      dsimp [s]; omega
    have pos := Nat.le_mul_of_pos_left (value (a :: xs)) hp
    have hx' : 0 < value (a :: xs) := hx.2.2
    exact ⟨⟨Nat.mod_lt s (by decide), htail, by rw [eq]; omega⟩, eq⟩

def add (x y : Big) := scaleAdd x y 1 0
def double (x : Big) := scaleAdd x [] 2 0
def succ (x : Big) := propagate x 1

theorem add_exact {x y : Big} (hx : Canonical x) (hy : Canonical y) :
    Represents (add x y) (value x + value y) := by
  simpa [add] using scaleAdd_exact hx hy (k := 1) (c := 0) (by decide) (by decide) (by decide)

theorem double_exact {x : Big} (hx : Canonical x) : Represents (double x) (2 * value x) := by
  simpa [double] using scaleAdd_exact hx (y := []) trivial (k := 2) (c := 0) (by decide) (by decide) (by decide)

theorem succ_exact {x : Big} (hx : Canonical x) : Represents (succ x) (value x + 1) :=
  propagate_exact hx (by decide)

theorem exists_unique (n : Nat) : ∃ x, Represents x n ∧ ∀ y, Represents y n → y = x := by
  have exists_rep : ∃ x, Represents x n := by
    induction n with
    | zero => exact ⟨[], trivial, rfl⟩
    | succ n ih =>
      obtain ⟨x, hx, rfl⟩ := ih
      exact ⟨_, succ_exact hx⟩
  obtain ⟨x, hx, rfl⟩ := exists_rep
  exact ⟨x, ⟨hx, rfl⟩, fun _ hy => unique hy.1 hx hy.2⟩

def mul : Big → Big → Big
  | [], _ => []
  | a :: xs, y =>
    let high := limb 0 (mul xs y)
    if a = 0 then high else scaleAdd y high a 0

theorem mul_exact {x y : Big} (hx : Canonical x) (hy : Canonical y) :
    Represents (mul x y) (value x * value y) := by
  induction x with
  | nil => simp [mul, Represents]
  | cons a xs ih =>
    obtain ⟨ht, hv⟩ := ih hx.2.1
    have hh := canonical_limb (a := 0) (by decide) ht
    simp only [mul, value, Nat.add_mul, Nat.mul_assoc]
    split
    · exact ⟨hh, by simp [*]⟩
    · simpa [hv] using scaleAdd_exact hy hh (k := a) (c := 0) (by omega) hx.1 (by decide)

def decrement : Big → Big
  | [] => []
  | a :: xs => limb (((a + W - 1) % W) % B) (if a = 0 then decrement xs else xs)

theorem pred_exact {x : Big} (hx : Canonical x) : Represents (decrement x) (value x - 1) := by
  induction x with
  | nil => exact ⟨trivial, rfl⟩
  | cons a xs ih =>
    obtain ⟨ht, hv⟩ := ih hx.2.1
    rw [decrement]; split
    · exact ⟨canonical_limb (by omega) ht, by simp only [Canonical, value_limb, value] at *; omega⟩
    · exact ⟨canonical_limb (by omega) hx.2.1, by simp only [Canonical, value_limb, value] at *; omega⟩

def borrow : Big → Big → Nat → Big
  | x, [], c => if c = 1 then decrement x else x
  | [], _ :: _, _ => []
  | a :: xs, b :: ys, c =>
    let d := B + a - b - c
    limb (d % B) (borrow xs ys (1 - d / B))

theorem borrow_exact {x y : Big} {c : Nat} (hx : Canonical x) (hy : Canonical y)
    (hc : c ≤ 1) (hle : value y + c ≤ value x) :
    Represents (borrow x y c) (value x - (value y + c)) := by
  induction y generalizing x c with
  | nil =>
    rw [borrow]; split
    · subst c; exact pred_exact hx
    · rw [show c = 0 by omega]; exact ⟨hx, rfl⟩
  | cons b ys ih =>
    cases x with
    | nil => simp at *; omega
    | cons a xs =>
      simp only [Canonical, value] at hx hy hle
      let d := B + a - b - c
      obtain ⟨ht, hv⟩ := ih hx.2.1 hy.2.1 (c := 1 - d / B) (by omega) (by dsimp [d]; omega)
      simp only [borrow, Represents, value_limb, value]
      exact ⟨canonical_limb (by omega) ht, by dsimp [d] at hv; rw [hv]; omega⟩

def sub (x y : Big) := if cmp x y = .gt then borrow x y 0 else []

theorem sub_exact {x y : Big} (hx : Canonical x) (hy : Canonical y) :
    Represents (sub x y) (value x - value y) := by
  simp only [sub, cmp_exact hx hy, Nat.compare_eq_gt]; split
  · exact borrow_exact hx hy (c := 0) (by decide) (by omega)
  · exact ⟨trivial, by simp; omega⟩

def digitDiv : Big → Nat → Big × Nat
  | [], _ => ([], 0)
  | a :: xs, d =>
    let (q, r) := digitDiv xs d
    let v := r * B + a
    (limb (v / d) q, v % d)

theorem digitDiv_exact {x : Big} {d : Nat} (hx : Canonical x) (hd : 0 < d) (hs : d < B) :
    Canonical (digitDiv x d).1 ∧ (digitDiv x d).2 < d ∧
    (digitDiv x d).2 + d * value (digitDiv x d).1 = value x := by
  induction x with
  | nil => simp [digitDiv, hd]
  | cons a xs ih =>
    obtain ⟨hq, hr, he⟩ := ih hx.2.1
    have ha := hx.1
    let v := (digitDiv xs d).2 * B + a
    have fits : v < W := by dsimp [v]; omega
    have hq' : v / d < B := (Nat.div_lt_iff_lt_mul hd).mpr (by dsimp [v]; omega)
    refine ⟨canonical_limb hq' hq, Nat.mod_lt v hd, ?_⟩
    change v % d + d * value (limb (v / d) (digitDiv xs d).1) = value (a :: xs)
    rw [value_limb, Nat.mul_add, Nat.mul_left_comm d 65536, ← Nat.add_assoc,
        Nat.mod_add_div, value, ← he]
    dsimp [v]; omega

def divBit (wr : Nat × Big) (d : Big) : Nat × Big :=
  let next := scaleAdd wr.2 [] 2 (wr.1 / 32768)
  let w := (2 * wr.1) % B
  if cmp next d = .lt then (w, next) else (w + 1, borrow next d 0)

def bits : Nat → Nat × Big → Big → Nat × Big
  | 0, wr, _ => wr
  | n+1, wr, d => divBit (bits n wr d) d

theorem divBit_exact {wr : Nat × Big} {d : Big} (hw : wr.1 < B)
    (hr : Canonical wr.2) (hd : Canonical d) (hlt : value wr.2 < value d) :
    let out := divBit wr d
    out.1 < B ∧ Canonical out.2 ∧ value out.2 < value d ∧
    ∃ b : Nat, b ≤ 1 ∧ out.1 + B * (value out.2 + value d * b) =
      2 * (wr.1 + B * value wr.2) + b := by
  obtain ⟨hn, hv⟩ := scaleAdd_exact hr (y := []) trivial (k := 2) (c := wr.1 / 32768)
    (by decide) (by decide) (by omega)
  simp only [value, Nat.add_zero] at hv
  simp only [divBit, cmp_exact hn hd, Nat.compare_eq_lt]
  split
  · exact ⟨by dsimp; omega, hn, by dsimp; omega, 0, by decide, by simp only [Nat.mul_zero]; omega⟩
  · obtain ⟨hc, he⟩ := borrow_exact hn hd (c := 0) (by decide) (by omega)
    exact ⟨by dsimp; omega, hc, by dsimp; omega, 1, by decide, by simp only [Nat.mul_one]; omega⟩

-- q counts the quotient bits already inserted into the low end of w.
theorem bits_exact (n : Nat) {a : Nat} {r d : Big} (ha : a < B)
    (hr : Canonical r) (hd : Canonical d) (hlt : value r < value d) :
    let out := bits n (a, r) d
    out.1 < B ∧ Canonical out.2 ∧ value out.2 < value d ∧
    ∃ q : Nat, q < 2^n ∧ out.1 + B * (value out.2 + value d * q) =
      2^n * (a + B * value r) + q := by
  induction n with
  | zero => exact ⟨ha, hr, hlt, 0, by decide, by simp [bits]⟩
  | succ n ih =>
    obtain ⟨hw, hc, hl, q, hq, he⟩ := ih
    obtain ⟨hw', hc', hl', b, hb, he'⟩ := divBit_exact hw hc hd hl
    refine ⟨hw', hc', hl', 2*q+b, by rw [Nat.pow_succ]; omega, ?_⟩
    rw [bits, Nat.mul_add (value d), Nat.mul_left_comm (value d) 2,
        Nat.pow_succ, Nat.mul_comm (2^n) 2, Nat.mul_assoc 2]
    omega

def longStep (qr : Big × Big) (a : Nat) (d : Big) (count : Nat := 16) : Big × Big :=
  let wr := bits count (a, qr.2) d
  (limb wr.1 qr.1, wr.2)

def Division (qr : Big × Big) (n d : Nat) : Prop :=
  Canonical qr.1 ∧ Canonical qr.2 ∧ value qr.2 < d ∧ value qr.2 + d * value qr.1 = n

private theorem finishStep {wr : Nat × Big} {d n : Nat} {high : Big} (hh : Canonical high)
    (hw : wr.1 < B) (hc : Canonical wr.2) (hlt : value wr.2 < d)
    (h : ∃ q : Nat, q < B ∧ wr.1 + B * (value wr.2 + d * q) = B * n + q) :
    Division (limb wr.1 high, wr.2) (n + B * (d * value high)) d := by
  obtain ⟨q, hq, he⟩ := h
  have eq : wr.1 = q := by omega
  refine ⟨canonical_limb hw hh, hc, hlt, ?_⟩
  simp only [value_limb, eq, Nat.mul_add d, Nat.mul_left_comm d 65536]
  omega

theorem longStep_exact {qr : Big × Big} {a : Nat} {d : Big} {n count : Nat}
    (h : Division qr n (value d)) (ha : a < B) (hd : Canonical d) (width : 2^count = B) :
    Division (longStep qr a d count) (a + B * n) (value d) := by
  obtain ⟨hq, hr, hl, he⟩ := h
  obtain ⟨hw, hc, hlt, hbits⟩ := bits_exact count ha hr hd hl
  rw [width] at hbits
  rw [← he, Nat.mul_add, ← Nat.add_assoc]
  exact finishStep (n := a + B * value qr.2) hq hw hc hlt hbits

def longDiv : Big → Big → Big × Big
  | [], _ => ([], [])
  | a :: xs, d => if cmp (a :: xs) d = .lt then ([], a :: xs)
                  else longStep (longDiv xs d) a d

theorem longDiv_exact {x d : Big} (hx : Canonical x) (hd : Canonical d) (hp : 0 < value d) :
    Division (longDiv x d) (value x) (value d) := by
  induction x with
  | nil => simp [longDiv, Division, hp]
  | cons a xs ih =>
    simp only [longDiv, cmp_exact hx hd, Nat.compare_eq_lt]
    split
    · exact ⟨trivial, hx, by assumption, by simp⟩
    · exact longStep_exact (ih hx.2.1) hx.1 hd (count := 16) rfl

def divmod (x : Big) : Big → Big × Big
  | [] => ([], x)
  | [a] => let (q, r) := digitDiv x a; (q, limb r [])
  | a :: b :: ys => longDiv x (a :: b :: ys)

theorem divmod_exact {x y : Big} (hx : Canonical x) (hy : Canonical y) :
    Represents (divmod x y).1 (value x / value y) ∧
    Represents (divmod x y).2 (value x % value y) := by
  cases y with
  | nil => simp [divmod, Represents, hx]
  | cons a ys =>
    have hp : 0 < value (a :: ys) := hy.2.2
    have h : Division (divmod x (a :: ys)) (value x) (value (a :: ys)) := by
      cases ys with
      | nil =>
        simp at hp
        obtain ⟨hq, hr, he⟩ := digitDiv_exact hx hp hy.1
        exact ⟨hq, canonical_limb (Nat.lt_trans hr hy.1) trivial,
          by simpa [divmod] using hr, by simpa [divmod] using he⟩
      | cons b zs => exact longDiv_exact hx hy hp
    obtain ⟨hq, hr, hl, he⟩ := h
    obtain ⟨eq, er⟩ := (Nat.div_mod_unique hp).mpr ⟨he, hl⟩
    exact ⟨⟨hq, eq.symm⟩, ⟨hr, er.symm⟩⟩

def factor (k bit power : Nat) := if k &&& bit = 0 then 1 else power

def powers (k : Nat) :=
  (factor k 1 2 * factor k 2 4 * factor k 4 16 * factor k 8 256 * factor k 16 B) % W

def powerOfTwo : Big → Nat
  | [] => 1
  | [k] => if k < 32 then powers k else 0
  | _ :: _ :: _ => 0

private theorem powers_small : ∀ k : Fin 32, powers k.val = 2^k.val := by decide

theorem powerOfTwo_exact {x : Big} (hx : Canonical x) :
    powerOfTwo x = if value x < 32 then 2^value x else 0 := by
  match x with
  | [] => rfl
  | [k] =>
    change (if k < 32 then powers k else 0) = if k < 32 then 2^k else 0
    split
    · exact powers_small ⟨k, by assumption⟩
    · rfl
  | a :: b :: xs =>
    split
    · simp only [Canonical, value] at *; omega
    · rfl

def shln (x : Nat) (n : Big) := x * powerOfTwo n % W
def shrn (x : Nat) (n : Big) := x / powerOfTwo n

theorem shln_exact {n : Big} (hn : Canonical n) (x : Nat) :
    shln x n = (x <<< value n) % W := by
  rw [shln, powerOfTwo_exact hn, Nat.shiftLeft_eq]
  split
  · rfl
  · have h : W ∣ 2^value n := Nat.pow_dvd_pow 2 (show 32 ≤ value n by omega)
    rw [Nat.mul_zero, Nat.zero_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd h x)]

theorem shrn_exact {n : Big} {x : Nat} (hn : Canonical n) (hx : x < W) :
    shrn x n = x >>> value n := by
  rw [shrn, powerOfTwo_exact hn, Nat.shiftRight_eq_div_pow]
  split
  · rfl
  · have h : W ≤ 2^value n := Nat.pow_le_pow_right (by decide : 0 < 2) (show 32 ≤ value n by omega)
    rw [Nat.div_zero, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx h)]

end Limbs
