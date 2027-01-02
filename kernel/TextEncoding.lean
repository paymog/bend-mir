import Protocol

namespace TextEncoding
open Term Quan Numeric Evaluation Responses Protocol

-- RFC 3629, with U+FFFD for each non-scalar Chr payload.
def scalar (n : Nat) : Prop := n < 0xD800 ∨ (0xE000 ≤ n ∧ n ≤ 0x10FFFF)
instance (n : Nat) : Decidable (scalar n) := by unfold scalar; infer_instance

def clean (n : Nat) := if scalar n then n else 0xFFFD

def encode (n : Nat) : List Nat :=
  if n < 0x80 then [n]
  else if n < 0x800 then [0xC0 + n / 64, 0x80 + n % 64]
  else if n < 0x10000 then [0xE0 + n / 4096, 0x80 + n / 64 % 64, 0x80 + n % 64]
  else [0xF0 + n / 262144, 0x80 + n / 4096 % 64, 0x80 + n / 64 % 64, 0x80 + n % 64]

theorem byte_range {n b : Nat} (h : scalar n) (m : b ∈ encode n) : b < 256 := by
  unfold scalar at h
  unfold encode at m
  repeat' first | split at m | (simp at m; omega)

private def tuple (tag : String) (a b : Term) := Tup Q1 (Lab tag) (Tup Q1 a (Tup Q1 b (Lab "()")))
def text : List Nat → Term
  | [] => nilTag "SNil"
  | x :: xs => tuple "SCon" (cons "Chr" (u32Term x)) (text xs)

private def lit (n : Nat) := Ref ("U32.lit" ++ toString n)
private def bin (k : String) (x y : Term) := App Q1 (call k x) y
private def lt (x : Term) (n : Nat) := bin "U32.is__lt" x (lit n)
private def shr (x : Term) (n : Nat) := bin "U32.shrn" x (width n)
private def lead (x : Term) (n k : Nat) := bin "U32.add" (shr x n) (lit k)
def bits := App Q2 (Ref "io.bits")
def letter (x xs : Term) := App Q1 (App Q2 (Ref "io.letter") x) xs
def utf8 := bin "io.utf8"
private def choose (k : String) (n : Nat) (x xs : Term) := App Q1 (App Q2 (call k (lt x n)) x) xs
private def above (x : Term) := App Q2 (call "io.above" (lt x 55296)) x
private def pick (c a b : Term) := App Q1 (App Q1 (App Q1 (App Q0 (Ref "Bool.pick") (Ref "U32")) c) a) b
private def test (x : Term) := pick (lt x 57344) (lit 65533) (pick (lt x 1114112) x (lit 65533))
private def branch (tag : String) (b : Term) := Mat tag (Mat "()" b Efq)
private def casesOf (yes no : Term) := Prj (branch "True" yes (branch "False" no Efq))
private def stage (yes no : Term) := casesOf (Lam Q2 (Lam Q1 yes)) (Lam Q2 (Lam Q1 no))
private def tail2 (x xs : Term) := tuple "Con" (bits (shr x 6)) (tuple "Con" (bits x) xs)
private def short3 (x xs : Term) := tuple "Con" (lead x 12 224) (tail2 x xs)
private def long4 (x xs : Term) := tuple "Con" (lead x 18 240) (tuple "Con" (bits (shr x 12)) (tail2 x xs))
private def short2 (x xs : Term) := tuple "Con" (lead x 6 192) (tuple "Con" (bits x) xs)
private def bitsBody := Lam Q2 (bin "U32.add" (bin "U32.and" (Var 0) (lit 63)) (lit 128))
private def pickBody := Lam Q0 (Prj (branch "False" (Lam Q1 (Lam Q1 (Var 0)))
  (branch "True" (Lam Q1 (Lam Q1 (Var 1))) Efq)))
private def aboveBody := casesOf (Lam Q2 (Var 0)) (Lam Q2 (test (Var 0)))
private def letterBody := Lam Q2 (Lam Q1 (choose "io.one" 128 (Var 1) (Var 0)))
private def utf8Body :=
  let recur := letter (above (Var 2)) (utf8 (Var 1) (Var 0))
  let rest := Prj (Lam Q1 (Mat "()" (Lam Q1 recur) Efq))
  let chr := Prj (Mat "Chr" (Prj (Lam Q2 (Mat "()" rest Efq))) Efq)
  Prj (branch "SNil" (Lam Q1 (Var 0)) (Mat "SCon" (Prj chr) Efq))

def entries : List (String × Term) :=
  [("io.bits", bitsBody), ("io.three", stage (short3 (Var 1) (Var 0)) (long4 (Var 1) (Var 0))),
   ("io.two", stage (short2 (Var 1) (Var 0)) (choose "io.three" 65536 (Var 1) (Var 0))),
   ("io.one", stage (tuple "Con" (Var 1) (Var 0)) (choose "io.two" 2048 (Var 1) (Var 0))),
   ("Bool.pick", pickBody), ("io.above", aboveBody), ("io.letter", letterBody),
   ("io.utf8", utf8Body), ("io.line", tuple "Con" (lit 10) (listTerm []))]

private def literals := [10,63,128,192,224,240,2048,55296,57344,65533,65536,1114112]
def checks (bk : Book) :=
  entries.all (fun (k,b) => decide ((bk.get k).map Def.v = some b)) &&
  literals.all fun n => decide ((bk.get ("U32.lit" ++ toString n)).map Def.v = some (u32Term n))

private def flag (b : Bool) := nilTag (if b then "True" else "False")

-- Only these four numeric applications have specialized semantics.
inductive Op : String → Term → Term → Term → Prop where
  | add (x y : Nat) : Op "U32.add" (u32Term x) (u32Term y) (u32Term ((x + y) % 4294967296))
  | mask (x : Nat) : Op "U32.and" (u32Term x) (u32Term 63) (u32Term (x &&& 63))
  | shift (x n : Nat) : Op "U32.shrn" (u32Term x) (width n) (u32Term ((x % 4294967296) >>> n))
  | less (x y : Nat) : Op "U32.is__lt" (u32Term x) (u32Term y) (flag (decide (x % 4294967296 < y % 4294967296)))


inductive Run (bk : Book) : Term → Term → Prop where
  | refl : Run bk a a
  | step : Eval bk a b → Run bk a b
  | trans : Run bk a b → Run bk b c → Run bk a c
  | fn : Run bk a b → Run bk (App q a t) (App q b t)
  | arg : Value bk t → q.live = true → Run bk a b → Run bk (App q t a) (App q t b)
  | fst : Run bk a b → Run bk (Tup Q1 a t) (Tup Q1 b t)
  | snd : Value bk t → Run bk a b → Run bk (Tup Q1 t a) (Tup Q1 t b)
  | op : Op k c d t → Run bk a c → Run bk b d → Run bk (bin k a b) t

variable {bk : Book} {a b c d t : Term} {k : String}
def NumericCorrect (bk : Book) := ∀ {k a b c d t}, Op k c d t →
  Reached bk a c → Reached bk b d → Reached bk (bin k a b) t

theorem Run.reached (num : NumericCorrect bk) (h : Run bk a b) : Reached bk a b := by
  induction h with
  | refl => exact .initial
  | step e => exact .next .initial e
  | trans _ _ x y => exact follow x y
  | op o _ _ x y => exact num o x y
  | fn r h => clear r; induction h with
    | initial => exact .initial
    | next _ e ih => exact .next ih (.app_f e)
  | arg v l r h => clear r; induction h with
    | initial => exact .initial
    | next _ e ih => exact .next ih (.app_x v l e)
  | fst r h => clear r; induction h with
    | initial => exact .initial
    | next _ e ih => exact .next ih (.tup_a rfl e)
  | snd v r h => clear r; induction h with
    | initial => exact .initial
    | next _ e ih => exact .next ih (.tup_b (fun _ => v) e)

private theorem body (ok : checks bk = true) (mem : (k,t) ∈ entries) :
    (bk.get k).map Def.v = some t := by
  simp only [checks, Bool.and_eq_true, List.all_eq_true] at ok
  exact of_decide_eq_true (ok.1 _ mem)

private theorem literalStep (ok : checks bk = true) {n : Nat} (mem : n ∈ literals) :
    Eval bk (lit n) (u32Term n) := by
  simp only [checks, Bool.and_eq_true, List.all_eq_true] at ok
  exact reduce (args := []) (of_decide_eq_true (ok.2 _ mem)) .nil rfl

private theorem literal (ok : checks bk = true) {n : Nat} (mem : n ∈ literals) : Run bk (lit n) (u32Term n) :=
  .step (literalStep ok mem)

private theorem waiting {args : List Arg} (g : (bk.get k).map Def.v = some t)
    (vs : Values bk args) (w : walk t [] args = .needsMore) : Value bk (spine (Ref k) args) := by
  obtain ⟨_,get,rfl⟩ := Option.map_eq_some_iff.mp g
  exact .call get vs (walk_sound (o := none) w)

private theorem data (n : Nat) : isData (u32Term n) = true := by
  have h (bs : List Bool) : Data (wordOf bs) := by
    induction bs with
    | nil => exact .tup (fun _ => .lab) .lab
    | cons b bs ih => exact .tup (fun _ => .lab) (.tup (fun _ => .tup (fun _ => .lab) .lab) (.tup (fun _ => ih) .lab))
  exact data_iff.mpr (.tup (fun _ => .lab) (.tup (fun _ => h _) .lab))

private theorem push {n : Nat} {xs : List Nat} (x : Run bk a (u32Term n)) (tail : Run bk b (listTerm xs)) :
    Run bk (tuple "Con" a b) (listTerm (n :: xs)) :=
  .snd .lab (.trans (.fst x) (.snd (numValue _) (.fst tail)))

theorem line (ok : checks bk = true) : Reached bk (Ref "io.line") (listTerm [10]) :=
  .next (.next .initial (reduce (args := []) (body ok (k := "io.line") (t := tuple "Con" (lit 10) (listTerm []))
    (by simp [entries])) .nil rfl)) (.tup_b (fun _ => .lab) (.tup_a rfl (literalStep ok (n := 10) (by decide))))

private theorem ofReached (h : Reached bk a b) : Run bk a b := by
  induction h with
  | initial => exact .refl
  | next _ e ih => exact .trans ih (.step e)

variable {x n : Nat}

theorem bits_exact (ok : checks bk = true) (h : Run bk a (u32Term x)) :
    Run bk (bits a) (u32Term (128 + x % 64)) := by
  have g := body ok (k := "io.bits") (t := bitsBody) (by simp [entries])
  refine .trans (.arg (waiting (args := []) g .nil rfl) rfl h) ?_
  have step : Eval bk (bits (u32Term x)) (bin "U32.add" (bin "U32.and" (u32Term x) (lit 63)) (lit 128)) := by
    refine reduce (args := [(Q2,u32Term x)]) g (.cons (fun _ => numValue _) .nil) ?_
    rw [bitsBody, walk, accepts, data]; rfl
  have eq : (x &&& 63) = x % 64 := Nat.and_two_pow_sub_one_eq_mod x 6
  rw [show 128 + x % 64 = ((x &&& 63) + 128) % 4294967296 by omega]
  exact .trans (.step step) (.op (.add _ 128) (.op (.mask x) .refl (literal ok (by decide))) (literal ok (by decide)))

private theorem shift (h : x < 4294967296) (n : Nat) :
    Run bk (shr (u32Term x) n) (u32Term (x / 2^n)) := by
  have r : Run bk (shr (u32Term x) n) (u32Term ((x % 4294967296) >>> n)) := .op (.shift x n) .refl .refl
  rwa [Nat.mod_eq_of_lt h, Nat.shiftRight_eq_div_pow] at r

private theorem leading (ok : checks bk = true) (h : x ≤ 1114111) (n m : Nat)
    (mem : m ∈ literals) (small : m ≤ 240) :
    Run bk (lead (u32Term x) n m) (u32Term (m + x / 2^n)) := by
  have := Nat.div_le_self x (2^n)
  rw [Nat.add_comm m, ← Nat.mod_eq_of_lt (show x / 2^n + m < 4294967296 by omega)]
  exact .op (.add _ m) (shift (by omega) _) (literal ok mem)

private theorem less (ok : checks bk = true) (h : x < 4294967296) (mem : n ∈ literals) (bound : n < 4294967296) :
    Run bk (lt (u32Term x) n) (flag (decide (x < n))) := by
  have r : Run bk (lt (u32Term x) n) (flag (decide (x % 4294967296 < n % 4294967296))) :=
    .op (.less x n) .refl (literal ok mem)
  rwa [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt bound] at r

private theorem select (ok : checks bk = true) (h : x < 4294967296) (mem : n ∈ literals)
    (bound : n < 4294967296) {yes no : Term} (g : (bk.get k).map Def.v = some (stage a b))
    (xs : List Nat)
    (hy : walk a [listTerm xs, u32Term x] [] = .reaches yes)
    (hn : walk b [listTerm xs, u32Term x] [] = .reaches no) :
    Run bk (choose k n (u32Term x) (listTerm xs)) (if x < n then yes else no) := by
  refine .trans (.fn (.fn (.arg (waiting (args := []) g .nil rfl) rfl (less ok h mem bound)))) ?_
  have vs (z : Bool) : Values bk [(Q1,flag z),(Q2,u32Term x),(Q1,listTerm xs)] :=
    .cons (fun _ => .tup (fun _ => .lab) .lab) (.cons (fun _ => numValue _) (.cons (fun _ => dataValue _) .nil))
  refine .step (reduce g (vs (decide (x < n))) ?_)
  split
  · rw [decide_eq_true ‹x < n›]
    change walk (Lam Q2 (Lam Q1 a)) [] [(Q2,u32Term x),(Q1,listTerm xs)] = _
    rw [walk, accepts, data]; exact hy
  · rw [decide_eq_false ‹¬ x < n›]
    change walk (Lam Q2 (Lam Q1 b)) [] [(Q2,u32Term x),(Q1,listTerm xs)] = _
    rw [walk, accepts, data]; exact hn

theorem letter_exact (ok : checks bk = true) (valid : scalar x) (xs : List Nat) :
    Run bk (letter (u32Term x) (listTerm xs)) (listTerm (encode x ++ xs)) := by
  have bound : x ≤ 1114111 := by unfold scalar at valid; omega
  have h : x < 4294967296 := by omega
  have g := body ok (k := "io.letter") (t := letterBody) (by simp [entries])
  have first : Eval bk (letter (u32Term x) (listTerm xs)) (choose "io.one" 128 (u32Term x) (listTerm xs)) := by
    refine reduce (args := [(Q2,u32Term x),(Q1,listTerm xs)]) g
      (.cons (fun _ => numValue _) (.cons (fun _ => dataValue _) .nil)) ?_
    rw [letterBody, walk, accepts, data]; rfl
  refine .trans (.step first) ?_
  unfold encode
  let w := u32Term x
  let s := listTerm xs
  refine .trans (select ok h (n := 128) (by decide) (by decide)
    (a := tuple "Con" (Var 1) (Var 0)) (b := choose "io.two" 2048 (Var 1) (Var 0))
    (yes := tuple "Con" w s) (no := choose "io.two" 2048 w s)
    (body ok (by simp [entries])) xs rfl rfl) ?_
  split
  · exact .refl
  refine .trans (select ok h (n := 2048) (by decide) (by decide)
    (a := short2 (Var 1) (Var 0)) (b := choose "io.three" 65536 (Var 1) (Var 0))
    (yes := short2 w s) (no := choose "io.three" 65536 w s)
    (body ok (by simp [entries])) xs rfl rfl) ?_
  have last := push (xs := xs) (bits_exact ok (x := x) .refl) .refl
  split
  · exact push (leading ok bound 6 192 (by decide) (by decide)) last
  refine .trans (select ok h (n := 65536) (by decide) (by decide)
    (a := short3 (Var 1) (Var 0)) (b := long4 (Var 1) (Var 0))
    (yes := short3 w s) (no := long4 w s)
    (body ok (by simp [entries])) xs rfl rfl) ?_
  have tail := push (bits_exact ok (shift h 6)) last
  split
  · exact push (leading ok bound 12 224 (by decide) (by decide)) tail
  · exact push (leading ok bound 18 240 (by decide) (by decide)) (push (bits_exact ok (shift h 12)) tail)

private theorem pick_exact (ok : checks bk = true) {z : Bool} {i j : Nat}
    (cond : Run bk c (flag z)) (yes : Run bk a (u32Term i)) (no : Run bk b (u32Term j)) :
    Run bk (pick c a b) (u32Term (if z then i else j)) := by
  have g := body ok (k := "Bool.pick") (t := pickBody) (by simp [entries])
  have args : Values bk [(Q0,Ref "U32")] := .cons (by simp [Quan.live]) .nil
  have flags : Values bk [(Q0,Ref "U32"),(Q1,flag z)] :=
    .cons (by simp [Quan.live]) (.cons (fun _ => .tup (fun _ => .lab) .lab) .nil)
  have first : Values bk [(Q0,Ref "U32"),(Q1,flag z),(Q1,u32Term i)] :=
    .cons (by simp [Quan.live]) (.cons (fun _ => .tup (fun _ => .lab) .lab) (.cons (fun _ => numValue _) .nil))
  refine .trans (.fn (.fn (.arg (waiting g args rfl) rfl cond))) ?_
  refine .trans (.fn (.arg (waiting g flags (by cases z <;> rfl)) rfl yes)) ?_
  refine .trans (.arg (waiting g first (by cases z <;> rfl)) rfl no) ?_
  refine .step (reduce (args := [(Q0,Ref "U32"),(Q1,flag z),(Q1,u32Term i),(Q1,u32Term j)]) g
    (.cons (by simp [Quan.live]) (.cons (fun _ => .tup (fun _ => .lab) .lab)
      (.cons (fun _ => numValue _) (.cons (fun _ => numValue _) .nil)))) ?_)
  cases z <;> rfl

theorem above_exact (ok : checks bk = true) (h : x < 4294967296) :
    Run bk (above (u32Term x)) (u32Term (clean x)) := by
  have g := body ok (k := "io.above") (t := aboveBody) (by simp [entries])
  refine .trans (.fn (.arg (waiting (args := []) g .nil rfl) rfl (less ok h (n := 55296) (by decide) (by decide)))) ?_
  have vs (z : Bool) : Values bk [(Q1,flag z),(Q2,u32Term x)] :=
    .cons (fun _ => .tup (fun _ => .lab) .lab) (.cons (fun _ => numValue _) .nil)
  by_cases low : x < 55296
  · rw [decide_eq_true low, clean, ite_eq_left (show scalar x from Or.inl low)]
    refine .step (reduce g (vs true) ?_)
    change walk (Lam Q2 (Var 0)) [] [(Q2,u32Term x)] = _
    rw [walk, accepts, data]; rfl
  rw [decide_eq_false low]
  have e : Eval bk (App Q2 (call "io.above" (flag false)) (u32Term x)) (test (u32Term x)) := by
    refine reduce g (vs false) ?_
    change walk (Lam Q2 (test (Var 0))) [] [(Q2,u32Term x)] = _
    rw [walk, accepts, data]; rfl
  have rep := literal ok (n := 65533) (by decide)
  have eq : clean x = if decide (x < 57344) then 65533 else if decide (x < 1114112) then x else 65533 := by
    simp only [clean, scalar, decide_eq_true_eq]
    split <;> split <;> (try split) <;> omega
  rw [eq]
  exact .trans (.step e) (pick_exact ok (less ok h (by decide) (by decide)) rep
    (pick_exact ok (less ok h (by decide) (by decide)) .refl rep))

private theorem textValue (xs : List Nat) : Value bk (text xs) := by
  induction xs with
  | nil => exact .tup (fun _ => .lab) .lab
  | cons x xs ih =>
    exact .tup (fun _ => .lab)
      (.tup (fun _ => .tup (fun _ => .lab) (.tup (fun _ => numValue _) .lab)) (.tup (fun _ => ih) .lab))

private theorem walk_cons (x : Nat) (xs : List Nat) (args : List Arg) :
    walk utf8Body [] ((Q1,text (x :: xs)) :: args) =
      walk (Lam Q1 (letter (above (Var 2)) (utf8 (Var 1) (Var 0)))) [text xs,u32Term x] args := by
  change walk (Lam Q2 (Mat "()" (Prj (Lam Q1 (Mat "()" (Lam Q1
    (letter (above (Var 2)) (utf8 (Var 1) (Var 0)))) Efq))) Efq))
    [] ((Q1,u32Term x) :: (Q1,Lab "()") :: (Q1,Tup Q1 (text xs) (Lab "()")) :: args) = _
  rw [walk, accepts, data]; rfl

def bytesOf (xs : List Nat) := xs.flatMap (fun x => encode (clean x))

theorem utf8_exact (ok : checks bk = true) (xs tail : List Nat) (h : ∀ x ∈ xs, x < 4294967296) :
    Run bk (utf8 (text xs) (listTerm tail)) (listTerm (bytesOf xs ++ tail)) := by
  have g := body ok (k := "io.utf8") (t := utf8Body) (by simp [entries])
  have vs (ys : List Nat) : Values bk [(Q1,text ys),(Q1,listTerm tail)] :=
    .cons (fun _ => textValue _) (.cons (fun _ => dataValue _) .nil)
  induction xs with
  | nil => exact .step (reduce g (vs []) rfl)
  | cons x xs ih =>
    have e : Eval bk (utf8 (text (x :: xs)) (listTerm tail))
        (letter (above (u32Term x)) (utf8 (text xs) (listTerm tail))) := by
      exact reduce g (vs (x :: xs)) (walk_cons x xs [(Q1,listTerm tail)])
    have letterDef := body ok (k := "io.letter") (t := letterBody) (by simp [entries])
    have wait : Value bk (App Q2 (Ref "io.letter") (u32Term (clean x))) := by
      refine waiting (args := [(Q2,u32Term (clean x))]) letterDef (.cons (fun _ => numValue _) .nil) ?_
      rw [letterBody, walk, accepts, data]; rfl
    refine .trans (.step e) (.trans (.fn (.arg (waiting (args := []) letterDef .nil rfl) rfl
      (above_exact ok (h x (by simp))))) (.trans (.arg wait rfl (ih (fun y m => h y (by simp [m])))) ?_))
    rw [show bytesOf (x :: xs) = encode (clean x) ++ bytesOf xs by simp [bytesOf], List.append_assoc]
    exact letter_exact ok (by unfold clean; split; assumption; decide) _

theorem diagnostic_exact (ok : checks bk = true) (xs : List Nat) (h : ∀ x ∈ xs, x < 4294967296) :
    Run bk (diagnostic (text xs)) (listTerm (bytesOf xs ++ [10])) := by
  have g := body ok (k := "io.utf8") (t := utf8Body) (by simp [entries])
  have v : Value bk (call "io.utf8" (text xs)) := by
    refine waiting (args := [(Q1,text xs)]) g (.cons (fun _ => textValue _) .nil) ?_
    cases xs with
    | nil => rfl
    | cons x xs => exact walk_cons x xs []
  exact .trans (.arg v rfl (ofReached (line ok))) (utf8_exact ok xs [10] h)

theorem string_line (ok : checks bk = true) (s : String) :
    Run bk (diagnostic (text (s.toList.map Char.toNat)))
      (listTerm (s.toList.flatMap (fun c => encode c.toNat) ++ [10])) := by
  have valid (c : Char) : scalar c.toNat := by
    have h : Nat.isValidChar c.toNat := c.valid
    unfold scalar
    unfold Nat.isValidChar at h
    omega
  have eq (cs : List Char) : bytesOf (cs.map Char.toNat) = cs.flatMap (fun c => encode c.toNat) := by
    induction cs with
    | nil => rfl
    | cons c cs ih => simp [bytesOf, clean, valid] at ih ⊢; exact ih
  rw [← eq]
  apply diagnostic_exact ok
  intro x mem
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp mem
  have h := valid c
  unfold scalar at h
  omega

end TextEncoding
