import BendTT

namespace Encoding
open Term Quan

def quantity : Quan → String
  | Q0 => "erased"
  | Q1 => "once"
  | Q2 => "many"

def emit : Term → String
  | Var i => s!"(var {i})"
  | Ref k => s!"(ref {reprStr k})"
  | Ann x ty => s!"(ann {emit x} {emit ty})"
  | Let q v f => s!"(lett {quantity q} {emit v} {emit f})"
  | Typ q => s!"(typ {emit q})"
  | Term.Min a b => s!"(min {emit a} {emit b})"
  | All q a b => s!"(all {quantity q} {emit a} {emit b})"
  | Lam q f => s!"(lam {quantity q} {emit f})"
  | App q f x => s!"(app {quantity q} {emit f} {emit x})"
  | Sig q a b => s!"(sig {quantity q} {emit a} {emit b})"
  | Tup q x y => s!"(tup {quantity q} {emit x} {emit y})"
  | Prj h => s!"(prj {emit h})"
  | Enu ks => "(enu [" ++ ", ".intercalate (ks.map reprStr) ++ "])"
  | Lab k => s!"(lab {reprStr k})"
  | Mat k h m => s!"(mat {reprStr k} {emit h} {emit m})"
  | Efq => "efq"
  | Eql a b ty => s!"(eql {emit a} {emit b} {emit ty})"
  | Rfl => "rfl"
  | Rwt e p f => s!"(rwt {emit e} {emit p} {emit f})"

-- The surface subset uses literal strings, without escape sequences.
def safe (k : String) : Bool :=
  reprStr k == "\"" ++ k ++ "\"" && k.toList.all (fun c => c != '"' && c != '\\' && c >= ' ')

def supported : Term → Bool
  | Var _ | Efq | Rfl => true
  | Ref k | Lab k => safe k
  | Enu ks => ks.all safe
  | Typ a | Prj a | Lam _ a => supported a
  | Ann a b | Let _ a b | Term.Min a b | All _ a b | App _ a b | Sig _ a b | Tup _ a b =>
    supported a && supported b
  | Mat k a b => safe k && supported a && supported b
  | Eql a b c | Rwt a b c => supported a && supported b && supported c

private abbrev Input := List Char
private abbrev Result (α : Type) := Option (α × Input)
private abbrev Parser (α : Type) := Input → Result α

private def decimal (acc : Nat) : Parser Nat
  | [] => none
  | c :: cs => if c.isDigit then decimal (acc * 10 + (c.toNat - 48)) cs
    else some (acc, c :: cs)

private theorem digit (n : Nat) (h : n < 10) :
    n.digitChar.isDigit = true ∧ n.digitChar.toNat - 48 = n := by
  exact (show ∀ i : Fin 10, i.val.digitChar.isDigit = true ∧ i.val.digitChar.toNat - 48 = i.val
    from by decide) ⟨n, h⟩

private theorem decimal_core (fuel n : Nat) (h : n < fuel) (acc rest : Input) :
    decimal 0 (Nat.toDigitsCore 10 fuel n acc ++ rest) = decimal n (acc ++ rest) := by
  induction fuel generalizing n acc with
  | zero => omega
  | succ fuel ih =>
    rw [Nat.toDigitsCore.eq_2]
    dsimp only
    have ⟨hd, hv⟩ := digit (n % 10) (by omega)
    split
    · rw [List.cons_append, decimal, ite_eq_left hd, hv]
      congr 1; omega
    · rw [ih _ (by omega), List.cons_append, decimal, ite_eq_left hd, hv]
      congr 1; omega

private theorem decimal_emit (n : Nat) (rest : Input) :
    decimal 0 ((toString n).toList ++ ')' :: rest) = some (n, ')' :: rest) := by
  rw [Nat.toString_eq_repr, Nat.repr, String.toList_ofList, Nat.toDigits, decimal_core _ _ (by omega)]
  rfl

private def quoted : Parser String
  | '"' :: cs => match cs.dropWhile (· != '"') with
    | '"' :: rest => some (String.ofList (cs.takeWhile (· != '"')), rest)
    | _ => none
  | _ => none

private theorem quoted_emit (k : String) (h : safe k) (rest : Input) :
    quoted ((reprStr k).toList ++ rest) = some (k, rest) := by
  simp only [safe, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1, String.toList_append, String.toList_append]
  have aux (xs : Input) (hs : xs.all (fun c => c != '"' && c != '\\' && c >= ' ')) :
      (xs ++ '"' :: rest).takeWhile (· != '"') = xs ∧
      (xs ++ '"' :: rest).dropWhile (· != '"') = '"' :: rest := by
    induction xs with
    | nil => exact ⟨rfl, rfl⟩
    | cons x xs ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hs
      simp only [List.cons_append, List.takeWhile_cons, List.dropWhile_cons, hs.1.1.1,
        ite_true, (ih hs.2).1, (ih hs.2).2, and_self]
  have ⟨ht, hd⟩ := aux k.toList h.2
  simp +ground only [List.append_assoc, List.cons_append, List.nil_append, quoted, hd, ht,
    String.ofList_toList]

private def next (r : Result α) (f : α → Parser β) : Result β :=
  match r with
  | some (x, cs) => f x cs
  | none => none

private theorem next_some (x : α) (cs : Input) (f : α → Parser β) :
    next (some (x, cs)) f = f x cs := rfl

private def keys : Nat → Parser (List String)
  | 0, _ => none
  | _ + 1, ']' :: cs => some ([], cs)
  | n + 1, cs => next (quoted cs) fun k tail => match tail with
    | ']' :: rest => some ([k], rest)
    | ',' :: ' ' :: rest => next (keys n rest) fun ks more => some (k :: ks, more)
    | _ => none

private theorem keys_emit (ks : List String) (h : ks.all safe) (n : Nat)
    (bound : (", ".intercalate (ks.map reprStr)).length < n) (rest : Input) :
    keys n ((", ".intercalate (ks.map reprStr)).toList ++ ']' :: rest) = some (ks, rest) := by
  induction ks generalizing n with
  | nil => cases n with | zero => omega | succ => rfl
  | cons k ks ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases n with
    | zero => omega
    | succ n =>
      have start : (reprStr k).toList = '"' :: (k.toList ++ ['"']) := by
        have hk := h.1
        simp only [safe, Bool.and_eq_true, beq_iff_eq] at hk
        rw [hk.1]
        simp +ground only [String.toList_append, List.cons_append, List.nil_append]
      cases ks with
      | nil =>
        simp only [List.map_cons, List.map_nil, String.intercalate_singleton, start, List.cons_append]
        rw [keys]
        case x_2 => simp
        have q := quoted_emit k h.1 (']' :: rest)
        rw [start, List.cons_append] at q
        rw [q]; rfl
      | cons j js =>
        simp only [List.map_cons, String.intercalate_cons_cons, String.length_append] at bound
        simp +ground only [List.map_cons, String.intercalate_cons_cons, String.toList_append,
          List.append_assoc, start, List.cons_append, List.nil_append]
        rw [keys]
        case x_2 => simp
        have q := quoted_emit k h.1 (',' :: ' ' :: (", ".intercalate ((j :: js).map reprStr)).toList ++ ']' :: rest)
        rw [start, List.cons_append] at q
        simp only [List.cons_append, List.append_assoc, List.nil_append, List.map_cons] at q
        have sep : ", ".length = 2 := rfl
        have recKeys := ih h.2 n (by simp only [List.map_cons]; omega)
        simp only [List.map_cons] at recKeys
        simp only [q, next_some, recKeys]

private def quant : Parser Quan
  | 'e' :: 'r' :: 'a' :: 's' :: 'e' :: 'd' :: ' ' :: cs => some (Q0, cs)
  | 'o' :: 'n' :: 'c' :: 'e' :: ' ' :: cs => some (Q1, cs)
  | 'm' :: 'a' :: 'n' :: 'y' :: ' ' :: cs => some (Q2, cs)
  | _ => none

private theorem quant_emit (q : Quan) (rest : Input) :
    quant ((quantity q).toList ++ ' ' :: rest) = some (q, rest) := by cases q <;> rfl

private def close (t : Term) : Parser Term
  | ')' :: cs => some (t, cs)
  | _ => none

private def space (p : Parser Term) : Parser Term
  | ' ' :: cs => p cs
  | _ => none

private def one (p : Parser Term) (f : Term → Term) (cs : Input) : Result Term :=
  next (p cs) fun a => close (f a)

private def two (p : Parser Term) (f : Term → Term → Term) (cs : Input) : Result Term :=
  next (p cs) fun a => space (one p (f a))

private def three (p : Parser Term) (f : Term → Term → Term → Term) (cs : Input) : Result Term :=
  next (p cs) fun a => space (two p (f a))

private def step (n : Nat) (p : Parser Term) : Parser Term
  | '('::'v'::'a'::'r'::' '::cs => next (decimal 0 cs) fun n => close (Var n)
  | '('::'r'::'e'::'f'::' '::cs => next (quoted cs) fun k => close (Ref k)
  | '('::'a'::'n'::'n'::' '::cs => two p Ann cs
  | '('::'l'::'e'::'t'::'t'::' '::cs => next (quant cs) fun q => two p (Let q)
  | '('::'t'::'y'::'p'::' '::cs => one p Typ cs
  | '('::'m'::'i'::'n'::' '::cs => two p Term.Min cs
  | '('::'a'::'l'::'l'::' '::cs => next (quant cs) fun q => two p (All q)
  | '('::'l'::'a'::'m'::' '::cs => next (quant cs) fun q => one p (Lam q)
  | '('::'a'::'p'::'p'::' '::cs => next (quant cs) fun q => two p (App q)
  | '('::'s'::'i'::'g'::' '::cs => next (quant cs) fun q => two p (Sig q)
  | '('::'t'::'u'::'p'::' '::cs => next (quant cs) fun q => two p (Tup q)
  | '('::'p'::'r'::'j'::' '::cs => one p Prj cs
  | '('::'e'::'n'::'u'::' '::'['::cs => next (keys n cs) fun ks => close (Enu ks)
  | '('::'l'::'a'::'b'::' '::cs => next (quoted cs) fun k => close (Lab k)
  | '('::'m'::'a'::'t'::' '::cs => next (quoted cs) fun k => space (two p (Mat k))
  | 'e'::'f'::'q'::cs => some (Efq, cs)
  | '('::'e'::'q'::'l'::' '::cs => three p Eql cs
  | 'r'::'f'::'l'::cs => some (Rfl, cs)
  | '('::'r'::'w'::'t'::' '::cs => three p Rwt cs
  | _ => none

private def parse : Nat → Parser Term
  | 0 => fun _ => none
  | n + 1 => step n (parse n)

private theorem str (s : String) : toString s = s := rfl

private theorem parse_emit (t : Term) (h : supported t) (n : Nat) (bound : (emit t).length ≤ n)
    (rest : Input) : parse n ((emit t).toList ++ rest) = some (t, rest) := by
  induction t generalizing n rest <;>
    simp only [supported, Bool.and_eq_true] at h <;>
    simp +ground only [emit, str, String.length_append] at bound <;>
    cases n with
    | zero => omega
    | succ n =>
      rw [parse]
      try obtain ⟨h, hc⟩ := h
      try obtain ⟨ha, hb⟩ := h
      simp +ground (disch := first | assumption | omega) only [emit, str, String.toList_append,
        List.append_assoc, List.cons_append, List.nil_append, step, quant_emit, quoted_emit,
        decimal_emit, keys_emit, next_some, one, two, three, space, close, *]

def decode (s : String) : Option Term :=
  match parse s.length s.toList with
  | some (t, []) => if supported t && emit t == s then some t else none
  | _ => none

theorem decode_emit (t : Term) (h : supported t) : decode (emit t) = some t := by
  have p := parse_emit t h _ (Nat.le_refl _) []
  rw [List.append_nil] at p
  unfold decode
  rw [p]
  simp [h]

theorem decode_iff (s : String) (t : Term) : decode s = some t ↔ supported t ∧ emit t = s := by
  constructor
  · unfold decode
    split
    · split
      · intro e
        cases Option.some.inj e
        simp_all
      · simp
    · simp
  · rintro ⟨h, rfl⟩
    exact decode_emit t h

end Encoding
