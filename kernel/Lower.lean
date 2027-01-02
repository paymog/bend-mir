import Encoding
import Evaluation

namespace Lower
open Term Quan Evaluation Encoding Numeric

-- The kernel walk is only a candidate. AnTT checks the original body, call, and both results.
def expression : Term → Option String
  | App Q1 (Ref "U32.to__nat") x => do
    let n := numberOf x
    guard (x == u32Term n)
    return s!"(word {n})"
  | App Q1 (Ref "Nat.double") x => do return s!"(twice_nat {← expression x})"
  | App q (App Q1 (Ref k) x) y => do
    let op ← match k, q with
      | "Nat.add", Q1 => some "total"
      | "Nat.sub", Q1 => some "minus"
      | "Nat.div", Q1 => some "divide"
      | "Nat.mod", Q1 => some "modulo"
      | "Nat.mul", Q2 => some "times"
      | _, _ => none
    return s!"({op} {← expression x} {← expression y})"
  | Tup Q1 (Lab "Succ") (Tup Q1 x (Lab "()")) => do
    let n := sizeOfNat x
    if n + 1 < 2^32 && isWidth n x then return s!"(literal {n + 1})"
    return s!"(more {← expression x})"
  | Tup Q1 (Lab "Zero") (Lab "()") => some "(literal 0)"
  | _ => none

def output : Term → Option String
  | App Q1 (Ref "U32.from__nat") x => do return s!"(narrow {← expression x})"
  | App Q1 (App Q1 (Ref k) v) x => do
    let op ← match k with
      | "U32.shln" => some "left_by"
      | "U32.shrn" => some "right_by"
      | _ => none
    let n := numberOf v
    guard (v == u32Term n)
    return s!"({op} {n} {← expression x})"
  | _ => none

def proof (bk : Book) : Option String := do
  let d ← bk.get "io.start"
  let Tup Q1 (Lab "Exit") (Tup Q1 t (Lab "()")) := d.v | none
  let (Ref k, args) := t.unspine [] | none
  let defn ← bk.get k
  let .reaches x := walk defn.v [] args | none
  let e ← output x
  let actual := args.foldr (fun (q,a) rest => s!"({quantity q}, {emit a}) ∷ {rest}") "[]"
  return s!"abbrev pub expression : Output
expression = {e}

abbrev pub compiled_user : Book
compiled_user = limbs ++ program expression

abbrev pub compiled_types : Book
compiled_types = (\"io.start\",op) ∷ BendMir.LimbBook.types

abbrev pub compiled_extra : Book
compiled_extra = []

pub original_exit : Evaluates book (ref \"io.start\") (exit_term (output expression))
original_exit = entry user {reprStr k} ({actual}) {emit defn.v} expression refl refl refl refl refl

pub transfer : (n : ℕ) → Evaluates book (ref \"io.start\") (exit_term n)
    → Evaluates (with_base compiled_user) (ref \"io.start\") (exit_term n)
transfer = preserve book (closed book refl) expression original_exit"

def compile (bk : Book) : String := (proof bk).getD "
abbrev pub compiled_user : Book
compiled_user = user

abbrev pub compiled_types : Book
compiled_types = types

abbrev pub compiled_extra : Book
compiled_extra = extra

pub transfer : (n : ℕ) → Evaluates book (ref \"io.start\") (exit_term n)
    → Evaluates (with_base compiled_user) (ref \"io.start\") (exit_term n)
transfer _ h = h"

end Lower
