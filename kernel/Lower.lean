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

def establish (spec evidence : String) := s!"

abbrev pub model : Inputs → BendMir.Semantics.Trace
model input = {spec}

pub implements : (input : Inputs) → BendMir.Semantics.Implements input (with_base compiled_user) (ref \"io.start\") (model input)
implements input = {evidence}

abbrev pub proven_runs : (input : Inputs) → are_possible input ≡ true → Execution input (with_base compiled_user) none (ref \"io.start\")
proven_runs input _ = BendMir.Semantics.source input (with_base compiled_user) (implements input)"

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
transfer = preserve book (closed book refl) expression original_exit" ++ establish "BendMir.Semantics.finish (output expression)"
    "BendMir.Semantics.end _ (output expression) omega (transfer (output expression) original_exit)"

def word (bk : Book) (k : String) : Option Nat := do
  let d ← bk.get k
  let n := numberOf d.v
  guard (d.v == u32Term n)
  return n

def letters (bk : Book) : Term → Option (List (String × Nat))
  | Tup Q1 (Lab "SNil") (Lab "()") => some []
  | Tup Q1 (Lab "SCon") (Tup Q1 (Tup Q1 (Lab "Chr") (Tup Q1 (Ref k) (Lab "()"))) (Tup Q1 xs (Lab "()"))) => do
    return (k,← word bk k) :: (← letters bk xs)
  | _ => none

def actions (bk : Book) : Term → Option (String × String)
  | Lam Q0 (Lam Q1 (App Q1 (App Q0 (App Q1 (App Q1 (App Q0 (App Q0 (Ref "IO.bind") (Ref "Unit")) (Ref "Unit")) f) (Lam Q1 g)) (Var 1)) (Lam Q1 (App Q1 (Var 1) (Var 0))))) => do
    let a ← actions bk f
    let b ← actions bk g
    return (s!"(λ (rest : BendMir.Semantics.Trace). {a.1} ({b.1} rest))", s!"(BendMir.OutputEntry.sequence user input {a.2} {b.2})")
  | Lam Q0 (Lam Q1 (App Q1 (App Q0 (App Q1 (App Q0 (Ref "IO.pure") (Ref "Unit")) (Tup Q1 (Lab "Unit") (Lab "()"))) (Var 1)) (Lam Q1 (App Q1 (Var 1) (Var 0))))) =>
    some ("(λ (rest : BendMir.Semantics.Trace). rest)", "(BendMir.OutputEntry.returned user input)")
  | Lam Q0 (Lam Q1 (App Q1 (App Q0 (App Q1 (Ref "IO.exit") (Ref k)) (Var 1)) (Lam Q1 (App Q1 (Var 1) (Var 0))))) => do
    let n ← word bk k
    return (s!"(λ (_ : BendMir.Semantics.Trace). BendMir.Diagnostic.result input {n})",
      s!"(BendMir.OutputEntry.terminate user input {reprStr k} {n} omega refl)")
  | Lam Q0 (Lam Q1 (App Q1 (App Q0 (App Q1 f xs) (Var 1)) (Lam Q1 (App Q1 (Var 1) (Var 0))))) => do
    let (mode,valid) ← match f with
      | Ref "IO.print" => some ("BendMir.OutputEntry.line", "tt")
      | Ref "IO.write" => some ("BendMir.OutputEntry.raw_text", "tt")
      | Ref "IO.print__err" => some ("BendMir.OutputEntry.error_line", "tt")
      | App Q1 (App Q0 (Ref "IO.die") (Ref "Unit")) (Ref k) => do
        pure (s!"(BendMir.OutputEntry.diagnostic {reprStr k} {← word bk k})", "(omega,refl)")
      | _ => none
    let codes ← letters bk xs
    let ks := codes.foldr (fun (key,_) rest => s!"{reprStr key} ∷ {rest}") "[]"
    let ns := codes.foldr (fun (_,n) rest => s!"{n} ∷ {rest}") "[]"
    let evidence := fun (p : String) => codes.foldr (fun _ rest => s!"({p}, {rest})") "tt"
    return (s!"(BendMir.OutputEntry.plan input {mode} ({ns}))",
      s!"(BendMir.OutputEntry.simple user input {mode} ({ks}) ({ns}) {valid} {evidence "omega"} {evidence "refl"})")
  | _ => none

def printed (bk : Book) : Option String := do
  let entry ← bk.get "io.start"
  guard (entry.v == App Q1 (Ref "io.finish") (App Q1 (App Q0 (Ref "main") (Ref "Unit")) (Ref "io.emit")))
  let d ← bk.get "main"
  let (spec,proof) ← actions bk d.v
  return establish s!"{spec} (BendMir.Semantics.finish 0)" s!"BendMir.OutputEntry.run user input {proof} refl refl"

-- This predicts only the tree shape. AnTT derives each fork and completion from the linked book.
inductive Jobs where
  | done
  | fork (child parent : Jobs)

def Jobs.evidence : Jobs → String × String
  | .done => ("BendMir.Spawn.leaf", "(refl,refl)")
  | .fork child parent =>
    let (c,h) := child.evidence
    let (p,g) := parent.evidence
    (s!"(BendMir.Spawn.branch {c} {p})", s!"(refl,refl,refl,refl,{h},{g})")

def jobs (bk : Book) : Nat → Term → Jobs → Option (Jobs × Nat)
  | 0, _, _ => none
  | n+1, Lam Q0 (Lam Q1 (App Q1 (App Q0 action (Var 1)) (Lam Q1 (App Q1 (Var 1) (Var 0))))), rest => do
    match action with
    | Ref k =>
      let d ← bk.get k
      guard (!d.o)
      jobs bk n d.v rest
    | App Q1 (App Q0 (Ref "IO.pure") (Ref "Unit")) (Tup Q1 (Lab "Unit") (Lab "()")) => return (rest,n)
    | App Q1 (App Q0 (Ref "IO.spawn") (Ref "Unit")) child =>
      let (c,left) ← jobs bk n child .done
      return (.fork c rest,left)
    | App Q1 (App Q1 (App Q0 (App Q0 (Ref "IO.bind") (Ref "Unit")) (Ref "Unit")) first) (Lam Q1 next) =>
      let (tail,left) ← jobs bk n next rest
      jobs bk (min left n) first tail
    | _ => none
  | _, _, _ => none
termination_by fuel _ _ => fuel

def scheduled (bk : Book) : Option String := do
  let entry ← bk.get "io.start"
  let App Q1 (Ref "io.finish") (App Q1 (App Q0 (App Q1 (Ref "io.schedule") _) (Ref "Unit")) (Ref "io.emit")) := entry.v | none
  let d ← bk.get "main"
  let (tree,_) ← jobs bk 2000 d.v .done
  let (shape,h) := tree.evidence
  return establish "BendMir.Semantics.finish 0" s!"BendMir.Spawn.certify user 2000 {shape} input {h} refl"

def compile (bk : Book) : String := (proof bk).getD "
abbrev pub compiled_user : Book
compiled_user = user

abbrev pub compiled_types : Book
compiled_types = types

abbrev pub compiled_extra : Book
compiled_extra = extra

pub transfer : (n : ℕ) → Evaluates book (ref \"io.start\") (exit_term n)
    → Evaluates (with_base compiled_user) (ref \"io.start\") (exit_term n)
transfer _ h = h" ++ (printed bk <|> scheduled bk).getD ""

end Lower
