import Encoding
import Responses
import Projection

namespace Lower
open Term Quan Evaluation Encoding Numeric

-- The kernel walk is only a candidate. AnTT checks the original body, call, and both results.
def arguments (args : List Arg) :=
  args.foldr (fun (q,v) rest => s!"({quantity q}, {emit v}) ∷ {rest}") "[]"

def unfoldCall (bk : Book) (t : Term) : Option (String × Term) := do
  match t.unspine [] with
  | (Ref k, args) =>
    let d ← bk.get k
    guard (!d.o && areValues bk args)
    let .reaches x := walk d.v [] args | none
    return (s!"(BendMir.LimbProgram.named {reprStr k} ({arguments args}) {emit d.v})", x)
  | (Lam p f, (q,x)::args) =>
    guard (ready bk q x && accepts p q x)
    return (s!"(BendMir.LimbProgram.beta {quantity p} {quantity q} {emit f} {emit x} ({arguments args}))",
      Term.spine (inst f x) args)
  | (Let q x f, []) =>
    guard (ready bk q x && accepts q q x)
    return (s!"(BendMir.LimbProgram.local_value {quantity q} {emit x} {emit f})", inst f x)
  | _ => none

def reduction (bk : Book) (t : Term) : Option (String × Term × String) := do
  if let some (r,y) := unfoldCall bk t then return (r,y,"(refl,refl,refl)")
  match t with
  | App q f x =>
    if isValue bk f then
      guard q.live
      let (r,y,h) ← reduction bk x
      return (s!"(BendMir.LimbProgram.arg {quantity q} {emit f} {r} {emit y})", App q f y, s!"(refl,refl,{h},refl)")
    let (r,y,h) ← reduction bk f
    return (s!"(BendMir.LimbProgram.fun_step {quantity q} {r} {emit y} {emit x})", App q y x, s!"({h},refl)")
  | Let q x f =>
    guard q.live
    let (r,y,h) ← reduction bk x
    return (s!"(BendMir.LimbProgram.binding {quantity q} {r} {emit y} {emit f})", Let q y f, s!"(refl,{h},refl)")
  | _ => none

def valueWord (x : Term) : Option Nat := do
  let n := numberOf x
  guard (x == u32Term n)
  return n

def word (bk : Book) (k : String) : Option Nat := do
  valueWord (← bk.get k).v

def predicates : Term → Option (List String)
  | App Q1 (App Q1 (Ref "Nat.cmp") (Var 1)) (Var 0) => some []
  | App Q1 (Ref k) t => return k :: (← predicates t)
  | _ => none

def decision (bk : Book) (k op : String) : Option (String × String) := do
  let (test,ks,body) ← if op == "Nat.cmp" then pure ("BendMir.Choice.direct",[],"tt") else do
    let Lam Q1 (Lam Q1 t) := (← bk.get op).v | none
    let ks ← predicates t
    let names := ks.foldr (fun s rest => s!"{reprStr s} ∷ {rest}") "[]"
    pure (s!"(BendMir.Choice.predicate {reprStr op} ({names}))",ks,"refl")
  let chain := k :: ks
  let pick := fun tag => do
    let t := chain.foldr (fun f x => App Q1 (Ref f) x) (Tup Q1 (Lab tag) (Lab "()"))
    let (v,n) := Term.val bk true 100000 Q2 t
    guard (n != 0)
    valueWord v
  let strict := chain.foldr (fun _ rest => s!"(refl,{rest})") "tt"
  return (s!"{test} {← pick "LT"} {← pick "EQ"} {← pick "GT"}", s!"({body},{strict},refl,refl,refl)")

structure Arithmetic where
  expr : String
  valid : String
  left : Nat

def constantBranch (bk : Book) (out : Bool) (fuel : Nat) (t : Term) : Option Arithmetic := do
  guard out
  let Ref k := t | none
  let v ← word bk k
  return ⟨s!"(BendMir.LimbProgram.constant {reprStr k} {v})", "refl", fuel⟩

-- Limit certificate search, not the program's recursion or the size of a limb value.
def arithmetic (bk : Book) (env : List (Option String)) (out : Bool) (fuel : Nat) (t : Term) : Option Arithmetic := do
  let n+1 := fuel | none
  match out, t with
  | _, Let Q1 (Ann (Lam p f) ty) body =>
    let a ← arithmetic bk env out n (inst body (Lam p f))
    let op := if out then "invoke" else "call"
    let r := s!"(BendMir.LimbProgram.captured {quantity p} {emit f} {emit ty} {emit body})"
    return ⟨s!"(BendMir.LimbProgram.{op} {r} {a.expr})", s!"(refl,{a.valid})", a.left⟩
  | false, Var i =>
    let some x ← env[i]? | none
    return ⟨s!"(BendMir.LimbProgram.slot {i} {x})", "refl", n⟩
  | true, App Q1 (Ref "U32.from__nat") x =>
    let a ← arithmetic bk env false n x
    return {a with expr := s!"(narrow {a.expr})"}
  | true, App Q1 (Ref k) (App Q1 (App Q1 (Ref op) x) y) =>
    if let some (test,h) := decision bk k op then
      let a ← arithmetic bk env false n x
      let b ← arithmetic bk env false (min a.left n) y
      return ⟨s!"(BendMir.LimbProgram.rank {reprStr k} {test} {a.expr} {b.expr})", s!"({h},{a.valid},{b.valid})", b.left⟩
  | true, App Q1 (App Q1 (Ref k) v) x =>
    if k == "U32.shln" || k == "U32.shrn" then
      let m := numberOf v
      guard (v == u32Term m)
      let a ← arithmetic bk env false n x
      let op := if k == "U32.shln" then "left_by" else "right_by"
      return {a with expr := s!"({op} {m} {a.expr})"}
  | false, App Q1 (Ref "U32.to__nat") x =>
    if let Var i := x then
      guard (env[i]? == some none)
      return ⟨s!"(BendMir.LimbProgram.input_word {i} reply)", "(refl,reply_bound)", n⟩
    let m := numberOf x
    if x == u32Term m then return ⟨s!"(word {m})", "tt", n⟩
  | false, App Q1 (Ref "Nat.double") x =>
    let a ← arithmetic bk env false n x
    return {a with expr := s!"(twice_nat {a.expr})"}
  | false, App Q1 (Ref k) x =>
    let d ← bk.get k
    if d.v == Prj (Mat "Zero" (Mat "()" (nilTag "Zero") Efq) (Mat "Succ" (Prj (Lam Q1 (Mat "()" (Var 0) Efq))) Efq)) then
      let a ← arithmetic bk env false n x
      return ⟨s!"(BendMir.LimbProgram.predecessor {reprStr k} {a.expr})", s!"(refl,{a.valid})", a.left⟩
  | false, App Q2 (App Q2 (Ref k) x) y =>
    if k == "Nat.min" || k == "Nat.max" then
      let a ← arithmetic bk env false n x
      let b ← arithmetic bk env false (min a.left n) y
      let op := if k == "Nat.min" then "smaller" else "larger"
      let h := if k == "Nat.min" then "" else "refl,"
      return ⟨s!"(BendMir.LimbProgram.{op} {a.expr} {b.expr})", s!"({h}{a.valid},{b.valid})", b.left⟩
  | false, App Q1 (App Q2 (Ref "Nat.pow") x) y =>
    let a ← arithmetic bk env false n x
    let b ← arithmetic bk env false (min a.left n) y
    return ⟨s!"(BendMir.LimbProgram.power {a.expr} {b.expr})", s!"(refl,{a.valid},{b.valid})", b.left⟩
  | false, App q (App Q1 (Ref k) x) y =>
    let op := match k, q with
      | "Nat.add", Q1 => some "total"
      | "Nat.sub", Q1 => some "minus"
      | "Nat.div", Q1 => some "divide"
      | "Nat.mod", Q1 => some "modulo"
      | "Nat.mul", Q2 => some "times"
      | _, _ => none
    if let some name := op then
      let a ← arithmetic bk env false n x
      let b ← arithmetic bk env false (min a.left n) y
      return ⟨s!"({name} {a.expr} {b.expr})", s!"({a.valid},{b.valid})", b.left⟩
  | false, Tup Q1 (Lab "Succ") (Tup Q1 x (Lab "()")) =>
    let m := sizeOfNat x
    if m + 1 < 2^32 && isWidth m x then return ⟨s!"(literal {m + 1})", "tt", n⟩
    let a ← arithmetic bk env false n x
    return {a with expr := s!"(more {a.expr})"}
  | false, Tup Q1 (Lab "Zero") (Lab "()") => return ⟨"(literal 0)", "tt", n⟩
  | _, _ => pure ()
  let matched : Option Arithmetic := do
    let App Q1 (Ref k) x := t | none
    let d ← bk.get k
    let Prj (Mat "Zero" (Mat "()" z Efq) (Mat "Succ" (Prj (Lam q (Mat "()" s Efq))) Efq)) := d.v | none
    guard q.live
    let arms := s!"({quantity q},{emit z},{emit s},refl,refl,refl,refl,(λ _. refl))"
    if (Projection.refs d.v).contains k then
      guard (!out)
      let App mode (App Q1 (Ref op) (App Q1 (Ref f) (Var 0))) step := s | none
      let fold ← match mode, op with
        | Q1, "Nat.add" => some "additive"
        | Q2, "Nat.mul" => some "geometric"
        | _, _ => none
      let base := sizeOfNat z
      let stride := sizeOfNat step
      guard (k == f && base < 2^32 && stride < 2^32 && isWidth base z && isWidth stride step)
      let a ← arithmetic bk env false n x
      return ⟨s!"(BendMir.LimbProgram.{fold} {reprStr k} {base} {stride} {a.expr})", s!"({arms},{a.valid})", a.left⟩
    let a ← arithmetic bk env false n x
    let name := s!"saved{env.length}"
    let b ← constantBranch bk out (min n a.left) z <|> arithmetic bk env out (min n a.left) z
    let pred := s!"(BendMir.LimbCase.previous (BendMir.LimbProgram.number {name}))"
    let c ← constantBranch bk out (min n b.left) s <|> arithmetic bk (some pred :: env) out (min n b.left) s
    let op := if out then "inspect_word" else "inspect_nat"
    return ⟨s!"(let {name} = {a.expr} in BendMir.LimbProgram.{op} {reprStr k} {name} {b.expr} {c.expr})",
      s!"({arms},{a.valid},{b.valid},{c.valid})", c.left⟩
  if let some a := matched then return a
  let bound : Option Arithmetic := do
    let (x,body,kind,h) ← match t with
      | Let q x body => do
        guard q.live
        pure (x,body,s!"(BendMir.LimbProgram.local {quantity q})","refl")
      | App q (Lam p body) x => do
        guard (q.live && p.live)
        pure (x,body,s!"(BendMir.LimbProgram.lambda {quantity p} {quantity q})","(refl,refl)")
      | App q f x => do
        let (Ref k,args) := f.unspine [] | none
        let d ← bk.get k
        guard (!d.o && q.live && isValue bk f && !(Projection.refs d.v).contains k)
        let mut head := d.v
        for _ in args do
          let Lam _ rest := head | none
          head := rest
        let Lam p body := head | none
        guard p.live
        let capturedArgs := args.reverse.map fun a => ren Nat.succ a.2
        let .reaches b := walk body (Var 0 :: capturedArgs) [] | none
        let kind := s!"(BendMir.LimbProgram.helper {reprStr k} {emit d.v} ({arguments args}) {quantity p} {quantity q})"
        let ok := if p == Q2 then "rw (BendMir.Words.data_width u) refl" else "refl"
        pure (x,b,kind,s!"(refl,refl,refl,refl,(λ u. (refl,rw (BendMir.Words.value_width _ (BendMir.Utf8.core user) u) refl,{ok})))")
      | _ => none
    let a ← arithmetic bk env false n x
    let name := s!"saved{env.length}"
    let op := if out then "local_nat" else "local_value_nat"
    let b ← arithmetic bk (some s!"(BendMir.LimbProgram.number {name})" :: env) out (min n a.left) body
    return ⟨s!"(let {name} = {a.expr} in BendMir.LimbProgram.{op} {kind} {name} {b.expr})",
      s!"({h},{a.valid},{b.valid})", b.left⟩
  if let some a := bound then return a
  let (r,x,h) ← reduction bk t
  let a ← arithmetic bk env out n x
  let op := if out then "invoke" else "call"
  return ⟨s!"(BendMir.LimbProgram.{op} (BendMir.LimbProgram.closed_step {r}) {a.expr})", s!"((refl,{h}),{a.valid})", a.left⟩
termination_by fuel

def establish (spec evidence : String) := s!"

abbrev pub model : Inputs → BendMir.Semantics.Trace
model input = {spec}

pub implements : (input : Inputs) → BendMir.Semantics.Implements input (with_base compiled_user) (ref \"io.start\") (model input)
implements input = {evidence}

abbrev pub proven_runs : (input : Inputs) → are_possible input ≡ true → Execution input (with_base compiled_user) none (ref \"io.start\")
proven_runs input _ = BendMir.Semantics.source input (with_base compiled_user) (implements input)"

def computedExit (bk : Book) : Option String := do
  let entry ← bk.get "io.start"
  guard (entry.v == App Q1 (Ref "io.finish") (App Q1 (App Q0 (Ref "main") (Ref "Unit")) (Ref "io.emit")))
  let d ← bk.get "main"
  let Lam Q0 (Lam Q1 (App Q1 (App Q0 (App Q1 (Ref "IO.exit") t) (Var 1)) (Lam Q1 (App Q1 (Var 1) (Var 0))))) := d.v | none
  let a ← arithmetic bk [] true 2000 t
  let args := s!"user expression checked_expression (BendMir.LimbIO.closed _ refl) (BendMir.LimbIO.closed _ refl) refl refl"
  return s!"abbrev pub expression : Output
expression = {a.expr}

pub checked_expression : BendMir.LimbProgram.Checked user expression
checked_expression = {a.valid}

abbrev pub compiled_user : Book
compiled_user = BendMir.LimbIO.compiled expression

abbrev pub compiled_types : Book
compiled_types = BendMir.LimbBook.types ++ types

abbrev pub compiled_extra : Book
compiled_extra = user ++ extra

pub transfer : (n : ℕ) → Evaluates book (ref \"io.start\") (exit_term n)
    → Evaluates (with_base compiled_user) (ref \"io.start\") (exit_term n)
transfer = BendMir.LimbIO.preserve {args} (closed book refl)" ++
    establish "BendMir.Diagnostic.result input (output expression)" s!"BendMir.LimbIO.translated {args} input" ++ s!"

pub original_trace : (input : Inputs) → BendMir.Semantics.Implements input book (ref \"io.start\") (model input)
original_trace input = BendMir.LimbIO.original {args} input"

def proof (bk : Book) : Option String := do
  let d ← bk.get "io.start"
  let Tup Q1 (Lab "Exit") (Tup Q1 t (Lab "()")) := d.v | none
  let a ← arithmetic bk [] true 2000 t
  return s!"abbrev pub expression : Output
expression = {a.expr}

pub checked_expression : BendMir.LimbProgram.Checked user expression
checked_expression = {a.valid}

abbrev pub compiled_user : Book
compiled_user = limbs ++ program expression

abbrev pub compiled_types : Book
compiled_types = (\"io.start\",op) ∷ BendMir.LimbBook.types

abbrev pub compiled_extra : Book
compiled_extra = []

pub original_exit : Evaluates book (ref \"io.start\") (exit_term (output expression))
original_exit = entry user expression checked_expression refl refl

pub transfer : (n : ℕ) → Evaluates book (ref \"io.start\") (exit_term n)
    → Evaluates (with_base compiled_user) (ref \"io.start\") (exit_term n)
transfer = preserve user book (closed book refl) expression checked_expression original_exit" ++ establish "BendMir.Semantics.finish (output expression)"
    "BendMir.Semantics.end _ (output expression) (BendMir.LimbProgram.small expression) (transfer (output expression) original_exit)"

def textValues {α : Type} (read : Term → Option α) : Term → Option (List α)
  | Tup Q1 (Lab "SNil") (Lab "()") => some []
  | Tup Q1 (Lab "SCon") (Tup Q1 (Tup Q1 (Lab "Chr") (Tup Q1 x (Lab "()"))) (Tup Q1 xs (Lab "()"))) => do
    return (← read x) :: (← textValues read xs)
  | _ => none

def letters (bk : Book) := textValues fun x => do
  let Ref k := x | none
  return (k, ← word bk k)

def liveWord (bk : Book) (operand : Term) (helper : Option String) : Term → Option (String × (String → String))
  | Ref k => do
    return (s!"(BendMir.WordExpr.word {reprStr k} {← word bk k})", fun _ => "(omega,refl)")
  | App Q1 (App Q1 (Ref op) x) y => do
    guard (["U32.add", "U32.sub", "U32.mul", "U32.div", "U32.mod", "U32.and", "U32.or", "U32.xor"].contains op)
    let (a,h) ← liveWord bk operand helper x
    let (b,g) ← liveWord bk operand helper y
    return (s!"(BendMir.WordExpr.binary BendMir.WordExpr.op_{(op.drop 4).toString} {a} {b})", fun p => s!"({h p},{g p})")
  | t => do
    if t == operand then return ("BendMir.WordExpr.input", fun _ => "tt")
    let App q (Ref k) x := t | none
    guard (q.live && helper == some k)
    let (a,h) ← liveWord bk operand helper x
    return (s!"(BendMir.WordExpr.lifted {quantity q} {reprStr k} arithmetic_plan {a})", fun p => s!"({p},{h p})")

def action? : Term → Option Term
  | Lam Q0 (Lam Q1 (App Q1 (App Q0 act (Var 1)) (Lam Q1 (App Q1 (Var 1) (Var 0))))) => some act
  | _ => none

def boundAction (t : Term) : Option (Term × Term) := do
  let App Q1 (App Q1 (App Q0 (App Q0 (Ref "IO.bind") _) _) f) (Lam Q1 g) ← action? t | none
  return (← action? f, g)

def liveArithmetic (bk : Book) : Option String := do
  let entry ← bk.get "io.start"
  guard (entry.v == App Q1 (Ref "io.finish") (App Q1 (App Q0 (Ref "main") (Ref "Unit")) (Ref "io.emit")))
  let main ← bk.get "main"
  let (act, body) ← boundAction main.v
  let App Q1 (Ref "IO.exit") status ← action? body | none
  let (name,more,operand) ← match act with
    | Ref "IO.now" => some ("LiveExit", "refl", App Q1 (Ref "U32.from__nat") (Var 2))
    | App Q1 (App Q0 (Ref "IO.try") (Ref "U32")) f => do
      guard (action? f == some (Ref "IO.random__u32"))
      some ("RandomExit", "refl refl", Var 2)
    | _ => none
  let (k,q,expr,witness,a) ← (Projection.refs status).findSome? fun k => do
    let (expr,witness) ← liveWord bk operand (some k) status
    let Lam q code := (← bk.get k).v | none
    guard (q.live && (Projection.refs code).contains "U32.to__nat")
    let a ← arithmetic bk [none] true 2000 code
    return (k,q,expr,witness,a)
  let orig := witness s!"(BendMir.LiveNat.original user {quantity q} {reprStr k} arithmetic_plan refl valid_plan refl)"
  let impl := witness s!"(BendMir.LiveNat.compiled changed user {quantity q} {reprStr k} arithmetic_plan refl valid_plan refl)"
  return s!"abbrev pub arithmetic_plan : BendMir.LiveNat.Plan
arithmetic_plan reply = {a.expr}

pub valid_plan : BendMir.LiveNat.Valid user arithmetic_plan
valid_plan reply reply_bound = ({a.valid},refl,refl,refl,refl)

abbrev pub changed : Book
changed = BendMir.LiveNat.replace {quantity q} {reprStr k} arithmetic_plan user

abbrev pub compiled_user : Book
compiled_user = limbs ++ changed

abbrev pub compiled_types : Book
compiled_types = BendMir.LimbBook.types ++ types

abbrev pub compiled_extra : Book
compiled_extra = extra

pub transfer : (n : ℕ) → Evaluates book (ref \"io.start\") (exit_term n)
    → Evaluates (with_base compiled_user) (ref \"io.start\") (exit_term n)
transfer n h = absurd (BendMir.LimbIO.requested book 4096 (closed book refl) refl n h)" ++
    establish s!"BendMir.{name}.plan input {expr}"
      s!"BendMir.OutputEntry.run compiled_user input (BendMir.{name}.ready compiled_user input {expr} {impl} {more}) refl refl" ++ s!"

pub original_trace : (input : Inputs) → BendMir.Semantics.Implements input book (ref \"io.start\") (model input)
original_trace input = BendMir.OutputEntry.run user input (BendMir.{name}.ready user input {expr} {orig} {more}) refl refl"

def closedValue (bk : Book) (t : Term) (fuel : Nat := 100000) : Option Term := do
  guard (ren Nat.succ t == t)
  let (v, left) := Term.val bk true fuel Q2 t
  guard (left != 0)
  return v

def wordProof (bk : Book) (t : Term) : Option (Nat × String) := do
  let n ← valueWord (← closedValue bk t)
  return (n, "(BendMir.OutputEntry.replay user 2000 _ _ refl refl)")

def textProof (bk : Book) (t : Term) : Option (String × String × String × String) := do
  let literal := letters bk t
  let codes ← match literal with
    | some ks => some (ks.map Prod.snd)
    | none => textValues valueWord (← closedValue bk t)
  let ns := codes.foldr (fun x rest => s!"{x} ∷ {rest}") "[]"
  let words := codes.foldr (fun _ rest => s!"(omega,{rest})") "tt"
  if let some keys := literal then
    let ks := keys.foldr (fun (key,_) rest => s!"{reprStr key} ∷ {rest}") "[]"
    let h := keys.foldr (fun _ rest => s!"(refl,{rest})") "tt"
    return (s!"(BendMir.Diagnostic.text_of ({ks}))",ns,words,s!"(BendMir.OutputEntry.letters user ({ks}) ({ns}) {h})")
  return (emit t,ns,words,"(BendMir.OutputEntry.replay user 2000 _ _ refl refl)")

structure Actions where
  spec : String
  proof : String
  stream : Option String → Option String := fun _ => none

def actions (bk : Book) : Term → Option Actions
  | Lam Q0 (Lam Q1 (App Q1 (App Q0 (App Q1 (App Q1 (App Q0 (App Q0 (Ref "IO.bind") (Ref "Nat")) (Ref "Unit")) f) (Lam Q1 body)) (Var 1)) (Lam Q1 (App Q1 (Var 1) (Var 0))))) => do
    let some (Ref "IO.now") := action? f | none
    let App Q1 (Ref "IO.exit") code ← action? body | none
    let (e,h) ← liveWord bk (App Q1 (Ref "U32.from__nat") (Var 2)) none code
    return {
      spec := s!"(λ (_ : BendMir.Semantics.Trace). BendMir.LiveExit.plan input {e})", proof := s!"(BendMir.LiveExit.ready user input {e} {h "tt"} refl)" }
  | Lam Q0 (Lam Q1 (App Q1 (App Q0 (App Q1 (App Q1 (App Q0 (App Q0 (Ref "IO.bind") (Ref "U32")) (Ref "Unit")) f) (Lam Q1 g)) (Var 1)) (Lam Q1 (App Q1 (Var 1) (Var 0))))) => do
    let App Q1 (App Q0 (Ref "IO.try") (Ref "U32")) act ← action? f | none
    let some (Ref "IO.random__u32") := action? act | none
    let App Q1 (Ref "IO.exit") code ← action? g | none
    let (e,h) ← liveWord bk (Var 2) none code
    return {
      spec := s!"(λ (_ : BendMir.Semantics.Trace). BendMir.RandomExit.plan input {e})", proof := s!"(BendMir.RandomExit.ready user input {e} {h "tt"} refl refl)" }
  | Lam Q0 (Lam Q1 (App Q1 (App Q0 (App Q1 (App Q1 (App Q0 (App Q0 (Ref "IO.bind") (Ref "Unit")) (Ref "Unit")) f) (Lam Q1 g)) (Var 1)) (Lam Q1 (App Q1 (Var 1) (Var 0))))) => do
    let a ← actions bk f
    let b ← actions bk g
    return {
      spec := s!"(λ (rest : BendMir.Semantics.Trace). {a.spec} ({b.spec} rest))", proof := s!"(BendMir.OutputEntry.sequence user input {a.proof} {b.proof})",
      stream := fun rest => a.stream (b.stream rest) }
  | Lam Q0 (Lam Q1 (App Q1 (App Q0 (App Q1 (App Q0 (Ref "IO.pure") (Ref "Unit")) (Tup Q1 (Lab "Unit") (Lab "()"))) (Var 1)) (Lam Q1 (App Q1 (Var 1) (Var 0))))) =>
    some {
      spec := "(λ (rest : BendMir.Semantics.Trace). rest)", proof := "(BendMir.OutputEntry.returned user input)",
      stream := id }
  | Lam Q0 (Lam Q1 (App Q1 (App Q0 (App Q1 (Ref "IO.sleep") t) (Var 1)) (Lam Q1 (App Q1 (Var 1) (Var 0))))) => do
    let (ms,h) ← wordProof bk t
    return {
      spec := s!"(BendMir.Sleep.plan input {ms})", proof := s!"(BendMir.Sleep.ready user input {emit t} {ms} omega {h})" }
  | Lam Q0 (Lam Q1 (App Q1 (App Q0 (App Q1 (Ref "IO.exit") t) (Var 1)) (Lam Q1 (App Q1 (Var 1) (Var 0))))) => do
    let (n,h) ← wordProof bk t
    return {
      spec := s!"(λ (_ : BendMir.Semantics.Trace). BendMir.Diagnostic.result input {n})",
      proof := s!"(BendMir.OutputEntry.computed user input {emit t} {n} omega {h})",
      stream := fun _ => if n < 256 then some s!"(BendMir.Buffered.stop_at input fd {n})" else none }
  | Lam Q0 (Lam Q1 (App Q1 (App Q0 (App Q1 f xs) (Var 1)) (Lam Q1 (App Q1 (Var 1) (Var 0))))) => do
    let (mode,valid,stream) ← match f with
      | Ref "IO.print" => some ("BendMir.OutputEntry.line", "tt", some (1, "[ 10 ]"))
      | Ref "IO.write" => some ("BendMir.OutputEntry.raw_text", "tt", some (1, "[]"))
      | Ref "IO.print__err" => some ("BendMir.OutputEntry.error_line", "tt", some (2, "[ 10 ]"))
      | App Q1 (App Q0 (Ref "IO.die") (Ref "Unit")) t => do
        let (n,h) ← wordProof bk t
        pure (s!"(BendMir.OutputEntry.diagnostic {emit t} {n})", s!"(omega,{h})", none)
      | _ => none
    let (t,ns,words,proof) ← textProof bk xs
    return {
      spec := s!"(BendMir.OutputEntry.plan input {mode} ({ns}))",
      proof := s!"(BendMir.OutputEntry.simple user input {mode} {t} ({ns}) {valid} {words} {proof})",
      stream := fun rest => do
        let (fd,tail) ← stream
        return s!"(BendMir.Buffered.text input fd {fd} ({ns}) {tail} (refl,refl) {← rest})" }
  | _ => none

def withStream (body p : String) := body ++ s!"

abbrev pub stream : (input : Inputs) (fd : ℕ) → BendMir.Buffered.Stream input fd (model input)
stream input fd = {p}"

def printed (bk : Book) (main : Term) : Option String := do
  let a ← actions bk main
  let body := establish s!"{a.spec} (BendMir.Semantics.finish 0)" s!"BendMir.OutputEntry.run user input {a.proof} refl refl"
  let some p := a.stream (some "(BendMir.Buffered.stop_at input fd 0)") | return body
  return withStream body p

-- This predicts only the tree shape. AnTT derives each fork and completion from the linked book.
inductive Jobs where
  | done
  | fork (child parent : Jobs)
  | sleep (ms : Nat) (next : Jobs)
  | query (next : Jobs)
  | output (fd : Nat) (xs : List Nat) (line : Bool) (next : Jobs)
  | exit (code : Nat)
  | die (code : Nat) (xs : List Nat)

def Jobs.evidence (resumed : Bool) : Jobs → String × String
  | .done => ("BendMir.Drain.leaf", "refl")
  | .exit n => if resumed && n >= 256 then ("BendMir.SendJob.denied", "(BendMir.Spawn.rejected refl refl)") else (s!"(BendMir.Drain.exits {n})", "(omega,refl)")
  | .die n xs =>
    let ns := xs.foldr (fun x rest => s!"{x} ∷ {rest}") "[]"
    let words := xs.foldr (fun _ rest => s!"(omega,{rest})") "tt"
    if resumed then (s!"(BendMir.SendJob.reported {n} ({ns}))", s!"(BendMir.Spawn.warning {n} ({ns}) refl omega refl refl)") else
      (s!"(BendMir.Drain.fails {n} ({ns}))", s!"(omega,{words},refl)")
  | .sleep ms next =>
    let (t,h) := next.evidence true
    (s!"(BendMir.Drain.nap {ms} {t})", s!"(omega,refl,{h})")
  | .query next =>
    let (t,h) := next.evidence true
    (s!"(BendMir.Drain.send 1 [] {t} BendMir.Drain.leaf)", s!"(BendMir.Spawn.silent refl refl refl refl {h})")
  | .output fd xs line next =>
    let (t,h) := next.evidence true
    let ns := xs.foldr (fun x rest => s!"{x} ∷ {rest}") "[]"
    let suffix := if line then "[ 10 ]" else "[]"
    (s!"(BendMir.Drain.send {fd} (BendMir.Utf8Text.bytes ({ns}) {suffix}) {t} BendMir.SendJob.fallback)", s!"(BendMir.Spawn.standard refl refl refl {h})")
  | .fork child parent =>
    let (c,h) := child.evidence false
    let (p,g) := parent.evidence false
    (s!"(BendMir.Drain.branch {c} {p})", s!"(refl,refl,refl,{h},{g})")

def jobs (bk : Book) : Nat → Term → Jobs → Option (Jobs × Nat)
  | 0, _, _ => none
  | n+1, Lam Q0 (Lam Q1 (App Q1 (App Q0 action (Var 1)) (Lam Q1 (App Q1 (Var 1) (Var 0))))), rest => do
    match action with
    | Ref "IO.thread__count" => return (.query rest,n)
    | Ref k =>
      let d ← bk.get k
      guard (!d.o)
      jobs bk n d.v rest
    | App Q1 (App Q0 (Ref "IO.pure") (Ref "Unit")) (Tup Q1 (Lab "Unit") (Lab "()")) => return (rest,n)
    | App Q1 (App Q0 (Ref "IO.pure") (Ref "U32")) (Ref key) =>
      let _ ← word bk key
      return (rest,n)
    | App Q1 (Ref "IO.sleep") (Ref key) => return (.sleep (← word bk key) rest,n)
    | App Q1 (Ref "IO.exit") x => return (.exit (← valueWord (← closedValue bk x)),n)
    | App Q1 (App Q1 (App Q0 (Ref "IO.die") (Ref "Unit")) (Ref key)) xs =>
      return (.die (← word bk key) ((← letters bk xs).map Prod.snd),n)
    | App Q1 (Ref op) xs =>
      if op == "IO.print" || op == "IO.write" || op == "IO.print__err" then do
        let codes ← (letters bk xs).map (·.map Prod.snd) <|> (closedValue bk xs 2000000 >>= textValues valueWord)
        return (.output (if op == "IO.print__err" then 2 else 1) codes (op != "IO.write") rest,n)
      else none
    | App Q1 (App Q0 (Ref "IO.spawn") _) child =>
      let (c,left) ← jobs bk n child .done
      return (.fork c rest,left)
    | App Q1 (App Q1 (App Q0 (App Q0 (Ref "IO.bind") (Ref "U32")) _) first) (Lam Q1 next) =>
      let some (Ref "IO.thread__count") := action? first | none
      let (tail,left) ← jobs bk n (inst next (u32Term 1)) rest
      return (.query tail,left)
    | App Q1 (App Q1 (App Q0 (App Q0 (Ref "IO.bind") (Ref "Unit")) _) first) (Lam Q1 next) =>
      let (tail,left) ← jobs bk n next rest
      jobs bk (min left n) first tail
    | _ => none
  | _, _, _ => none
termination_by fuel _ _ => fuel

def Jobs.direct : Jobs → Option (String × String × String)
  | .done => some ("(BendMir.Semantics.finish 0)", "(BendMir.Spawn.final user 4096 input 0 omega refl)", "(BendMir.Buffered.stop_at input fd 0)")
  | .exit n => do
    guard (n < 256)
    return (s!"(BendMir.Semantics.finish {n})", s!"(BendMir.Spawn.final user 4096 input {n} omega refl)", s!"(BendMir.Buffered.stop_at input fd {n})")
  | .query next => do
    let (spec,p,h) ← next.direct
    return (s!"(BendMir.WriteTrace.output_trace input 1 [] {spec})", s!"(BendMir.Spawn.query user 4096 input refl refl {p})",
      s!"(BendMir.Buffered.text input fd 1 [] [] (refl,refl) {h})")
  | .output fd xs line next => do
    let (spec,p,h) ← next.direct
    let ns := xs.foldr (fun x rest => s!"{x} ∷ {rest}") "[]"
    let tail := if line then "[ 10 ]" else "[]"
    let chunk := s!"(BendMir.Utf8Text.bytes ({ns}) {tail})"
    return (s!"(BendMir.WriteTrace.output_trace input {fd} {chunk} {spec})",
      s!"(BendMir.Spawn.print user 4096 input {fd} {chunk} omega (refl,refl) refl {p})",
      s!"(BendMir.Buffered.text input fd {fd} ({ns}) {tail} (refl,refl) {h})")
  | _ => none

def direct (bk : Book) : Option String := do
  let entry ← bk.get "io.start"
  guard (entry.v == App Q1 (Ref "io.finish") (App Q1 (App Q0 (Ref "main") (Ref "Unit")) (Ref "io.emit")))
  let main := (← bk.get "main").v
  if let some p := printed bk main then return p
  guard (bk.get "IO.thread__count").isSome
  let (tree,_) ← jobs bk 2000 main .done
  let (spec,p,h) ← tree.direct
  return withStream (establish spec p) h

def blockedReceive (bk : Book) (t : Term) : Option String := do
  let (App Q1 (App Q0 (Ref "Chan.new") _) (Ref key), body) ← boundAction t | none
  let (App Q1 (App Q1 (App Q0 (Ref "io.mail__recv") _) _) (Var 4), _) ← boundAction body | none
  let cap ← word bk key
  return establish "BendMir.Drain.outcome input 1" s!"BendMir.Deadlock.certify user 2000 {cap} omega input (refl,refl,refl,refl) refl"

def Jobs.noSleep : Jobs → Bool
  | .sleep .. => false
  | .fork c p => c.noSleep && p.noSleep
  | .query t | .output _ _ _ t => t.noSleep
  | _ => true

-- Keep enough turns for a failed standard write and its fallback before a sleeping child runs.
def Jobs.finishes : Jobs → Nat → Bool
  | .query t, n+1 | .output _ _ _ t, n+1 => t.finishes n
  | .done, _ => true
  | _, _ => false

def Jobs.isolated : Jobs → Nat → Bool
  | .sleep _ t, slice => t.isolated ((slice + 62) % 64)
  | .query t, slice | .output _ _ _ t, slice => t.isolated ((slice + 63) % 64)
  | .fork c p, slice => (c.noSleep && p.noSleep) || (slice >= 2 && p.finishes (slice - 2) && c.isolated 63)
  | _, _ => true

def quiet (bk : Book) : Option String := do
  guard (bk.get "IO.thread__count").isSome
  let mut t := Ref "io.start"
  let mut left := 2000000
  for i in [:4096] do
    let (v,n) := Term.val bk true left Q2 t
    guard (n != 0)
    left := n
    if let Tup Q1 (Lab "Exit") (Tup Q1 x (Lab "()")) := v then
      let code ← valueWord x
      guard (code < 256)
      let evidence := String.join (List.replicate i "(refl,refl,") ++ "refl" ++ String.ofList (List.replicate i ')')
      return (establish s!"BendMir.Spawn.quiet input {i} {code}"
        s!"BendMir.Spawn.replay user 4096 {code} input omega {i} (ref \"io.start\") {evidence}") ++ s!"

abbrev pub silent_turns : ℕ
silent_turns = {i}

abbrev pub silent_status : ℕ
silent_status = {code}"
    let Tup Q1 (Lab "io.linux") (Tup Q1 j (Tup Q1 a (Tup Q1 b (Tup Q1 c (Tup Q1 d
        (Tup Q1 xs (Tup Q1 k (Lab "()")))))))) := v | none
    guard (j == u32Term 0 && a == u32Term 1 && b == u32Term 0 && c == u32Term 0 && d == u32Term 0 && xs == Responses.listTerm [])
    t := App Q1 k (Responses.reply 0 0 [])
  none

def channelTerminal (bk : Book) (schedule : Term) : Option String := do
  guard ((bk.get "io.allocate").isSome)
  let (op, remaining) := Term.val bk true 400000 Q2 schedule
  guard (remaining != 0)
  match op with
  | Tup Q1 (Lab "Emit") _ =>
    return establish "BendMir.Semantics.finish 0" "BendMir.Spawn.replay user 4096 0 input omega 0 (ref \"io.start\") refl"
  | Tup Q1 (Lab "Exit") (Tup Q1 x (Lab "()")) =>
    let n ← valueWord x
    return establish s!"BendMir.Diagnostic.result input {n}" s!"BendMir.Spawn.status user 4096 input {n} refl (omega,refl)"
  | Tup Q1 (Lab "Halt") (Tup Q1 x (Tup Q1 msg (Lab "()"))) =>
    let n ← valueWord x
    let xs ← textValues valueWord msg
    let ns := xs.foldr (fun x rest => s!"{x} ∷ {rest}") "[]"
    let (_,h) := (Jobs.die n xs).evidence false
    return establish s!"BendMir.Diagnostic.report input {n} ({ns})" s!"BendMir.Spawn.diagnostic user 4096 input {n} ({ns}) refl {h}"
  | _ => none

def scheduled (bk : Book) : Option String := do
  let entry ← bk.get "io.start"
  let App Q1 (Ref "io.finish") schedule := entry.v | none
  let App Q1 (App Q0 (App Q1 (Ref "io.schedule") _) (Ref "Unit")) (Ref "io.emit") := schedule | none
  let d ← bk.get "main"
  if let some proof := blockedReceive bk d.v then return proof
  let some (tree,_) := jobs bk 2000 d.v .done | channelTerminal bk schedule
  guard (tree.isolated 63)
  let (shape,h) := tree.evidence false
  let decl := s!"

abbrev pub tasks : BendMir.Drain.Tree
tasks = {shape}"
  let proof := establish "BendMir.Drain.model input tasks" s!"BendMir.Spawn.certify user 2000 tasks input refl {h} refl"
  unless tree.noSleep do return decl ++ proof
  return decl ++ proof ++ "

pub nonparking : BendMir.Quantum.awake tasks ≡ true
nonparking = refl"

def compile (bk : Book) : String := (proof bk <|> computedExit bk <|> liveArithmetic bk).getD "
abbrev pub compiled_user : Book
compiled_user = user

abbrev pub compiled_types : Book
compiled_types = types

abbrev pub compiled_extra : Book
compiled_extra = extra

pub transfer : (n : ℕ) → Evaluates book (ref \"io.start\") (exit_term n)
    → Evaluates (with_base compiled_user) (ref \"io.start\") (exit_term n)
transfer _ h = h" ++ (quiet bk <|> direct bk <|> scheduled bk).getD ""

end Lower
