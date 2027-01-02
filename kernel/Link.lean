import Primitives
import Alarms
import TextEncoding

open Term Quan
namespace Link

def rename (f : String → String) : Term → Term
  | Ref k => Ref (f k)
  | Ann x t => Ann (rename f x) (rename f t)
  | Let q v b => Let q (rename f v) (rename f b)
  | Typ q => Typ (rename f q)
  | Term.Min a b => Term.Min (rename f a) (rename f b)
  | All q a b => All q (rename f a) (rename f b)
  | Lam q b => Lam q (rename f b)
  | App q g x => App q (rename f g) (rename f x)
  | Sig q a b => Sig q (rename f a) (rename f b)
  | Tup q x y => Tup q (rename f x) (rename f y)
  | Prj h => Prj (rename f h)
  | Mat k h m => Mat k (rename f h) (rename f m)
  | Eql a b t => Eql (rename f a) (rename f b) (rename f t)
  | Rwt e p b => Rwt (rename f e) (rename f p) (rename f b)
  | t => t

def library (bk : Book) (prefixName : String) (names : List String) : List Def :=
  let f := fun (k : String) => if names.contains k then prefixName ++ k else k
  bk.defs.map fun d => { d with k := f d.k, T := rename f d.T, v := rename f d.v }

def command (bk : Book) : List String → Except String Term
  | [] => do
    let some d := bk.get "main" | throw "no main"
    let App Q0 (Ref "IO") a := d.T | throw "main is not IO"
    if (bk.get "IO.spawn").isSome || (bk.get "Chan").isSome then
      let task := Lam Q0 (Lam Q1 (App Q1 (App Q0 (Ref "main") (Ref "Unit"))
        (Lam Q1 (App Q1 (Var 1) (Numeric.nilTag "Unit")))))
      let scheduled := App Q1 (Ref "io.schedule") task
      return App Q1 (Ref "io.finish") (App Q1 (App Q0 scheduled (Ref "Unit")) (Ref "io.emit"))
    let emit := if a == Ref "Unit" then Ref "io.emit" else Lam Q1 (Numeric.cons "Emit" (Numeric.nilTag "Unit"))
    return App Q1 (Ref "io.finish") (App Q1 (App Q0 (Ref "main") (Ref "Unit")) emit)
  | name :: numbers => do
    let some d := bk.get name | throw "no entry point"
    let mut t := Ref name
    let mut ty := d.T
    for n in numbers do
      let All q (Ref "U32") b := ty | throw "expected U32 argument"
      let some x := n.toNat? | throw "invalid U32 argument"
      unless q.live && x < 2^32 do throw "expected live U32 argument"
      t := App q t (Evaluation.u32Term x)
      ty := b
    unless ty == Ref "U32" do throw "expected U32 result"
    return Numeric.cons "Exit" t

def bindings : List (String × String) :=
  [("File", "U32"),
   ("Socket", "U32"),
   ("Listener", "U32"),
   ("IO.print", "io.print"),
   ("IO.write", "io.write"),
   ("IO.print__err", "io.print__err"),
   ("IO.thread__count", "io.thread__count"),
   ("IO.now", "io.now"),
   ("IO.random__u32", "io.random__u32"),
   ("Chan", "io.channel"),
   ("Chan.new", "io.allocate"),
   ("Chan.close", "io.shut"),
   ("IO.spawn", "io.spawn"),
   ("IO.sleep", "io.sleep"),
   ("TCP.try__accept", "io.try__accept"),
   ("TCP.try__recv", "io.try__recv"),
   ("TCP.try__recv__bytes", "io.try__recv__bytes"),
   ("TCP.try__send", "io.try__send"),
   ("TCP.try__send__bytes", "io.try__send__bytes"),
   ("UDP.try__send__to", "io.try__send__to"),
   ("UDP.try__send__bytes__to", "io.try__send__bytes__to"),
   ("UDP.try__recv__from", "io.try__recv__from"),
   ("UDP.try__recv__bytes__from", "io.try__recv__bytes__from"),
   ("TCP.listen", "io.listen"),
   ("TCP.connect", "io.connect"),
   ("TCP.accept", "io.accept"),
   ("TCP.send", "io.send"),
   ("TCP.send__bytes", "io.send__bytes"),
   ("TCP.recv", "io.recv"),
   ("TCP.recv__bytes", "io.recv__bytes"),
   ("UDP.bind", "io.udp__bind"),
   ("UDP.send__to", "io.send__to"),
   ("UDP.send__bytes__to", "io.send__bytes__to"),
   ("UDP.recv__from", "io.recv__from"),
   ("UDP.recv__bytes__from", "io.recv__bytes__from"),
   ("Socket.close", "io.close"),
   ("Listener.close", "io.close"),
   ("IO.args", "io.args"),
   ("IO.args__bytes", "io.args__bytes"),
   ("IO.get__env", "io.get__env"),
   ("File.open", "io.open"),
   ("File.open__bytes", "io.open__bytes"),
   ("File.read", "io.read"),
   ("File.read__line", "io.read__line"),
   ("File.read__bytes", "io.read__bytes"),
   ("File.read__at", "io.read__at"),
   ("File.size", "io.size"),
   ("File.write", "io.write__text"),
   ("File.write__bytes", "io.write__bytes"),
   ("File.write__at", "io.write__at"),
   ("File.close", "io.close"),
   ("F32.show", "fp.show"),
   ("F32.read", "fp.read"),
   ("F32.bits", "fp.raw"),
   ("F32.abs", "fp.absolute"),
   ("F32.neg", "fp.neg"),
   ("F32.to__u32", "fp.integer"),
   ("F32.from__nat", "fp.from__nat"),
   ("F32.add", "fp.add"),
   ("F32.sub", "fp.sub"),
   ("F32.mul", "fp.mul"),
   ("F32.div", "fp.div"),
   ("F32.mod", "fp.mod"),
   ("F32.floor", "fp.floor"),
   ("F32.ceil", "fp.ceil"),
   ("F32.trunc", "fp.trunc"),
   ("F32.sqrt", "fp.sqrt"),
   ("F32.is__eq", "fp.eq"),
   ("F32.is__ne", "fp.ne"),
   ("F32.is__lt", "fp.lt"),
   ("F32.is__le", "fp.le"),
   ("F32.is__gt", "fp.gt"),
   ("F32.is__ge", "fp.ge"),
   ("U32.to__f32", "fp.from__word")]

-- The hub name includes the content hash of bend-kit-time@0.3.0.6.
def clocks (prefixName : String) : List (String × String) :=
  [(prefixName ++ "mono.raw", "io.monotonic"), (prefixName ++ "wall.raw", "io.wall")]

def authorized (localClocks : List String) :=
  bindings ++ clocks "_30_xe035e487a16d6287ab671514ce0a6bef_2f_time_3a_" ++ localClocks.flatMap clocks

variable (localClocks : List String)

def replace (d : Def) : Except String Def :=
  match (authorized localClocks).lookup d.k with
  | none => .ok d
  | some name => if d.o then .ok { d with v := Ref name, o := false }
                 else .error s!"{d.k} is not opaque"

theorem replacement {d out : Def} (ok : replace localClocks d = .ok out) :
    out = d ∨ (d.o = true ∧ ∃ name, (d.k, name) ∈ authorized localClocks ∧
      out = { d with v := Ref name, o := false }) := by
  unfold replace at ok
  cases h : (authorized localClocks).lookup d.k with
  | none => simp only [h, Except.ok.injEq] at ok; exact .inl ok.symm
  | some name =>
    obtain ⟨before, after, eq, _⟩ := List.lookup_eq_some_iff.mp h
    cases flag : d.o <;> simp [h, flag] at ok
    exact .inr ⟨rfl, name, by rw [eq]; simp, ok.symm⟩

deriving instance DecidableEq for Def

def changesIO (name : String) := ["IO", "IO.OP", "IO.OP.arms"].contains name

def linked (user out : Book) : Bool :=
  user.defs.all fun d => changesIO d.k || match replace localClocks d, out.get d.k with
    | .ok expected, some actual => decide (actual = expected)
    | _, _ => false

theorem preserves {user out : Book} (ok : linked localClocks user out = true) {d : Def}
    (mem : d ∈ user.defs) (ordinary : changesIO d.k = false) :
    ∃ actual, out.get d.k = some actual ∧ (actual = d ∨
      (d.o = true ∧ ∃ name, (d.k, name) ∈ authorized localClocks ∧ actual = { d with v := Ref name, o := false })) := by
  have test := List.all_eq_true.mp ok d mem
  simp only [ordinary, Bool.false_or] at test
  cases get : out.get d.k <;> cases r : replace localClocks d <;> simp [get, r] at test
  case some.ok actual expected => exact ⟨actual, rfl, test.symm ▸ replacement localClocks r⟩

def program (localClocks : List String) (originalIO ioDefs floats user : Book) (config : String) : Except String Book := do
  let [entry, ioNames, fpNames] := config.splitOn "\n" | throw "invalid link manifest"
  let ioLib := library ioDefs "io." (ioNames.splitOn "\t")
  let ioBook := Book.of ioLib
  let fpLib := library floats "fp." (fpNames.splitOn "\t")
  for d in fpLib do
    if let some other := ioBook.get d.k then
      unless d = other do
        throw s!"inconsistent runtime definition: {d.k}"
  let defs := ioLib ++ fpLib.filter fun d => (ioBook.get d.k).isNone
  let libs := Book.of defs
  let mut extra := []
  for d in user.defs do
    if let some shared := libs.get d.k then
      let expected := if changesIO d.k then originalIO.get d.k else some shared
      unless expected == some d do throw s!"library name collision: {d.k}"
    else
      extra := (← replace localClocks d) :: extra
  let start ← command user (if entry.isEmpty then [] else entry.splitOn "\t")
  let result := Book.of (defs ++ extra.reverse ++ [⟨"io.start", App Q0 (Ref "IO.OP") (Ref "Unit"), start, false⟩])
  result.check
  unless linked localClocks user result do throw "linked definitions differ from the authorized replacements"
  unless Responses.checks result do throw "incompatible Linux request or reply representation"
  unless Protocol.checks result do throw "unrecognized Linux adapter implementation"
  unless Tasks.checks result do throw "unrecognized task queue or continuation adapter"
  unless Alarms.checks result do throw "unrecognized channel timeout adapter"
  unless TextEncoding.checks result do throw "unrecognized UTF-8 encoder"
  unless Primitives.checks result do throw "unrecognized primitive adapter"
  return result

end Link
