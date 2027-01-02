import Primitives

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

def program (ioDefs floats user : Book) (config : String) : Except String Book := do
  let entry :: ioNames :: fpNames :: mappings := config.splitOn "\n" | throw "missing link manifest"
  let ioLib := library ioDefs "io." (ioNames.splitOn "\t")
  let ioBook := Book.of ioLib
  let fpLib := library floats "fp." (fpNames.splitOn "\t")
  for d in fpLib do
    if let some other := ioBook.get d.k then
      unless d.T == other.T && d.v == other.v && d.o == other.o do
        throw s!"inconsistent runtime definition: {d.k}"
  let defs := ioLib ++ fpLib.filter fun d => (ioBook.get d.k).isNone
  let libs := Book.of defs
  let mut extra := []
  let mut aliases : Std.HashMap String String := {}
  for line in mappings do
    let [name, target] := line.splitOn "\t" | throw "invalid effect mapping"
    aliases := aliases.insert name target
  for d in user.defs do
    if let some shared := libs.get d.k then
      unless ["IO", "IO.OP", "IO.OP.arms"].contains d.k ||
          (d.T == shared.T && d.v == shared.v && d.o == shared.o) do
        throw s!"library name collision: {d.k}"
    else
      if let some target := aliases[d.k]? then
        unless d.o do throw s!"{d.k} is not opaque"
        extra := { d with v := Ref target, o := false } :: extra
      else
        extra := d :: extra
  let start ← command user (if entry.isEmpty then [] else entry.splitOn "\t")
  let result := Book.of (defs ++ extra.reverse ++ [⟨"io.start", App Q0 (Ref "IO.OP") (Ref "Unit"), start, false⟩])
  result.check
  unless Responses.checks result do throw "incompatible Linux request or reply representation"
  unless Protocol.checks result do throw "unrecognized Linux adapter implementation"
  unless Primitives.checks result do throw "unrecognized clock or entropy adapter"
  return result

end Link
