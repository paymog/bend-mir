import Operators

open Term Quan Numeric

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

def exportBook (path : String) : IO Unit := do
  let input ← IO.FS.readFile path
  let bk ← IO.ofExcept (Book.parse input)
  IO.ofExcept bk.check
  if bk.defs.any (fun d => !(operands d.k).isEmpty) && !numericBase bk then
    throw (IO.userError "unexpected Bend numeric representation")
  IO.FS.withFile (path ++ ".checked") .write fun out => do
    for d in bk.defs do
      unless signature (operands d.k) d.T do throw (IO.userError s!"unexpected operator type: {d.k}")
      out.putStrLn s!"{d.k}\t{d.o}\t{emit d.T}\t{emit d.v}"
  if let some path ← IO.getEnv "BENDTT_ADAPTERS" then
    let adapters ← IO.FS.readFile path
    IO.FS.withFile (path ++ ".terms") .write fun out => do
      for line in adapters.splitOn "\n" do
        let [name, body] := line.splitOn "\t" | throw (IO.userError "invalid adapter")
        let (t, stop) ← IO.ofExcept (((Term.parse []).run body.toUTF8).run 0)
        unless stop == body.utf8ByteSize do throw (IO.userError s!"trailing input in {name}")
        out.putStrLn s!"{name}\t{emit t}"

#eval show IO Unit from do
  let some path ← IO.getEnv "BENDTT_EXPORT" | throw (IO.userError "missing BENDTT_EXPORT")
  exportBook path
