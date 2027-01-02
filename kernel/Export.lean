import Pool
import Projection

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

def linkEffects (bk : Book) (adapters : Book) : Except String Book := do
  let some linux := bk.get "linux" | throw "missing linux effect"
  let some impl := adapters.get "linux" | throw "missing linux implementation"
  unless linux.o && linux.T == impl.T do throw "unexpected linux signature"
  let defs := bk.defs.flatMap fun d =>
    if d.k == "linux" then adapters.defs
    else if (adapters.get d.k).isSome then []
    else [d]
  let linked := Book.of defs
  linked.check
  return linked

def exportBook (path : String) : IO Unit := do
  let input ← IO.FS.readFile path
  let bk ← IO.ofExcept (Book.parse input)
  IO.ofExcept bk.check
  let bk ← match ← IO.getEnv "BENDTT_ADAPTERS" with
    | none => pure bk
    | some file => do
      let adapters ← IO.ofExcept (Book.parse (← IO.FS.readFile file))
      let linked ← IO.ofExcept (linkEffects bk adapters)
      IO.FS.withFile (path ++ ".bindings") .write fun out => do
        for (name, target) in Link.bindings do
          out.putStrLn s!"{name}\t{target}"
      pure linked
  let bk ← match ← IO.getEnv "BENDTT_LINK" with
    | none => pure bk
    | some dir => do
      let read := fun name => do IO.ofExcept (Book.parse (← IO.FS.readFile (dir ++ "/" ++ name)))
      let effects ← read "effects.bendtt"
      let adapters ← read "Adapters.bendtt"
      let runtime ← IO.ofExcept (linkEffects effects adapters)
      let floats ← read "f32.bendtt"
      let clocks := ((← IO.getEnv "BENDTT_CLOCKS").getD "").splitOn "\t" |>.filter (!·.isEmpty)
      let linked ← IO.ofExcept (Link.program clocks effects runtime floats bk (← IO.FS.readFile (path ++ ".link")))
      IO.ofExcept (Pool.share linked bk)
  if bk.defs.any (fun d => !(operands d.k).isEmpty) && !numericBase bk then
    throw (IO.userError "unexpected Bend numeric representation")
  for d in bk.defs do
    unless signature (operands d.k) d.T do throw (IO.userError s!"unexpected operator type: {d.k}")
  let linked := (← IO.getEnv "BENDTT_LINK").isSome
  let selected ← if linked then IO.ofExcept (Projection.select bk) else pure bk
  IO.FS.withFile (path ++ ".checked") .write fun out => do
    for d in selected.defs do
      out.putStrLn s!"{d.k}\t{d.o}\t{emit d.T}\t{emit d.v}"
  if linked then
    IO.FS.withFile (path ++ ".projection") .write fun out => do
      for d in selected.defs, i in [:selected.defs.length] do
        out.putStrLn s!"pub lookup_{i} : get book {reprStr d.k} ≡ some {emit d.v}"
        out.putStrLn s!"lookup_{i} = refl"

#eval show IO Unit from do
  let some path ← IO.getEnv "BENDTT_EXPORT" | throw (IO.userError "missing BENDTT_EXPORT")
  exportBook path
