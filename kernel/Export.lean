import Pool
import Channels
import Projection

import Lower

open Term Quan Numeric Encoding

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

def typeDependencies (bk selected : Book) : Except String (List Def) := do
  let mut seen := Std.HashSet.ofList (selected.defs.map Def.k)
  let mut todo := selected.defs.flatMap (Projection.refs ·.T)
  let mut extra := []
  for _ in [:bk.defs.length + 1] do
    if todo.isEmpty then break
    let mut next := []
    for k in todo do
      if seen.contains k then continue
      let some d := bk.get k | throw s!"missing type dependency: {k}"
      seen := seen.insert k
      extra := d :: extra
      next := Projection.refs d.v ++ next
    todo := next
  return extra.reverse

def exportBook (path : String) : IO Unit := do
  let input ← IO.FS.readFile path
  let source ← IO.ofExcept (Book.parse input)
  IO.ofExcept source.check
  let bk := source
  let bk ← match ← IO.getEnv "BENDTT_ADAPTERS" with
    | none => pure bk
    | some file => do
      let adapters ← IO.ofExcept (Book.parse (← IO.FS.readFile file))
      let linked ← IO.ofExcept (linkEffects bk adapters)
      IO.FS.withFile (path ++ ".bindings") .write fun out => do
        for (name, target) in Link.bindings do
          out.putStrLn s!"{name}\t{target}"
      IO.ofExcept (Loops.link "" linked)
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
      let channels ← IO.ofExcept (Channels.specialize linked bk)
      IO.ofExcept (Pool.share channels bk)
  if bk.defs.any (fun d => !(operands d.k).isEmpty) && !numericBase bk then
    throw (IO.userError "unexpected Bend numeric representation")
  for d in bk.defs do
    unless signature (operands d.k) d.T do throw (IO.userError s!"unexpected operator type: {d.k}")
  let linked := (← IO.getEnv "BENDTT_LINK").isSome
  let selected ← if linked then IO.ofExcept (Projection.select bk) else pure bk
  for d in selected.defs do
    unless Encoding.safe d.k && supported d.T && supported d.v do
      throw (IO.userError s!"cannot encode definition: {d.k}")
  IO.FS.withFile (path ++ ".checked") .write fun out => do
    for d in selected.defs do
      out.putStrLn s!"{d.k}\t{d.o}\t{emit d.T}\t{emit d.v}"
  if linked then
    let extra ← IO.ofExcept (typeDependencies bk selected)
    IO.FS.withFile (path ++ ".projection") .write fun out => do
      out.putStrLn "abbrev pub input_book : Book\ninput_book ="
      for d in source.defs do
        unless Encoding.safe d.k && supported d.T && (d.o || supported d.v) do
          throw (IO.userError s!"cannot encode source definition: {d.k}")
        unless d.o do out.putStrLn s!"    ({reprStr d.k}, {emit d.v}) ∷"
      out.putStrLn "    []\n\nabbrev pub input_types : Book\ninput_types ="
      for d in source.defs do
        out.putStrLn s!"    ({reprStr d.k}, {emit d.T}) ∷"
      out.putStrLn "    []\n"
      out.putStrLn "abbrev pub types : Book\ntypes ="
      for d in selected.defs do
        out.putStrLn s!"    ({reprStr d.k}, {emit d.T}) ∷"
      out.putStrLn "    []\n\nabbrev pub extra : Book\nextra ="
      for d in extra do
        unless Encoding.safe d.k && supported d.v do throw (IO.userError s!"cannot encode type dependency: {d.k}")
        out.putStrLn s!"    ({reprStr d.k}, {emit d.v}) ∷"
      out.putStrLn "    []\n"
      for d in selected.defs, i in [:selected.defs.length] do
        out.putStrLn s!"pub lookup_{i} : get book {reprStr d.k} ≡ some {emit d.v}"
        out.putStrLn s!"lookup_{i} = refl"
      out.putStrLn (Lower.compile selected)

#eval show IO Unit from do
  let some path ← IO.getEnv "BENDTT_EXPORT" | throw (IO.userError "missing BENDTT_EXPORT")
  exportBook path
