import Protocol

namespace Loops
open Term Quan Evaluation Protocol

-- A driver is a core loop, not a total function in the user's proof environment.
def steps := [("poll__ready", "poll__step"), ("socket__call", "socket__step"), ("drive", "drive__step")]

def body (name step : String) := Lam Q1 (App Q1 (call step (Var 0)) (Ref name))

def target (pre name : String) :=
  (steps.find? (fun pair => name == pre ++ pair.1)).map fun pair => pre ++ pair.2

def install (pre : String) (d : Def) : Def :=
  match target pre d.k with
  | none => d
  | some step => { d with v := body d.k step, o := false }

def close (pre : String) (src : Book) := Book.of (src.defs.map (install pre))

def ready (pre : String) (src : Book) := steps.all fun (name,step) =>
  (src.get (pre ++ name)).any (·.o) && (src.get (pre ++ step)).any (!·.o)

private theorem unit_ok {r : Except String Unit} : r.isOk = true ↔ r = .ok () := by
  cases r <;> simp [Except.isOk, Except.toBool]

def typed (bk : Book) (d : Def) : Bool :=
  let ck := if d.o then Book.of (bk.defs.map ({ · with o := false })) else bk
  decide (ren Nat.succ d.v = d.v) && (Term.check ck FUEL [] d.T T1).isOk &&
    (Term.check ck FUEL [] d.v d.T).isOk

def checks (bk : Book) := bk.defs.all (typed bk)

variable {bk : Book} {d : Def} {name step : String} {x : Term}

theorem sound (ok : checks bk = true) : bk.WellTyped := by
  have each (k : String) (e : Def) (h : bk.get k = some e) := by
    rw [get_find] at h
    have a := List.all_eq_true.mp ok e (List.mem_of_find?_eq_some h)
    simp only [typed, Bool.and_eq_true, decide_eq_true_eq, unit_ok] at a
    exact a
  have closed : bk.Closed := fun k e h => ren_closed (each k e h).1.1
  have K ck t T (s : Sees ck bk) := (chk s FUEL [] t T nofun).2
  simp only [Chk, Ctx.decl, Ctx.drop, sub_var] at K
  intro k e h
  obtain ⟨⟨_,ht⟩,hv⟩ := each k e h
  refine ⟨K _ _ _ ?_ ht, K _ _ _ ?_ hv, closed k e h⟩ <;> intro j a g <;>
    split at g <;> (try (rw [get_find] at g; simp [Book.of, List.find?_map, Function.comp_def] at g; obtain ⟨a, g, rfl⟩ := g; rw [← get_find] at g)) <;>
    exact ⟨a.o, g, closed j a g⟩

theorem installed (pre : String) (src : Book) (k : String) :
    (close pre src).get k = (src.get k).map (install pre) := by
  rw [get_find, get_find]
  have same : (fun d => (install pre d).k == k) = (fun d : Def => d.k == k) := by
    funext d; unfold install; split <;> rfl
  simp only [close, Book.of, List.find?_map, Function.comp_def, same]

def link (pre : String) (src : Book) : Except String Book := do
  unless ready pre src do throw "missing runtime loop or step"
  let bk := close pre src
  unless checks bk do throw "ill-typed core driver"
  return bk

theorem linked {pre : String} {src : Book} (ok : link pre src = .ok bk) :
    ready pre src = true ∧ bk = close pre src ∧ bk.WellTyped := by
  unfold link at ok
  by_cases r : ready pre src = true <;> by_cases c : checks (close pre src) = true <;>
    simp [r, c, pure, bind, Except.bind, Except.pure, throw, throwThe] at ok
  subst bk
  exact ⟨r, rfl, sound c⟩

theorem waiting (get : bk.get name = some d) (eq : d.v = body name step) : Value bk (Ref name) := by
  refine Value.call (xs := []) get .nil ?_
  rw [eq]; exact walk_sound (o := none) rfl

theorem unfoldStep (get : bk.get name = some d) (eq : d.v = body name step) (v : Value bk x) :
    Eval bk (call name x) (App Q1 (call step x) (Ref name)) := by
  exact reduce (args := [(Q1,x)]) (body := body name step) (by rw [get, Option.map_some, eq])
    (.cons (fun _ => v) .nil) rfl

theorem iteration (pre : String) (src : Book) (h : src.get name = some d)
    (bound : target pre name = some step) (v : Value (close pre src) x) :
    Value (close pre src) (Ref name) ∧
    Eval (close pre src) (call name x) (App Q1 (call step x) (Ref name)) := by
  have get : (close pre src).get name = some (install pre d) := by rw [installed, h]; rfl
  rw [get_find] at h
  have key : d.k = name := by simpa using List.find?_some h
  have eq : (install pre d).v = body name step := by simp [install, key, bound]
  exact ⟨waiting get eq, unfoldStep get eq v⟩

theorem unchanged (pre : String) (src : Book) (h : target pre name = none) :
    (close pre src).get name = src.get name := by
  rw [installed]
  cases e : src.get name with
  | none => rfl
  | some a =>
    rw [get_find] at e
    have key : a.k = name := by simpa using List.find?_some e
    simp [install, key, h]

end Loops
