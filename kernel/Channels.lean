import Protocol
import Projection

namespace Channels
open Term Quan Numeric Protocol

abbrev Types := List Term

def tag (i : Nat) := "channel." ++ toString i

def index (bk : Book) (a : Term) : StateM Types Nat := fun ts =>
  let i := ts.findIdx (fun t => t == a || sameType bk t a)
  (i, if i = ts.length then ts ++ [a] else ts)

def pack (i : Nat) := Lam Q1 (cons (tag i) (Var 0))

def arms (a : Term) (i : Nat) (js : List Nat) :=
  let other := Lam Q1 (App Q1 (App Q1 (App Q0 (Ref "IO.die") a) (Ref "U32.lit1")) (nilTag "SNil"))
  let take := Prj (Lam Q1 (Lam Q1 (App Q1 (App Q0 (Ref "IO.pure") a) (Var 1))))
  js.foldr (fun j rest => Mat (tag j) (if tag i == tag j then take else other) rest) Efq

def unpack (a : Term) (i : Nat) (ts : Types) := Prj (arms a i (List.range ts.length))

def operations := [("Chan.send", "io.mail__send"), ("Chan.recv", "io.mail__recv"),
  ("Chan.try__send", "io.mail__try__send"), ("Chan.try__recv", "io.mail__try__recv")]

def apply (target : String) (a : Term) (i : Nat) (ts : Types) :=
  let r := App Q0 (Ref target) a
  App Q1 (if target.endsWith "__send" then App Q1 r (pack i) else r) (unpack a i ts)

abbrev Names := List (Term × String)

structure Work where
  types : Types := []
  names : Names := []
  pending : List Def := []
  active : List (String × List Arg) := []

def wrappers (user : Book) := user.defs.foldl (fun ks d =>
    if !d.o && (Projection.refs d.v).any ks.contains then d.k :: ks else ks)
  (operations.map Prod.fst)

def specializeArgs : List Arg → Term → Term → Option (Term × Term)
  | [], v, ty => some (v,ty)
  | (Q0,x) :: xs, Lam Q0 f, All Q0 _ ty =>
    if ren Nat.succ x == x then specializeArgs xs (inst f x) (inst ty x) else none
  | _, _, _ => none

theorem erasedArgs (bk : Book) (xs : List Arg) (v ty body result : Term)
    (ok : specializeArgs xs v ty = some (body,result)) : Pars bk (spine v xs) body := by
  induction xs generalizing v ty with
  | nil => simp [specializeArgs] at ok; rw [ok.1]; exact .refl
  | cons arg xs ih =>
    cases arg with
    | mk q x =>
      cases q <;> try contradiction
      cases v <;> try contradiction
      case Lam p f =>
        cases p <;> try contradiction
        cases ty <;> try contradiction
        case All q a t =>
          cases q <;> try contradiction
          simp only [specializeArgs] at ok
          split at ok <;> try contradiction
          exact .step (par_spine (a := App Q0 (Lam Q0 f) x) (.beta par_refl par_refl)) (ih _ _ ok)

private theorem restore (t : Term) (xs : List Arg) :
    spine (unspine t xs).1 (unspine t xs).2 = spine t xs := by
  induction t generalizing xs <;> try rfl
  case App q f x ih _ => exact ih ((q,x) :: xs)

-- Filter by the first lookup so a hidden name cannot expose a later definition.
def restrict (bk : Book) (keep : String → Bool) := Book.of (bk.defs.filter fun d => keep d.k)

theorem restrictedGet (bk : Book) (keep : String → Bool) (k : String) :
    (restrict bk keep).get k = if keep k then bk.get k else none := by
  have lookup (ds : List Def) : (ds.filter (fun d => keep d.k)).find? (·.k == k) =
      if keep k then ds.find? (·.k == k) else none := by
    induction ds with
    | nil => simp
    | cons d ds ih =>
      by_cases eq : d.k = k
      · cases h : keep k <;> simp [eq,h,ih]
      · cases h : keep d.k <;> simp [eq,h,ih]
  rw [get_find]
  change (bk.defs.filter fun d => keep d.k).find? (·.k == k) = _
  rw [lookup, ← get_find]

def visible (bk : Book) := restrict bk fun name => (bk.get name).any fun e => !e.o

theorem visibleGet (bk : Book) (k : String) :
    (visible bk).get k = (bk.get k).filter (fun d => !d.o) := by
  unfold visible
  rw [restrictedGet]
  cases bk.get k with
  | none => rfl
  | some d => cases h : d.o <;> simp [h,Option.filter]

theorem transparent {bk : Book} {k : String} {d : Def} (lookup : bk.get k = some d) (ok : d.o = false) :
    (visible bk).get k = some d := by simp [visibleGet,lookup,ok,Option.filter]

theorem hidden {bk : Book} {k : String} {d : Def} (lookup : bk.get k = some d) (ok : d.o = true) :
    (visible bk).get k = none := by simp [visibleGet,lookup,ok,Option.filter]

theorem wrapper (bk : Book) (orig : Term) (k : String) (d : Def) (xs : List Arg) (body result : Term)
    (call : unspine orig [] = (Ref k,xs)) (found : bk.get k = some d) (typed : bk.WellTyped) (transparentDef : d.o = false)
    (ok : specializeArgs xs d.v d.T = some (body,result)) : Pars (visible bk) orig body := by
  have h := restore orig []
  rw [call] at h
  change spine (Ref k) xs = orig at h
  rw [← h]
  exact .step (par_spine (.delta (transparent found transparentDef) (typed _ _ found).2.2)) (erasedArgs (visible bk) xs _ _ _ _ ok)

def expand (bk : Book) (ks : List String) (ts : Types) (recur : Term → StateM Work Term)
    (orig : Term) : StateM Work (Option Term) := do
  let (Ref k, (Q0,a) :: more) := orig.unspine [] | return none
  unless ks.contains k && ren Nat.succ a == a do return none
  let some d := bk.get k | return none
  if d.o then
    let some target := operations.lookup k | return none
    unless more.isEmpty do return none
    let (i,types) := index bk a (← get).types
    modify fun s => {s with types}
    return some (apply target a i ts)
  let some (body,ty) := specializeArgs ((Q0,a) :: more) d.v d.T | return none
  if let Lam Q0 _ := body then return none
  let s ← get
  if let some name := s.names.lookup orig then return some (Ref name)
  let args := (Q0,a) :: more
  -- Recursion can rearrange closed arguments, but cannot grow the set of types.
  if let some initial := s.active.lookup k then
    unless args.all initial.contains && !s.active.contains (k,args) do return none
    set {s with active := (k,args) :: s.active}
    let v ← recur body
    modify fun w => {w with active := s.active}
    return some v
  let name := "/channel/" ++ toString s.names.length
  -- Register before descending so a recursive call reuses the same definition.
  set {s with names := (orig,name) :: s.names, active := (k,args) :: s.active}
  let v ← recur body
  modify fun w => {w with pending := ⟨name,ty,v,false⟩ :: w.pending, active := s.active}
  return some (Ref name)

def rewrite (bk : Book) (ks : List String) (ts : Types) : Nat → Term → StateM Work Term
  | 0, t => pure t
  | n+1, t => do
    let go := rewrite bk ks ts n
    match t with
    | App Q0 f a =>
      if let some r ← expand bk ks ts go t then return r
      return App Q0 (← go f) a
    | App q f x => return App q (← go f) (← go x)
    | Ann x ty => return Ann (← go x) ty
    | Let q v b => return Let q (← go v) (← go b)
    | Lam q f => return Lam q (← go f)
    | Tup q a b => return Tup q (← go a) (← go b)
    | Prj h => return Prj (← go h)
    | Mat k a b => return Mat k (← go a) (← go b)
    | Rwt e p f => return Rwt (← go e) p (← go f)
    | _ => return t

def change (bk user : Book) (ks : List String) (ts : Types) (d : Def) : StateM Work Def := do
  if d.k == "DriverPayload.arms" then
    let arms := ts.zipIdx.foldr (fun (a,i) rest => Mat (tag i) (Sig Q1 a unitTy) rest) Efq
    return {d with T := All Q1 (Enu ((List.range ts.length).map tag)) T1, v := arms}
  if d.k == "DriverPayload" then
    return {d with v := Sig Q1 (Enu ((List.range ts.length).map tag)) (call "DriverPayload.arms" (Var 0))}
  if d.o || (user.get d.k).isNone then return d
  return {d with v := ← rewrite bk ks ts FUEL d.v}

def transform (bk user : Book) (ks : List String) (ts : Types) : List Def × Types × Names := Id.run do
  let mut work : Work := {}
  let mut defs := []
  for d in bk.defs do
    let (e,w) := change bk user ks ts d work
    defs := e :: (w.pending ++ defs)
    work := {w with pending := []}
  return (defs.reverse,work.types,work.names)

structure Site where
  target : String
  args : List Arg

def sites : Term → List Arg → List Site
  | Ref k, xs => if operations.any (·.2 == k) then [⟨k,xs⟩] else []
  | App q f x, xs => sites f ((q,x) :: xs) ++ sites x []
  | Ann a b, _ | Let _ a b, _ | Term.Min a b, _ | All _ a b, _
  | Sig _ a b, _ | Tup _ a b, _ | Mat _ a b, _ => sites a [] ++ sites b []
  | Typ a, _ | Lam _ a, _ | Prj a, _ => sites a []
  | Eql a b c, _ | Rwt a b c, _ => sites a [] ++ sites b [] ++ sites c []
  | Var _, _ | Enu _, _ | Lab _, _ | Efq, _ | Rfl, _ => []

def Site.payload (s : Site) := match s.args with
  | (Q0,a) :: _ => a
  | _ => Efq

def Site.code (s : Site) (bk : Book) (ts : Types) := (index bk s.payload ts).1

def Site.expected (s : Site) (bk : Book) (ts : Types) :=
  let i := s.code bk ts
  let decoder := (Q1, unpack s.payload i ts)
  (Q0,s.payload) :: (if s.target == "io.mail__send" || s.target == "io.mail__try__send"
    then [(Q1, pack i), decoder] else [decoder])

def Site.valid (s : Site) (bk : Book) (ts : Types) : Bool :=
  let i := s.code bk ts
  let prefixArgs := s.expected bk ts
  ren Nat.succ s.payload == s.payload && i < ts.length && s.args.take prefixArgs.length == prefixArgs

def usesOf (out : Book) := out.defs.flatMap fun d => sites d.v []

def layout (out : Book) (ts : Types) : Bool := Id.run do
  let some union := out.get "DriverPayload" | return false
  let some arms := out.get "DriverPayload.arms" | return false
  let labels := Enu ((List.range ts.length).map tag)
  return !union.o && !arms.o && union.T == T1 &&
    union.v == Sig Q1 labels (call "DriverPayload.arms" (Var 0)) &&
    arms.T == All Q1 labels T1 && ts.zipIdx.all fun (a,i) =>
      match Evaluation.walk arms.v [] [(Q1,Lab (tag i))] with
      | .reaches field => field == Sig Q1 a unitTy
      | _ => false

def pureBody := Lam Q0 (Lam Q1 (Lam Q0 (Lam Q1 (App Q1 (Var 0) (Var 2)))))

def agrees (bk out : Book) (ts : Types) : Bool :=
  let ss := usesOf out
  let payloads := (ss.map Site.payload).eraseDups
  decide ((out.get "IO.pure").map Def.v = some pureBody) && ss.all (·.valid bk ts) && payloads.all fun a => payloads.all fun b =>
    (index bk a ts).1 == (index bk b ts).1 || !sameType bk a b

def undoAdapter (bk : Book) (ts : Types) (t : Term) : Option Term := do
  let (Ref k,(Q0,a) :: _) := t.unspine [] | none
  let some (name,_) := operations.find? (·.2 == k) | none
  guard (t == apply k a (index bk a ts).1 ts)
  let source := App Q0 (Ref name) a
  guard (ren Nat.succ source == source && ren Nat.succ t == t)
  return source

def undo (bk : Book) (ts : Types) (ns : Names) : Term → Term
  | Ref k => ((ns.find? (·.2 == k)).map Prod.fst).getD (Ref k)
  | App q f x => match undoAdapter bk ts (App q f x) with
    | some t => t
    | none => App q (undo bk ts ns f) (undo bk ts ns x)
  | Let q x y => Let q (undo bk ts ns x) (undo bk ts ns y)
  | Ann x y => Ann (undo bk ts ns x) y
  | Tup q x y => Tup q (undo bk ts ns x) (undo bk ts ns y)
  | Lam q x => Lam q (undo bk ts ns x)
  | Prj x => Prj (undo bk ts ns x)
  | Mat k x y => Mat k (undo bk ts ns x) (undo bk ts ns y)
  | Rwt e p f => Rwt (undo bk ts ns e) p (undo bk ts ns f)
  | t => t

abbrev Evidence (bk : Book) (x y : Term) := Option (PLift (bk.WellTyped → Pars (visible bk) x y))

def exposed (bk : Book) (x y : Term) (next : (a b : Term) → Evidence bk a b) : Evidence bk x y :=
  match h : x.unspine [] with
  | (Ref k,(Q0,a) :: args) => match g : bk.get k with
    | some d => match p : specializeArgs ((Q0,a) :: args) d.v d.T with
      | some (body,ty) => do
        if clear : d.o = false then
          let ⟨e⟩ ← next body y
          return ⟨fun wt => pars_trans (wrapper bk x k d _ body ty h g wt clear p) (e wt)⟩
        else none
      | none => none
    | none => none
  | _ => none

private def pairProof {bk : Book} (go : (a b : Term) → Evidence bk a b)
    (C : Term → Term → Term) (congr : ∀ {x y a b}, Par (visible bk) x y → Par (visible bk) a b → Par (visible bk) (C x a) (C y b))
    (x a y b : Term) : Evidence bk (C x a) (C y b) := do
  let ⟨p⟩ ← go x y
  let ⟨v⟩ ← go a b
  return ⟨fun wt => pars2 C congr (p wt) (v wt)⟩

def reductions (bk : Book) : Nat → (x y : Term) → Evidence bk x y
  | 0, _, _ => none
  | n+1, x, y =>
    if h : x = y then some ⟨fun _ => h ▸ Pars.refl⟩ else
    let go := reductions bk n
    let structural : Evidence bk x y := match x, y with
    | App q f a, App r g b => if h : q = r then h ▸ pairProof go (App q) Par.app f a g b else none
    | Let q f a, Let r g b => if h : q = r then h ▸ pairProof go (Let q) Par.lett f a g b else none
    | Tup q f a, Tup r g b => if h : q = r then h ▸ pairProof go (Tup q) Par.tup f a g b else none
    | Ann f a, Ann g b => pairProof go Ann Par.ann f a g b
    | Rwt e a f, Rwt r b g => do
      let ⟨p⟩ ← go e r
      let ⟨v⟩ ← go a b
      let ⟨w⟩ ← go f g
      return ⟨fun wt => pars3 Rwt Par.rwt (p wt) (v wt) (w wt)⟩
    | Lam q f, Lam r g => do
      if h : q = r then
        let ⟨p⟩ ← go f g
        return ⟨fun wt => h ▸ pars_map (Lam q) (fun z => .lam z (.inl rfl)) (p wt)⟩
      else none
    | Prj f, Prj g => do
      let ⟨p⟩ ← go f g
      return ⟨fun wt => pars_map Prj Par.prj (p wt)⟩
    | Mat k f a, Mat j g b => if h : k = j then h ▸ pairProof go (Mat k) Par.mat f a g b else none
    | _, _ => none
    structural <|> exposed bk x y go

section
variable {bk : Book} {a b : Term}

def stableTree (s : Subst) : Term → Bool
  | Efq => true
  | Lam _ a => stableTree (Subst.up s) a
  | Prj a => stableTree s a
  | Mat _ a b => stableTree s a && stableTree s b
  | App p a x =>
    if (App p a x).node then x == sub s x && (sub s (App p a x)).node && stableTree s a
    else !(sub s (App p a x)).node
  | a => !(sub s a).node

private theorem stableLeaf {s : Subst} (tree : stableTree s a = true) (leaf : a.node = false) :
    (sub s a).node = false := by
  cases a <;> first | rfl | contradiction | simpa [stableTree,leaf] using tree
theorem treeWalk {source : Book} {e f : Env} {xs : List Arg} {o : Option Term} {s : Subst}
    (w : Walk source a e xs o) (tree : stableTree s a = true)
    (env : ∀ i, sub (Env.sub f) (s i) = Env.sub e i) : Walk source (sub s a) f xs o := by
  induction w generalizing f s with
  | lam live copy _ ih =>
    simp [stableTree] at tree
    refine .lam live copy (ih tree ?_)
    intro i
    cases i with
    | zero => rfl
    | succ i => simpa [Subst.up,sub_ren,Env.sub,Function.comp_def] using env i
  | prj live _ ih => exact .prj live (ih (by simpa [stableTree] using tree) env)
  | hit live _ ih => exact .hit live (ih (by simp [stableTree] at tree; exact tree.1) env)
  | miss live ne _ ih => exact .miss live ne (ih (by simp [stableTree] at tree; exact tree.2) env)
  | @app q a i e xs o node _ ih =>
    simp only [stableTree,node,ite_true,Bool.and_eq_true,beq_iff_eq] at tree
    obtain ⟨⟨eq,nd⟩,st⟩ := tree
    simp only [sub] at eq nd ⊢
    rw [← eq] at nd ⊢
    have val := env i
    rw [← eq] at val
    change Env.sub f i = Env.sub e i at val
    apply Walk.app nd
    rw [val]
    exact ih st env
  | @need t e takes =>
    apply Walk.need
    cases t <;> first | rfl | contradiction
  | @done t e xs node =>
    have eq : sub (Env.sub f) (sub s t) = sub (Env.sub e) t := by rw [sub_sub]; congr 1; exact funext env
    rw [← eq]
    exact .done (stableLeaf tree node)

def stableArgs : List Arg → Term → Bool
  | [], _ => true
  | (Q0,x) :: xs, Lam Q0 f => stableTree (Subst.one x) f && stableArgs xs (inst f x)
  | _, _ => false

theorem peeled {args xs : List Arg} {o : Option Term} {body : Term}
    (ok : stableArgs args body = true) (w : Walk bk body [] (args ++ xs) o) :
    ∃ t, Walk bk t [] xs o ∧ ∀ ty v r, specializeArgs args body ty = some (v,r) → v = t := by
  induction args generalizing body with
  | nil => exact ⟨body,w,fun ty v r eq => (by simp [specializeArgs] at eq; exact eq.1.symm)⟩
  | cons arg args ih =>
    obtain ⟨q,x⟩ := arg
    cases q <;> try contradiction
    cases body <;> try contradiction
    case Lam p f =>
      cases p <;> try contradiction
      simp only [stableArgs,Bool.and_eq_true] at ok
      cases w with
      | done => contradiction
      | lam _ _ walk =>
        have step : Walk bk (inst f x) [] (args ++ xs) _ := treeWalk walk ok.1 (f := []) (by
          intro i
          rw [env_nil,sub_var]
          cases i <;> rfl)
        obtain ⟨t,h,u⟩ := ih ok.2 step
        refine ⟨t,h,?_⟩
        intro ty v r eq
        cases ty <;> try contradiction
        case All q a k =>
          cases q <;> try contradiction
          simp only [specializeArgs] at eq
          split at eq <;> try contradiction
          exact u _ _ _ eq

inductive Branches (bk : Book) : Term → Term → Prop where
  | efq : Branches bk Efq Efq
  | lam {a b : Term} : Branches bk a b → Branches bk (Lam q a) (Lam q b)
  | prj {a b : Term} : Branches bk a b → Branches bk (Prj a) (Prj b)
  | mat {a b x y : Term} : Branches bk a b → Branches bk x y → Branches bk (Mat k a x) (Mat k b y)
  | app {a b : Term} : (App q a (Var i)).node = true → (App q b (Var i)).node = true →
      Branches bk a b → Branches bk (App q a (Var i)) (App q b (Var i))
  | leaf {a b : Term} : a.node = false → Pars (visible bk) a b → Branches bk a b


def After (bk : Book) : Option Term → Option Term → Prop
  | none, none => True
  | some a, some b => Pars (visible bk) a b
  | some a, none => ∃ b, Pars (visible bk) a b ∧ b.takes = true
  | none, some _ => False

theorem Branches.walk {source : Book} {e : Env} {xs : List Arg} {o r : Option Term}
    (tree : Branches bk a b) (w : Walk source a e xs o) (target : Walk (visible bk) b e xs r) : After bk o r := by
  induction w generalizing b with
  | need take =>
    have need : b.takes = true := by
      cases tree <;> try rfl
      case app => cases take
      case leaf nd _ => exact False.elim (Bool.noConfusion (nd.symm.trans (node_takes take)))
    rw [walk_sn target (.need need)]
    trivial
  | @done t e xs leaf =>
    cases tree <;> try contradiction
    case app nd _ _ => exact False.elim (Bool.noConfusion (nd.symm.trans leaf))
    case leaf p =>
      have start := pars_map (fun t => spine (sub (Env.sub e) t) xs) (fun z => par_spine (par_sub z (fun _ => par_refl))) p
      obtain ⟨v,path,h | ⟨h,take⟩⟩ := walk_pars' target
      · subst r; exact pars_trans start path
      · subst r; exact ⟨v,pars_trans start path,take⟩
  | lam live copy _ ih =>
    cases tree <;> try contradiction
    cases target <;> try contradiction
    exact ih (by assumption) (by assumption)
  | prj live _ ih =>
    cases tree <;> try contradiction
    cases target <;> try contradiction
    exact ih (by assumption) (by assumption)
  | hit live _ ih =>
    cases tree <;> try contradiction
    cases target <;> try contradiction
    case hit => exact ih (by assumption) (by assumption)
  | miss live ne _ ih =>
    cases tree <;> try contradiction
    cases target <;> try contradiction
    case miss => exact ih (by assumption) (by assumption)
  | app node _ ih =>
    cases tree with
    | leaf nd _ => exact False.elim (Bool.noConfusion (nd.symm.trans node))
    | app _ nd h =>
      cases target with
      | app _ t => exact ih h t
      | done no => exact False.elim (Bool.noConfusion (no.symm.trans nd))
      | need => contradiction

def branches (bk : Book) : Nat → (a b : Term) → Option (PLift (bk.WellTyped → Branches bk a b))
  | 0, _, _ => none
  | n+1, a, b =>
    if l : a.node = false then do
      let ⟨p⟩ ← reductions bk FUEL a b
      return ⟨fun wt => .leaf l (p wt)⟩
    else match a,b with
      | Efq, Efq => some ⟨fun _ => .efq⟩
      | Lam p f, Lam q g => do
        if eq : p = q then
          let ⟨h⟩ ← branches bk n f g
          return ⟨fun wt => eq ▸ Branches.lam (h wt)⟩
        else none
      | Prj f, Prj g => do
        let ⟨h⟩ ← branches bk n f g
        return ⟨fun wt => .prj (h wt)⟩
      | Mat i f x, Mat j g y => do
        if eq : i = j then
          let ⟨h⟩ ← branches bk n f g
          let ⟨v⟩ ← branches bk n x y
          return ⟨fun wt => eq ▸ Branches.mat (h wt) (v wt)⟩
        else none
      | App p f (Var i), App q g (Var j) => do
        if eq : p = q then
          if ij : i = j then
            if u : (App p f (Var i)).node = true then
              if v : (App p g (Var i)).node = true then
                let ⟨h⟩ ← branches bk n f g
                return ⟨fun wt => eq ▸ ij ▸ Branches.app u v (h wt)⟩
              else none
            else none
          else none
        else none
      | _,_ => none

theorem Branches.reduces (h : Branches bk a b) : Pars (visible bk) a b := by
  induction h with
  | efq => exact .refl
  | lam h ih => exact pars_map (Lam _) (fun z => .lam z (.inl rfl)) ih
  | prj h ih => exact pars_map Prj Par.prj ih
  | mat h g ih ig => exact pars2 (Mat _) Par.mat ih ig
  | app _ _ h ih => exact pars_map (fun f => App _ f (Var _)) (fun z => .app z par_refl) ih
  | leaf _ p => exact p

def Prepared (bk : Book) (orig body : Term) :=
  ∃ k args d v ty, orig.unspine [] = (Ref k,args) ∧ bk.get k = some d ∧ d.o = false ∧
    specializeArgs args d.v d.T = some (v,ty) ∧ stableArgs args d.v = true ∧ Branches bk v body

def prepare (bk : Book) (orig body : Term) : Option (PLift (bk.WellTyped → Prepared bk orig body)) :=
  match h : orig.unspine [] with
  | (Ref k,(Q0,x) :: xs) => match g : bk.get k with
    | some d => match p : specializeArgs ((Q0,x) :: xs) d.v d.T with
      | some (v,_ty) => do
        if clear : d.o = false then
          if stable : stableArgs ((Q0,x) :: xs) d.v = true then
            let ⟨w⟩ ← branches bk FUEL v body
            return ⟨fun wt => ⟨_,_,_,_,_,h,g,clear,p,stable,w wt⟩⟩
          else none
        else none
      | none => none
    | none => none
  | _ => none

theorem Prepared.reduces (h : Prepared bk a b) (wt : bk.WellTyped) : Pars (visible bk) a b := by
  obtain ⟨k,args,d,v,ty,p,g,clear,s,_,tree⟩ := h
  exact pars_trans (wrapper bk a k d args v ty p g wt clear s) tree.reduces

end

def restored (bk out : Book) (ts : Types) (ns : Names) : Bool :=
  (bk.defs.all fun d => d.k == "DriverPayload" || d.k == "DriverPayload.arms" ||
    match out.get d.k with
    | none => false
    | some e => d.T == e.T && d.o == e.o && d.v == undo bk ts ns e.v) &&
  ns.all fun (orig,name) => match out.get name with
    | none => false
    | some e => ren Nat.succ orig == orig && !e.o && (prepare bk orig (undo bk ts ns e.v)).isSome

theorem recovered (bk out : Book) (ts : Types) (ns : Names) (ok : restored bk out ts ns = true)
    (d : Def) (mem : d ∈ bk.defs)
    (ordinary : d.k ≠ "DriverPayload" ∧ d.k ≠ "DriverPayload.arms") :
    ∃ e, out.get d.k = some e ∧ d.T = e.T ∧ d.o = e.o ∧ d.v = undo bk ts ns e.v := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 d mem
  cases g : out.get d.k with
  | none => simp [ordinary.1, ordinary.2, g] at h
  | some e =>
    simp [ordinary.1, ordinary.2, g] at h
    obtain ⟨⟨t,o⟩,p⟩ := h
    exact ⟨e,rfl,t,o,p⟩

theorem preparedCall (bk out : Book) (ts : Types) (ns : Names) (ok : restored bk out ts ns = true)
    (typed : bk.WellTyped) (orig : Term) (name : String) (mem : (orig,name) ∈ ns) :
    ∃ e, out.get name = some e ∧ e.o = false ∧ Prepared bk orig (undo bk ts ns e.v) := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 (orig,name) mem
  cases g : out.get name with
  | none => simp [g] at h
  | some e =>
    simp [g] at h
    exact ⟨e,rfl,h.1.2,(Option.get _ h.2).down typed⟩

def specialize (bk user : Book) : Except String Book := do
  if (user.get "Chan").isNone then return bk
  let ks := wrappers user
  let (_,ts,_) := transform bk user ks []
  if ts.isEmpty then return bk
  let (defs,seen,ns) := transform bk user ks ts
  unless seen == ts do throw "inconsistent channel payload types"
  let out := Book.of defs
  unless layout out ts do throw "invalid channel payload union"
  unless agrees bk out ts do throw "inconsistent channel operation adapters"
  unless restored bk out ts ns do throw "channel specialization changed a source definition"
  out.check
  return out

theorem specializationChecked (bk user out : Book) (ok : specialize bk user = .ok out) :
    out = bk ∨ ∃ ts ns, layout out ts = true ∧ agrees bk out ts = true ∧ restored bk out ts ns = true ∧ out.check = .ok () := by
  unfold specialize at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  split at ok
  · exact .inl (Except.ok.inj ok).symm
  split at ok
  · exact .inl (Except.ok.inj ok).symm
  iterate 5 split at ok <;> try contradiction
  cases ok
  exact .inr ⟨_, _, by assumption, by assumption, by assumption, by assumption⟩

open Evaluation

private theorem decodeArms (a x : Term) (i : Nat) (js : List Nat) (mem : i ∈ js) :
    walk (arms a i js) [] [(Q1,Lab (tag i)), (Q1,Tup Q1 x (Lab "()"))] =
      .reaches (App Q1 (App Q0 (Ref "IO.pure") (sub (Env.sub [Lab "()", x]) a)) x) := by
  unfold arms
  induction js with
  | nil => simp at mem
  | cons j js ih =>
    simp only [List.foldr_cons, walk, Quan.live, ite_true]
    by_cases eq : tag i = tag j
    · simp only [eq, beq_self_eq_true, ite_true]
      rfl
    · have ne : i ≠ j := fun e => eq (congrArg tag e)
      simp only [eq, ite_false]
      exact ih ((List.mem_cons.mp mem).resolve_left ne)

theorem roundTrip (a x : Term) (i : Nat) (ts : Types) (valid : i < ts.length) (closed : Closed a) :
    walk (unpack a i ts) [] [(Q1,cons (tag i) x)] = .reaches (App Q1 (App Q0 (Ref "IO.pure") a) x) := by
  have h := decodeArms a x i (List.range ts.length) (List.mem_range.mpr valid)
  rw [closed] at h
  exact h

theorem delivered (bk : Book) (a x : Term) (i : Nat) (ts : Types) (valid : i < ts.length) (closed : Closed a) :
    Pars bk (App Q1 (unpack a i ts) (cons (tag i) x)) (App Q1 (App Q0 (Ref "IO.pure") a) x) := by
  have w := walk_sound (bk := bk) (o := some (App Q1 (App Q0 (Ref "IO.pure") a) x)) (roundTrip a x i ts valid closed)
  obtain ⟨v,h,e|⟨e,_⟩⟩ := walk_pars' w <;> cases e
  rw [env_nil, sub_var] at h
  exact h

theorem transfer (bk : Book) (a x : Term) (i : Nat) (ts : Types) (valid : i < ts.length) (closed : Closed a) :
    Pars bk (App Q1 (unpack a i ts) (App Q1 (pack i) x)) (App Q1 (App Q0 (Ref "IO.pure") a) x) := by
  have p : Par bk (App Q1 (pack i) x) (cons (tag i) x) :=
    Par.beta (f := cons (tag i) (Var 0)) par_refl par_refl
  exact .step (.app par_refl p) (delivered bk a x i ts valid closed)

theorem checkedSite (bk out : Book) (ts : Types) (ok : agrees bk out ts = true)
    (s : Site) (mem : s ∈ usesOf out) :
    Closed s.payload ∧ s.code bk ts < ts.length ∧ s.expected bk ts <+: s.args := by
  have good := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2 s mem
  simp only [Site.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at good
  refine ⟨ren_closed good.1.1, good.1.2, s.args.drop (s.expected bk ts).length, ?_⟩
  simpa only [good.2] using List.take_append_drop (s.expected bk ts).length s.args

theorem payloadType (bk out : Book) (ts : Types) (ok : agrees bk out ts = true)
    (typed : bk.WellTyped) (s : Site) (mem : s ∈ usesOf out) :
    ∃ a, ts[s.code bk ts]? = some a ∧ Conv bk a s.payload := by
  have lt := (checkedSite bk out ts ok s mem).2.1
  let p := fun t => t == s.payload || sameType bk t s.payload
  change ts.findIdx p < ts.length at lt
  refine ⟨ts[ts.findIdx p],List.getElem?_eq_getElem lt,?_⟩
  have h := List.findIdx_getElem (w := lt)
  simp only [p, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with eq|cv
  · rw [eq]; exact crefl
  · exact conv_sound (fun k d g => ⟨d.o,g,(typed k d g).2.2⟩) cv

theorem sharedTag (bk out : Book) (ts : Types) (ok : agrees bk out ts = true)
    (typed : bk.WellTyped) (s r : Site) (sent : s ∈ usesOf out) (received : r ∈ usesOf out)
    (same : s.code bk ts = r.code bk ts) : Conv bk s.payload r.payload := by
  obtain ⟨a,h,⟨u,p,q⟩⟩ := payloadType bk out ts ok typed s sent
  obtain ⟨b,g,cv⟩ := payloadType bk out ts ok typed r received
  rw [same, g] at h
  cases h
  exact conv_trans ⟨u,q,p⟩ cv

theorem checkedField (bk out : Book) (ts : Types) (ok : agrees bk out ts = true)
    (valid : layout out ts = true) (typed : bk.WellTyped) (live : out.Closed)
    (s : Site) (mem : s ∈ usesOf out) :
    let labels := Enu ((List.range ts.length).map tag)
    Pars out (Ref "DriverPayload") (Sig Q1 labels (call "DriverPayload.arms" (Var 0))) ∧
    ∃ a, Conv bk a s.payload ∧ Pars out (call "DriverPayload.arms" (Lab (tag (s.code bk ts)))) (Sig Q1 a unitTy) := by
  obtain ⟨a,atIndex,cv⟩ := payloadType bk out ts ok typed s mem
  cases u : out.get "DriverPayload" with
  | none => simp [layout, u] at valid
  | some d =>
    cases g : out.get "DriverPayload.arms" with
    | none => simp [layout, u, g] at valid
    | some e =>
      simp only [layout, u, g, Id.run, pure, Pure.pure, Bool.and_eq_true, beq_iff_eq] at valid
      have field := List.all_eq_true.mp valid.2 (a,s.code bk ts) (List.mem_zipIdx_iff_getElem?.mpr atIndex)
      have w : Walk out e.v [] [(Q1, Lab (tag (s.code bk ts)))] (some (Sig Q1 a unitTy)) := by
        apply walk_sound
        cases h : walk e.v [] [(Q1, Lab (tag (s.code bk ts)))] <;> simp [h] at field
        rw [field]; rfl
      obtain ⟨v,p,eq|⟨eq,_⟩⟩ := walk_pars' w <;> cases eq
      rw [env_nil, sub_var] at p
      have body := valid.1.1.2
      refine ⟨?_,a,cv,.step (.app (.delta g (live _ _ g)) par_refl) p⟩
      rw [← body]
      exact .step (.delta u (live _ _ u)) .refl

private theorem runArms {bk : Book} {a x start : Term} {i : Nat} (js : List Nat) (mem : i ∈ js)
    (ca : Closed a) (cx : Closed x) (v : Value bk x)
    (p : Reached bk start (App Q1 (App Q1 (arms a i js) (Lab (tag i))) (Tup Q1 x (Lab "()")))) :
    Reached bk start (App Q1 (App Q0 (Ref "IO.pure") a) x) := by
  induction js with
  | nil => simp at mem
  | cons j js ih =>
    simp only [arms,List.foldr_cons] at p
    by_cases eq : tag i = tag j
    · simp only [eq,beq_self_eq_true,ite_true] at p
      have h := Reached.next p (.app_f (.hit rfl))
      have u := Reached.next h (.split rfl (.tup (fun _ => v) .lab))
      have b := Reached.next u (.app_f (.beta rfl (fun _ => v) (by intro h; cases h)))
      have e := Reached.next b (.beta rfl (fun _ => .lab) (by intro h; cases h))
      have fixed := closed_ren (r := Nat.succ) cx
      unfold Term.Closed at ca cx
      simpa only [inst,sub,Subst.up,Subst.one,ca,fixed,cx] using e
    · have ne : i ≠ j := fun e => eq (congrArg tag e)
      exact ih ((List.mem_cons.mp mem).resolve_left ne) (.next p (.app_f (.miss rfl eq)))

theorem runTransfer (bk : Book) (a x : Term) (i : Nat) (ts : Types) (valid : i < ts.length)
    (ca : Closed a) (cx : Closed x) (v : Value bk x) :
    Nonempty (Evaluation.Evaluates bk (App Q1 (unpack a i ts) (App Q1 (pack i) x))
      (App Q1 (App Q0 (Ref "IO.pure") a) x)) := by
  apply Evaluation.evaluates_iff.mpr
  apply runArms (List.range ts.length) (List.mem_range.mpr valid) ca cx v
  have p : Eval bk (App Q1 (pack i) x) (cons (tag i) x) :=
    Eval.beta (f := cons (tag i) (Var 0)) rfl (fun _ => v) (by intro h; cases h)
  exact .next (.next .initial (.app_x .prj rfl p)) (.split rfl (.tup (fun _ => .lab) (.tup (fun _ => v) .lab)))

theorem checkedTransfer (bk out : Book) (ts : Types) (ok : agrees bk out ts = true)
    (s r : Site) (sent : s ∈ usesOf out) (received : r ∈ usesOf out)
    (send : (s.target == "io.mail__send" || s.target == "io.mail__try__send") = true)
    (recv : (r.target == "io.mail__send" || r.target == "io.mail__try__send") = false)
    (compatible : sameType bk s.payload r.payload = true) (x : Term) :
    ∃ encoder decoder,
      [(Q0,s.payload),(Q1,encoder)] <+: s.args ∧ [(Q0,r.payload),(Q1,decoder)] <+: r.args ∧
      Pars out (App Q1 decoder (App Q1 encoder x)) (App Q1 (App Q0 (Ref "IO.pure") r.payload) x) ∧
      (Closed x → Value out x → Nonempty (Evaluation.Evaluates out (App Q1 decoder (App Q1 encoder x))
        (App Q1 (App Q0 (Ref "IO.pure") r.payload) x))) := by
  have member (t : Site) (h : t ∈ usesOf out) : t.payload ∈ ((usesOf out).map Site.payload).eraseDups := by
    exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨t,h,rfl⟩)
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ (member s sent)
  have eq := List.all_eq_true.mp row _ (member r received)
  simp [compatible] at eq
  have a := (checkedSite bk out ts ok s sent).2.2
  obtain ⟨closed,lt,b⟩ := checkedSite bk out ts ok r received
  simp only [Site.expected, send, recv, ite_true, Bool.false_eq_true, ite_false] at a b
  refine ⟨pack (s.code bk ts), unpack r.payload (r.code bk ts) ts, ?_, b, ?_⟩
  · exact List.IsPrefix.trans ⟨[_],rfl⟩ a
  · change s.code bk ts = r.code bk ts at eq
    rw [eq]
    exact ⟨transfer out r.payload x _ ts lt closed,runTransfer out r.payload x _ ts lt closed⟩

theorem indexed (bk : Book) (a : Term) (ts : Types) :
    let (i,more) := (index bk a).run ts
    i < more.length ∧ ts <+: more := by
  let i := ts.findIdx (fun t => t == a || sameType bk t a)
  have le : i ≤ ts.length := List.findIdx_le_length
  change i < (if i = ts.length then ts ++ [a] else ts).length ∧ ts <+: (if i = ts.length then ts ++ [a] else ts)
  split
  · simp_all
  · exact ⟨Nat.lt_of_le_of_ne le (by assumption), List.prefix_refl ts⟩

theorem stable (bk : Book) (a : Term) (ts final : Types)
    (more : (index bk a ts).2 <+: final) :
    index bk a final = ((index bk a ts).1, final) ∧ (index bk a ts).1 < final.length := by
  let p := fun t => t == a || sameType bk t a
  have le : ts.findIdx p ≤ ts.length := List.findIdx_le_length
  have found : final.findIdx p = ts.findIdx p ∧ ts.findIdx p < final.length := by
    obtain ⟨suffix,rfl⟩ := more
    simp only [index, show (fun t => t == a || sameType bk t a) = p from rfl]
    by_cases h : ts.findIdx p = ts.length
    · rw [ite_eq_left h, List.append_assoc, List.findIdx_append, h, ite_eq_right (Nat.lt_irrefl _)]
      simp [p, List.findIdx_cons]
    · have lt := Nat.lt_of_le_of_ne le h
      simp only [ite_eq_right h,
        List.findIdx_append, ite_eq_left lt, List.length_append]
      exact ⟨trivial,by omega⟩
  have lt : final.findIdx p < final.length := found.1.symm ▸ found.2
  exact ⟨Prod.ext found.1 (ite_eq_right (Nat.ne_of_lt lt)),found.2⟩

theorem laterTransfer (bk : Book) (a x : Term) (ts final : Types)
    (more : (index bk a ts).2 <+: final) (closed : Closed a) :
    Pars bk (App Q1 (unpack a (index bk a final).1 final) (App Q1 (pack (index bk a ts).1) x))
      (App Q1 (App Q0 (Ref "IO.pure") a) x) := by
  have ⟨same,valid⟩ := stable bk a ts final more
  rw [same]
  exact transfer bk a x _ final valid closed

theorem mismatch (a x : Term) (i j : Nat) (ts : Types) (valid : j < ts.length)
    (different : tag i ≠ tag j) (closed : Closed a) :
    walk (unpack a i ts) [] [(Q1,cons (tag j) x)] = .reaches
      (App Q1 (App Q1 (App Q0 (Ref "IO.die") a) (Ref "U32.lit1")) (nilTag "SNil")) := by
  have mem := List.mem_range.mpr valid
  unfold unpack
  generalize List.range ts.length = js at mem ⊢
  induction js with
  | nil => simp at mem
  | cons k ks ih =>
    unfold arms at *
    simp only [List.foldr_cons, walk, cons, Quan.live, ite_true] at *
    by_cases eq : tag j = tag k
    · have ne : tag i ≠ tag k := fun e => different (e.trans eq.symm)
      simp only [eq, ne, beq_iff_eq, ite_false, ite_true]
      exact congrArg (fun t => Outcome.reaches (App Q1 (App Q1 (App Q0 (Ref "IO.die") t) (Ref "U32.lit1")) (nilTag "SNil"))) (closed (Env.sub [Tup Q1 x (Lab "()")]))
    · have ne : j ≠ k := fun e => eq (congrArg tag e)
      simp only [eq, ite_false]
      exact ih ((List.mem_cons.mp mem).resolve_left ne)

def Named (t : Term) := ∃ k, (t.unspine []).1 = Ref k

inductive Paired (bk : Book) (ts : Types) (ns : Names) : Term → Term → Prop where
  | var : Paired bk ts ns (Var i) (Var i)
  | ref : Paired bk ts ns (Ref k) (Ref k)
  | lab : Paired bk ts ns (Lab k) (Lab k)
  | enu : Paired bk ts ns (Enu ks) (Enu ks)
  | efq : Paired bk ts ns Efq Efq
  | rfl : Paired bk ts ns Rfl Rfl
  | ann : Paired bk ts ns x x' → Paired bk ts ns y y' → Paired bk ts ns (Ann x y) (Ann x' y')
  | let : Paired bk ts ns x x' → Paired bk ts ns y y' → Paired bk ts ns (Let q x y) (Let q x' y')
  | typ : Paired bk ts ns x x' → Paired bk ts ns (Typ x) (Typ x')
  | min : Paired bk ts ns x x' → Paired bk ts ns y y' → Paired bk ts ns (Term.Min x y) (Term.Min x' y')
  | all : Paired bk ts ns x x' → Paired bk ts ns y y' → Paired bk ts ns (All q x y) (All q x' y')
  | lam : Paired bk ts ns x x' → Paired bk ts ns (Lam q x) (Lam q x')
  | app : Paired bk ts ns x x' → Paired bk ts ns y y' → Paired bk ts ns (App q x y) (App q x' y')
  | sig : Paired bk ts ns x x' → Paired bk ts ns y y' → Paired bk ts ns (Sig q x y) (Sig q x' y')
  | tup : Paired bk ts ns x x' → Paired bk ts ns y y' → Paired bk ts ns (Tup q x y) (Tup q x' y')
  | prj : Paired bk ts ns x x' → Paired bk ts ns (Prj x) (Prj x')
  | mat : Paired bk ts ns x x' → Paired bk ts ns y y' → Paired bk ts ns (Mat k x y) (Mat k x' y')
  | eql : Paired bk ts ns x x' → Paired bk ts ns y y' → Paired bk ts ns z z' → Paired bk ts ns (Eql x y z) (Eql x' y' z')
  | rwt : Paired bk ts ns x x' → Paired bk ts ns y y' → Paired bk ts ns z z' → Paired bk ts ns (Rwt x y z) (Rwt x' y' z')
  | atom : Closed a → Closed b → Named a → Named b → (undoAdapter bk ts b = some a ∨ ∃ k, b = Ref k ∧ (a,k) ∈ ns) → Paired bk ts ns a b

section
variable {bk : Book} {ts : Types} {ns : Names} {a b x y : Term}

theorem Paired.same (t : Term) : Paired bk ts ns t t := by
  induction t <;> constructor! <;> assumption

theorem Paired.rename (h : Paired bk ts ns a b) (r : Ren) : Paired bk ts ns (ren r a) (ren r b) := by
  induction h generalizing r
  case atom p q u v h => rw [closed_ren p, closed_ren q]; exact .atom p q u v h
  all_goals simp only [ren]; constructor! <;> solve_by_elim

theorem liftPair {s t : Subst} (h : ∀ i, Paired bk ts ns (s i) (t i)) :
    ∀ i, Paired bk ts ns (Subst.up s i) (Subst.up t i) := by
  intro i; cases i
  · exact .var
  · exact (h _).rename Nat.succ

theorem Paired.subst (h : Paired bk ts ns a b) {s t : Subst} (p : ∀ i, Paired bk ts ns (s i) (t i)) :
    Paired bk ts ns (sub s a) (sub t b) := by
  induction h generalizing s t
  case atom f g u v h => rw [f s,g t]; exact .atom f g u v h
  case var => exact p _
  all_goals simp only [sub]; constructor! <;> solve_by_elim [liftPair]

theorem Paired.beta (h : Paired bk ts ns a b) (p : Paired bk ts ns x y) :
    Paired bk ts ns (inst a x) (inst b y) := by
  apply h.subst
  intro i; cases i
  · exact p
  · exact .var

private theorem preparedNamed {y : Term}
    (ok : (prepare bk a y).isSome = true) : Named a := by
  unfold prepare at ok
  split at ok <;> try contradiction
  rename_i k x args e
  exact ⟨k,by rw [e]⟩

private theorem adapterNamed (ok : undoAdapter bk ts b = some a) : Named a ∧ Named b := by
  unfold undoAdapter at ok
  simp only [bind, Option.bind, guard, pure] at ok
  split at ok <;> try contradiction
  rename_i k x args h
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  exact ⟨⟨_,rfl⟩,⟨k,by rw [h]⟩⟩

private theorem undoClosed {a b : Term} (ok : undoAdapter bk ts b = some a) : Closed a ∧ Closed b := by
  unfold undoAdapter at ok
  simp only [bind, Option.bind, guard, pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  simp_all [closed_iff]

theorem pairedUndo {out : Book} (ok : restored bk out ts ns = true) (t : Term) :
    Paired bk ts ns (undo bk ts ns t) t := by
  induction t <;> simp only [undo]
  case Ref k =>
    cases p : ns.find? (·.2 == k) with
    | none => exact .ref
    | some pair =>
      have mem := List.mem_of_find?_eq_some p
      have eq : pair.2 = k := by simpa using List.find?_some p
      have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 pair mem
      cases g : out.get pair.2 with
      | none => simp [g] at h
      | some e =>
        simp [g] at h
        exact .atom (ren_closed h.1.1) (fun _ => rfl) (preparedNamed h.2) ⟨k,rfl⟩ (.inr ⟨k,rfl,by rw [← eq]; exact mem⟩)
  case App q f x ih jh =>
    split
    next h => exact .atom (undoClosed h).1 (undoClosed h).2 (adapterNamed h).1 (adapterNamed h).2 (.inl h)
    next => exact .app ih jh
  all_goals constructor! <;> first | assumption | exact .same _

-- Each side can unfold a different number of wrappers before their bodies correspond.
def Together (bk out : Book) (ts : Types) (ns : Names) (a b : Term) :=
  ∃ u v, Pars (visible bk) a u ∧ Pars (visible out) b v ∧ Paired bk ts ns u v

variable {out : Book}

theorem Together.subst (h : Together bk out ts ns a b) {s t : Subst}
    (p : ∀ i, Paired bk ts ns (s i) (t i)) : Together bk out ts ns (sub s a) (sub t b) := by
  obtain ⟨u,v,f,g,e⟩ := h
  exact ⟨_,_,pars_map (sub s) (par_sub · fun _ => par_refl) f,
    pars_map (sub t) (par_sub · fun _ => par_refl) g,e.subst p⟩

theorem Together.beta (h : Together bk out ts ns a b) (p : Together bk out ts ns x y) (q r : Quan) :
    Together bk out ts ns (App q (Lam r a) x) (App q (Lam r b) y) := by
  obtain ⟨u,v,f,g,e⟩ := h
  obtain ⟨i,j,l,m,z⟩ := p
  exact ⟨_,_,pars_trans (pars2 (App q) .app (pars_map (Lam r) (.lam · (.inl rfl)) f) l) (.step (.beta par_refl par_refl) .refl),
    pars_trans (pars2 (App q) .app (pars_map (Lam r) (.lam · (.inl rfl)) g) m) (.step (.beta par_refl par_refl) .refl),e.beta z⟩

theorem Together.letValue (h : Together bk out ts ns a b) (p : Together bk out ts ns x y) (q : Quan) :
    Together bk out ts ns (Let q x a) (Let q y b) := by
  obtain ⟨u,v,f,g,e⟩ := h
  obtain ⟨i,j,l,m,z⟩ := p
  exact ⟨_,_,pars_trans (pars2 (Let q) .lett l f) (.step (.unlet par_refl par_refl) .refl),
    pars_trans (pars2 (Let q) .lett m g) (.step (.unlet par_refl par_refl) .refl),e.beta z⟩

theorem ordinaryBody (ok : restored bk out ts ns = true)
    (d : Def) (mem : d ∈ bk.defs) (ordinary : d.k ≠ "DriverPayload" ∧ d.k ≠ "DriverPayload.arms") :
    ∃ e, out.get d.k = some e ∧ d.T = e.T ∧ d.o = e.o ∧ Together bk out ts ns d.v e.v := by
  obtain ⟨e,lookup,t,o,p⟩ := recovered bk out ts ns ok d mem ordinary
  exact ⟨e,lookup,t,o,_,_,.refl,.refl,p.symm ▸ pairedUndo ok e.v⟩

theorem wrapperCall (ok : restored bk out ts ns = true) (typed : bk.WellTyped) (cl : out.Closed)
    (orig : Term) (name : String) (mem : (orig,name) ∈ ns) : Together bk out ts ns orig (Ref name) := by
  obtain ⟨e,lookup,clear,p⟩ := preparedCall bk out ts ns ok typed orig name mem
  exact ⟨_,_,p.reduces typed,.step (.delta (transparent lookup clear) (cl _ _ lookup)) .refl,pairedUndo ok e.v⟩

theorem Together.instantiated (h : Together bk out ts ns a b) (p : Together bk out ts ns x y) :
    Together bk out ts ns (inst a x) (inst b y) := by
  obtain ⟨u,v,f,g,e⟩ := h
  obtain ⟨i,j,l,m,z⟩ := p
  exact ⟨_,_,pars2 inst par_inst f l,pars2 inst par_inst g m,e.beta z⟩

def resumeValue (act result body : Term) := App Q1 (App Q0 act result) (Lam Q1 body)

private theorem resumeDecoder (ok : agrees bk out ts = true) {act ty : Term} (result body : Term)
    (v : Value out y) (run : Nonempty (Evaluation.Evaluates out act (App Q1 (App Q0 (Ref "IO.pure") ty) y))) :
    Nonempty (Evaluation.Evaluates out (resumeValue act result body) (inst body y)) := by
  have bodyOk : (out.get "IO.pure").map Def.v = some pureBody :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have call : Eval out (resumeValue (App Q1 (App Q0 (Ref "IO.pure") ty) y) result body) (App Q1 (Lam Q1 body) y) := by
    exact Protocol.reduce (args := [(Q0,ty),(Q1,y),(Q0,result),(Q1,Lam Q1 body)]) bodyOk
      (.cons (by simp [Quan.live]) (.cons (fun _ => v) (.cons (by simp [Quan.live]) (.cons (fun _ => .lam) .nil)))) rfl
  have lift {t : Term} (h : Reached out act t) : Reached out (resumeValue act result body) (resumeValue t result body) := by
    induction h with
    | initial => exact .initial
    | next _ step ih => exact .next ih (.app_f (.app_f step))
  exact Evaluation.evaluates_iff.mpr (.next (.next (lift (Evaluation.evaluates_iff.mp run)) call)
    (.beta rfl (fun _ => v) (by intro h; cases h)))

theorem checkedContinuation (ok : agrees bk out ts = true)
    (s r : Site) (sent : s ∈ usesOf out) (received : r ∈ usesOf out)
    (send : (s.target == "io.mail__send" || s.target == "io.mail__try__send") = true)
    (recv : (r.target == "io.mail__send" || r.target == "io.mail__try__send") = false)
    (compatible : sameType bk s.payload r.payload = true)
    (result : Term) (body : Together bk out ts ns a b) (payload : Together bk out ts ns x y) (cy : Closed y) (vy : Value out y) :
    ∃ encoder decoder,
      [(Q0,s.payload),(Q1,encoder)] <+: s.args ∧ [(Q0,r.payload),(Q1,decoder)] <+: r.args ∧
      Nonempty (Evaluation.Evaluates out (resumeValue (App Q1 decoder (App Q1 encoder y)) result b) (inst b y)) ∧
      Together bk out ts ns (inst a x) (inst b y) := by
  obtain ⟨enc,dec,h,g,_,run⟩ := checkedTransfer bk out ts ok s r sent received send recv compatible y
  exact ⟨enc,dec,h,g,resumeDecoder ok result b vy (run cy vy),body.instantiated payload⟩

theorem checkedBodies (user : Book) (input : bk.check = .ok ()) (ok : specialize bk user = .ok out) :
    out = bk ∨ ∃ ts ns, agrees bk out ts = true ∧
      (∀ k d, bk.get k = some d → k ≠ "DriverPayload" → k ≠ "DriverPayload.arms" →
        ∃ e, out.get k = some e ∧ d.T = e.T ∧ d.o = e.o ∧ Together bk out ts ns d.v e.v) ∧
      (∀ orig name, (orig,name) ∈ ns → Together bk out ts ns orig (Ref name)) := by
  obtain unchanged | ⟨ts,ns,_,agree,restore,checked⟩ := specializationChecked bk user out ok
  · exact .inl unchanged
  have typed := (book_check bk input).1
  refine .inr ⟨ts,ns,agree,?_,wrapperCall restore typed (book_check out checked).2.1⟩
  intro k d lookup ordinary other
  rw [get_find] at lookup
  have name : d.k = k := by simpa using List.find?_some lookup
  subst k
  exact ordinaryBody restore d (List.mem_of_find?_eq_some lookup) ⟨ordinary,other⟩

theorem opaqueStable {k : String} {d : Def} (lookup : bk.get k = some d) (op : d.o = true)
    (p : Pars (visible bk) (Ref k) a) : a = Ref k := by
  refine pars_fix (fun v step => ?_) p
  cases step with
  | ref => rfl
  | delta found _ => rw [hidden lookup op] at found; contradiction

private theorem headArgs (t : Term) (xs : List Arg) : (unspine t xs).1 = (unspine t []).1 := by
  induction t generalizing xs <;> try rfl
  case App q f x ih _ => exact (ih _).trans (ih _).symm

private theorem Paired.takesHead (h : Paired bk ts ns a b) :
    (a.unspine []).1.takes = (b.unspine []).1.takes := by
  induction h <;> try rfl
  case atom left right la lb _ =>
    obtain ⟨_,f⟩ := la
    obtain ⟨_,g⟩ := lb
    rw [f,g]; rfl
  case app ih _ => simp only [unspine]; rw [headArgs,headArgs _ (_ :: _)]; exact ih

private theorem Named.notNode (h : Named a) : a.node = false := by
  obtain ⟨k,e⟩ := h
  cases a <;> try rfl
  case App q f x =>
    cases x <;> try rfl
    simp only [unspine] at e
    rw [headArgs] at e
    simp [node,e,Term.takes]
  all_goals simp [unspine] at e

theorem Paired.nodeEq (h : Paired bk ts ns a b) : a.node = b.node := by
  cases h <;> try rfl
  case atom => exact Eq.trans (Named.notNode (by assumption)) (Named.notNode (by assumption)).symm
  case app f x =>
    cases x <;> try rfl
    case var => exact f.takesHead
    case atom =>
      have notVar (t : Term) (u : Term) (q : Quan) (n : Named t) : (App q u t).node = false := by
        cases t <;> try rfl
        simp [Named,unspine] at n
      exact Eq.trans (notVar _ _ _ (by assumption)) (notVar _ _ _ (by assumption)).symm

theorem Paired.copyable (h : Paired bk ts ns a b) (d : Data a) : Data b := by
  induction h <;> cases d <;> try constructor
  all_goals first | solve_by_elim | simp_all [Named,unspine]

inductive Spines (bk : Book) (ts : Types) (ns : Names) : List Arg → List Arg → Prop where
  | nil : Spines bk ts ns [] []
  | cons {a b : Term} {xs ys : List Arg} {q : Quan} : Paired bk ts ns a b → Spines bk ts ns xs ys →
      Spines bk ts ns ((q,a) :: xs) ((q,b) :: ys)

theorem Paired.spines {xs ys : List Arg} (h : Paired bk ts ns a b) (args : Spines bk ts ns xs ys) :
    Paired bk ts ns (spine a xs) (spine b ys) := by
  induction args generalizing a b with
  | nil => exact h
  | cons p _ ih => exact ih (.app h p)

def EnvPair (bk : Book) (ts : Types) (ns : Names) (e f : Env) := ∀ i, Paired bk ts ns (Env.sub e i) (Env.sub f i)

theorem EnvPair.push {e f : Env} (h : EnvPair bk ts ns e f) (p : Paired bk ts ns a b) :
    EnvPair bk ts ns (a :: e) (b :: f) := by
  intro i; cases i
  · exact p
  · exact h _

def Outcome (bk : Book) (ts : Types) (ns : Names) : Option Term → Option Term → Prop
  | none, none => True
  | some x, some y => Paired bk ts ns x y
  | _, _ => False

theorem pairedWalk {source : Book} {e f : Env} {xs ys : List Arg} {o : Option Term} (w : Walk source a e xs o)
    (h : Paired bk ts ns a b) (env : EnvPair bk ts ns e f) (args : Spines bk ts ns xs ys) (target : Book) :
    ∃ r, Walk target b f ys r ∧ Outcome bk ts ns o r := by
  induction w generalizing b f ys with
  | done leaf => exact ⟨_,.done (h.nodeEq.symm.trans leaf), (h.subst env).spines args⟩
  | need take =>
    cases args
    refine ⟨none,.need ?_,trivial⟩
    have no (t : Term) (named : Named t) : t.takes = false := by
      cases t <;> first | rfl | simp [Named,unspine] at named
    cases h <;> first | rfl | assumption | simp [Term.takes] at take
    case atom =>
      rename_i _ named _ _ _
      have eq := no _ named
      simp_all [Term.takes]
  | lam live copy _ ih =>
    cases args with
    | cons p args =>
      cases h with
      | lam body =>
        obtain ⟨r,t,z⟩ := ih body (env.push p) args
        exact ⟨r,.lam live (fun eq => p.copyable (copy eq)) t,z⟩
      | atom => simp_all [Named,unspine]
  | prj live _ ih =>
    cases args with
    | cons p args =>
      cases h with
      | atom => simp_all [Named,unspine]
      | prj body =>
        cases p with
        | atom => simp_all [Named,unspine]
        | tup l r =>
          obtain ⟨_,t,z⟩ := ih body env (.cons l (.cons r args))
          exact ⟨_,.prj live t,z⟩
  | hit live _ ih =>
    cases args with
    | cons p args =>
      cases h <;> try simp_all [Named,unspine]
      cases p <;> try simp_all [Named,unspine]
      rename_i body _
      obtain ⟨_,t,z⟩ := ih body env args
      exact ⟨_,.hit live t,z⟩
  | miss live ne _ ih =>
    cases args with
    | cons p args =>
      cases h <;> try simp_all [Named,unspine]
      cases p <;> try simp_all [Named,unspine]
      rename_i body
      obtain ⟨_,t,z⟩ := ih body env (.cons .lab args)
      exact ⟨_,.miss live ne t,z⟩
  | app node _ ih =>
    have node' := h.nodeEq.symm.trans node
    cases h with
    | app body v =>
      cases v <;> try simp_all [Named,unspine]
      obtain ⟨_,t,z⟩ := ih body env (.cons (env _) args)
      exact ⟨_,.app node' t,z⟩
    | atom => have eq := Named.notNode (a := App ..) (by assumption); simp_all

def Executes (out : Book) (call : Term) : Option Term → Prop
  | none => Value out call
  | some t => Eval out call t

def Dispatch (bk out : Book) (ts : Types) (ns : Names) (body : Term) (name : String) :=
  ∀ xs ys r, Spines bk ts ns xs ys → Values out ys → Walk bk body [] xs r →
    ∃ z, Executes out (spine (Ref name) ys) z ∧ Outcome bk ts ns r z

private theorem dispatch {name : String} {e : Def} (lookup : out.get name = some e)
    (paired : Paired bk ts ns a e.v) : Dispatch bk out ts ns a name := by
  intro xs ys r args vals walk
  obtain ⟨z,w,h⟩ := pairedWalk walk paired (f := []) (fun _ => .var) args out
  cases z with
  | none => exact ⟨none,Value.call lookup vals w,h⟩
  | some t => exact ⟨some t,Eval.call lookup vals w,h⟩

theorem checkedCalls (user : Book) (input : bk.check = .ok ()) (ok : specialize bk user = .ok out) :
    out = bk ∨ ∃ ts ns, agrees bk out ts = true ∧
      (∀ k d, bk.get k = some d → d.o = false → k ≠ "DriverPayload" → k ≠ "DriverPayload.arms" →
        ∃ e, out.get k = some e ∧ e.o = false ∧ Paired bk ts ns d.v e.v ∧ Dispatch bk out ts ns d.v k) ∧
      (∀ orig name, (orig,name) ∈ ns → ∃ body, Pars (visible bk) orig body ∧ Dispatch bk out ts ns body name) := by
  obtain unchanged | ⟨ts,ns,_,agree,restore,_⟩ := specializationChecked bk user out ok
  · exact .inl unchanged
  have typed := (book_check bk input).1
  refine .inr ⟨ts,ns,agree,?_,?_⟩
  · intro k d lookup clear ordinary other
    have found := lookup
    rw [get_find] at found
    have name : d.k = k := by simpa using List.find?_some found
    subst k
    obtain ⟨e,g,_,o,p⟩ := recovered bk out ts ns restore d (List.mem_of_find?_eq_some found) ⟨ordinary,other⟩
    have paired : Paired bk ts ns d.v e.v := p.symm ▸ pairedUndo restore e.v
    exact ⟨e,g,o.symm.trans clear,paired,dispatch g paired⟩
  · intro orig name mem
    obtain ⟨e,g,o,p⟩ := preparedCall bk out ts ns restore typed orig name mem
    exact ⟨_,p.reduces typed,dispatch g (pairedUndo restore e.v)⟩

def Replaced (bk : Book) (ts : Types) (ns : Names) (a b : Term) :=
  undoAdapter bk ts b = some a ∨ ∃ k, b = Ref k ∧ (a,k) ∈ ns

inductive Head (bk : Book) (ts : Types) (ns : Names) : Term → Term → Prop where
  | ordinary (k : String) : Head bk ts ns (Ref k) (Ref k)
  | replaced {a b : Term} : Replaced bk ts ns a b → Head bk ts ns a b

theorem Paired.decompose (h : Paired bk ts ns a b) (named : Named a) :
    ∃ u v xs ys, Head bk ts ns u v ∧ Spines bk ts ns xs ys ∧ a = spine u xs ∧ b = spine v ys := by
  induction h <;> try simp [Named,unspine] at named
  case ref k => exact ⟨_,_,[],[],.ordinary k,.nil,Eq.refl _,Eq.refl _⟩
  case atom rep => exact ⟨_,_,[],[],.replaced rep,.nil,Eq.refl _,Eq.refl _⟩
  case app _ _ l r0 q f x ih _ =>
    rw [headArgs] at named
    obtain ⟨u,v,xs,ys,k,args,p,r⟩ := ih named
    refine ⟨u,v,xs ++ [(q,l)],ys ++ [(q,r0)],k,?_,?_,?_⟩
    · clear p r k ih
      induction args with
      | nil => exact .cons x .nil
      | cons t _ j => exact .cons t j
    · rw [spine_snoc,p]
    · rw [spine_snoc,r]

def Ordinary (bk : Book) (ts : Types) (ns : Names) (k : String) :=
  ∀ u v, Replaced bk ts ns u v → (unspine u []).1 ≠ Ref k

def untouched (ns : Names) (k : String) : Bool :=
  !(operations.any (·.1 == k) || ns.any fun pair => (pair.1.unspine []).1 == Ref k)

theorem ordinary {k : String} (ok : untouched ns k = true) : Ordinary bk ts ns k := by
  simp [untouched] at ok
  intro u v rep eq
  obtain adapter | ⟨name,_,mem⟩ := rep
  · unfold undoAdapter at adapter
    simp only [bind, Option.bind, guard, pure] at adapter
    split at adapter <;> try contradiction
    split at adapter <;> try contradiction
    rename_i name dst found
    split at adapter <;> try contradiction
    split at adapter <;> try contradiction
    cases adapter
    have key : name = k := Ref.inj eq
    exact ok.1 name dst (List.mem_of_find?_eq_some found) key
  · exact ok.2 u name mem eq

theorem Paired.arguments {k : String} {xs : List Arg} (paired : Paired bk ts ns (spine (Ref k) xs) b)
    (plain : Ordinary bk ts ns k) : ∃ ys, b = spine (Ref k) ys ∧ Spines bk ts ns xs ys := by
  have root := spine_head (t := spine (Ref k) xs) (k := k) (xs := xs) (Eq.refl _)
  obtain ⟨u,v,ps,ys,head,args,p,e⟩ := paired.decompose ⟨k,congrArg Prod.fst root⟩
  rw [p,unspine_spine] at root
  cases head with
  | ordinary j =>
    simp only [unspine,Prod.mk.injEq,Ref.injEq] at root
    obtain ⟨rfl,rfl⟩ := root
    exact ⟨ys,e,args⟩
  | replaced rep => exact False.elim (plain u v rep ((headArgs u ps).symm.trans (congrArg Prod.fst root)))

def localBook (bk : Book) (ns : Names) := restrict (visible bk) fun k =>
  untouched ns k && k != "DriverPayload" && k != "DriverPayload.arms"

theorem localLookup {k : String} {d : Def} (found : (localBook bk ns).get k = some d) :
    bk.get k = some d ∧ d.o = false ∧ k ≠ "DriverPayload" ∧ k ≠ "DriverPayload.arms" ∧ untouched ns k = true := by
  unfold localBook at found
  rw [restrictedGet,visibleGet] at found
  split at found <;> try contradiction
  rename_i h
  simp at h
  cases g : bk.get k with
  | none => simp [g] at found
  | some e =>
    cases p : e.o <;> simp [g,p,Option.filter] at found
    subst e
    exact ⟨rfl,p,h.1.2,h.2,h.1.1⟩

private theorem locked {k : String} (e : (unspine a []).1 = Ref k) (v : Value (localBook bk ns) a) :
    untouched ns k = true := by
  cases v <;> try simp [unspine] at e
  case call found _ _ =>
    simp [unspine_spine,unspine] at e
    subst k
    exact (localLookup found).2.2.2.2

private theorem running {k : String} (e : (unspine a []).1 = Ref k) (step : Eval (localBook bk ns) a b) :
    untouched ns k = true := by
  induction step <;> try simp [unspine,headArgs] at e
  case call found _ _ =>
    simp [unspine_spine,unspine] at e
    subst k
    exact (localLookup found).2.2.2.2
  case app_f ih => exact ih e
  case app_x v _ _ _ => exact locked e v

section
variable (ok : restored bk out ts ns = true)
include ok

theorem localBody {k : String} {d : Def} (found : (localBook bk ns).get k = some d) :
    ∃ e, (visible out).get k = some e ∧ Paired bk ts ns d.v e.v := by
  obtain ⟨lookup,clear,h,g,_⟩ := localLookup found
  rw [get_find] at lookup
  have key : d.k = k := by simpa using List.find?_some lookup
  subst k
  obtain ⟨e,p,_,o,r⟩ := recovered bk out ts ns ok d (List.mem_of_find?_eq_some lookup) ⟨h,g⟩
  exact ⟨e,transparent p (o.symm.trans clear),r.symm ▸ pairedUndo ok e.v⟩

theorem localValue (v : Value (localBook bk ns) a) (h : Paired bk ts ns a b) : Value (visible out) b := by
  induction v using Value.rec (motive_2 := fun xs _ => ∀ ys, Spines bk ts ns xs ys → Values (visible out) ys) generalizing b
  case nil args => cases args; exact .nil
  case cons ih it ys args =>
    cases args with
    | cons x xs => exact .cons (fun live => ih live x) (it _ xs)
  case call found _ walk ih =>
    obtain ⟨ys,rfl,args⟩ := h.arguments (ordinary (localLookup found).2.2.2.2)
    obtain ⟨d,p,pair⟩ := localBody ok found
    obtain ⟨z,w,hz⟩ := pairedWalk walk pair (f := []) (fun _ => .var) args (visible out)
    cases z with
    | none => exact .call p (ih _ args) w
    | some => contradiction
  all_goals cases h <;> first | solve | constructor; all_goals solve_by_elim | simp_all [Named,unspine]

theorem localValues {xs ys : List Arg} (v : Values (localBook bk ns) xs) (h : Spines bk ts ns xs ys) : Values (visible out) ys := by
  induction h with
  | nil => exact .nil
  | cons p _ ih => cases v with | cons x xs => exact .cons (fun l => localValue ok (x l) p) (ih xs)

omit ok in
private theorem notReplaced (step : Eval (localBook bk ns) a x) (named : Named a) : ¬Replaced bk ts ns a b := by
  obtain ⟨k,e⟩ := named
  exact fun rep => ordinary (running e step) a b rep e

theorem localEval (step : Eval (localBook bk ns) a x) (h : Paired bk ts ns a b) :
    ∃ y, Eval (visible out) b y ∧ Paired bk ts ns x y := by
  have no := notReplaced (ts := ts) (b := b) step
  induction step generalizing b with
  | call found vals walk =>
    obtain ⟨ys,rfl,args⟩ := h.arguments (ordinary (localLookup found).2.2.2.2)
    obtain ⟨d,p,pair⟩ := localBody ok found
    obtain ⟨z,w,hz⟩ := pairedWalk walk pair (f := []) (fun _ => .var) args (visible out)
    cases z with
    | none => contradiction
    | some t => exact ⟨t,.call p (localValues ok vals args) w,hz⟩
  | app_f s ih =>
    cases h with
    | atom => exact False.elim (no (by assumption) (by assumption))
    | app f v =>
      obtain ⟨y,g,p⟩ := ih f (notReplaced s)
      exact ⟨_,.app_f g,.app p v⟩
  | app_x vf live s ih =>
    cases h with
    | atom => exact False.elim (no (by assumption) (by assumption))
    | app f v =>
      obtain ⟨y,g,p⟩ := ih v (notReplaced s)
      exact ⟨_,.app_x (localValue ok vf f) live g,.app f p⟩
  | beta live v copy =>
    cases h with
    | atom => exact False.elim (no (by assumption) (by assumption))
    | app f arg =>
      cases f with
      | atom => simp_all [Named,unspine]
      | lam body => exact ⟨_,.beta live (fun l => localValue ok (v l) arg) (fun q => arg.copyable (copy q)),body.beta arg⟩
  | split live v =>
    cases h with
    | atom => exact False.elim (no (by assumption) (by assumption))
    | app f arg =>
      have vv := localValue ok v arg
      cases f with
      | atom => simp_all [Named,unspine]
      | prj g => cases arg with
        | atom => simp_all [Named,unspine]
        | tup l r => exact ⟨_,.split live vv,.app (.app g l) r⟩
  | hit live =>
    cases h with
    | atom => exact False.elim (no (by assumption) (by assumption))
    | app f arg =>
      cases f with
      | atom => simp_all [Named,unspine]
      | mat yes _ => cases arg with
        | atom => simp_all [Named,unspine]
        | lab => exact ⟨_,.hit live,yes⟩
  | miss live ne =>
    cases h with
    | atom => exact False.elim (no (by assumption) (by assumption))
    | app f arg =>
      cases f with
      | atom => simp_all [Named,unspine]
      | mat _ rest => cases arg with
        | atom => simp_all [Named,unspine]
        | lab => exact ⟨_,.miss live ne,.app rest .lab⟩
  | ann => cases h with
    | atom => simp_all [Named,unspine]
    | ann p _ => exact ⟨_,.ann,p⟩
  | lett l s ih => cases h with
    | atom => simp_all [Named,unspine]
    | «let» p body =>
      obtain ⟨_,g,z⟩ := ih p (notReplaced s)
      exact ⟨_,.lett l g,.let z body⟩
  | unlet v copy => cases h with
    | atom => simp_all [Named,unspine]
    | «let» p body => exact ⟨_,.unlet (fun l => localValue ok (v l) p) (fun q => p.copyable (copy q)),body.beta p⟩
  | tup_a l s ih => cases h with
    | atom => simp_all [Named,unspine]
    | tup p q =>
      obtain ⟨_,g,z⟩ := ih p (notReplaced s)
      exact ⟨_,.tup_a l g,.tup z q⟩
  | tup_b v s ih => cases h with
    | atom => simp_all [Named,unspine]
    | tup p q =>
      obtain ⟨_,g,z⟩ := ih q (notReplaced s)
      exact ⟨_,.tup_b (fun l => localValue ok (v l) p) g,.tup p z⟩
  | rwt s ih => cases h with
    | atom => simp_all [Named,unspine]
    | rwt p q r =>
      obtain ⟨_,g,z⟩ := ih p (notReplaced s)
      exact ⟨_,.rwt g,.rwt z q r⟩
  | cast => cases h with
    | atom => simp_all [Named,unspine]
    | rwt p _ r => cases p <;> first | exact ⟨_,.cast,r⟩ | simp_all [Named,unspine]
  | min_a s ih => cases h with
    | atom => simp_all [Named,unspine]
    | min p q =>
      obtain ⟨_,g,z⟩ := ih p (notReplaced s)
      exact ⟨_,.min_a g,.min z q⟩
  | min_b v s ih => cases h with
    | atom => simp_all [Named,unspine]
    | min p q =>
      obtain ⟨_,g,z⟩ := ih q (notReplaced s)
      exact ⟨_,.min_b (localValue ok v p) g,.min p z⟩
  | meet x y => cases h with
    | atom => simp_all [Named,unspine]
    | min p q => cases p <;> cases q <;> first | exact ⟨_,.meet x y,.same _⟩ | simp_all [Named,unspine]

theorem localRun (run : Nonempty (Evaluation.Evaluates (localBook bk ns) a x)) (h : Paired bk ts ns a b) :
    ∃ y, Nonempty (Evaluation.Evaluates (visible out) b y) ∧ Paired bk ts ns x y := by
  have steps := Evaluation.evaluates_iff.mp run
  clear run
  induction steps with
  | initial => exact ⟨_,⟨.done⟩,h⟩
  | next _ s ih =>
    obtain ⟨t,path,p⟩ := ih
    obtain ⟨y,step,related⟩ := localEval ok s p
    exact ⟨y,Evaluation.evaluates_iff.mpr (.next (Evaluation.evaluates_iff.mp path) step),related⟩
end

theorem checkedRun (user : Book) (ok : specialize bk user = .ok out) :
    out = bk ∨ ∃ ts ns, agrees bk out ts = true ∧
      ∀ a b x, Paired bk ts ns a b → Nonempty (Evaluation.Evaluates (localBook bk ns) a x) →
        ∃ y, Nonempty (Evaluation.Evaluates (visible out) b y) ∧ Paired bk ts ns x y ∧
          (Value (localBook bk ns) x → Value (visible out) y) ∧ (∀ k, x = Lab k → y = Lab k) := by
  obtain unchanged | ⟨ts,ns,_,agree,restore,_⟩ := specializationChecked bk user out ok
  · exact .inl unchanged
  refine .inr ⟨ts,ns,agree,?_⟩
  intro a b x h run
  obtain ⟨y,e,p⟩ := localRun restore run h
  refine ⟨y,e,p,fun v => localValue restore v p,?_⟩
  intro k eq
  subst x
  cases p <;> first | rfl | simp_all [Named,unspine]

inductive Literal : Term → Prop where
  | lab : Literal (Lab k)
  | tup {l r : Term} : Literal l → Literal r → Literal (Tup q l r)

theorem Paired.literal (p : Paired bk ts ns a b) (h : Literal a) : b = a := by
  induction p <;> cases h <;> first | rfl | solve | simp_all [Named,unspine] | solve | congr 1 <;> solve_by_elim

theorem wordLiteral (bits : List Bool) : Literal (wordOf bits) := by
  induction bits with
  | nil => exact .tup .lab .lab
  | cons _ _ ih => exact .tup .lab (.tup (.tup .lab .lab) (.tup ih .lab))

theorem numberLiteral (n : Nat) : Literal (u32Term n) := .tup .lab (.tup (wordLiteral _) .lab)

theorem bytesLiteral (xs : List Nat) : Literal (Responses.listTerm xs) := by
  induction xs with
  | nil => exact .tup .lab .lab
  | cons n _ ih => exact .tup .lab (.tup (numberLiteral n) (.tup ih .lab))

def Physical (q : Query) := Literal q.job ∧ Literal q.a ∧ Literal q.b ∧ Literal q.c ∧ Literal q.d ∧ Literal q.data

private theorem fieldPair (p : Paired bk ts ns (Tup Q1 a x) b) (h : Literal a) :
    ∃ y, b = Tup Q1 a y ∧ Paired bk ts ns x y := by
  cases p with
  | atom => simp_all [Named,unspine]
  | tup l r => exact ⟨_,by rw [l.literal h],r⟩

theorem packetPair {q : Query} {k : Term} (fields : Physical q) (live : Value (localBook bk ns) (q.packet k))
    (p : Paired bk ts ns (q.packet k) b) : ∃ j, b = q.packet j ∧ Paired bk ts ns k j := by
  obtain ⟨_,rfl,p1⟩ := fieldPair p .lab
  obtain ⟨_,rfl,p2⟩ := fieldPair p1 fields.1
  obtain ⟨_,rfl,p3⟩ := fieldPair p2 fields.2.1
  obtain ⟨_,rfl,p4⟩ := fieldPair p3 fields.2.2.1
  obtain ⟨_,rfl,p5⟩ := fieldPair p4 fields.2.2.2.1
  obtain ⟨_,rfl,p6⟩ := fieldPair p5 fields.2.2.2.2.1
  obtain ⟨_,rfl,p7⟩ := fieldPair p6 fields.2.2.2.2.2
  have v : Value (localBook bk ns) (answer k) := by
    iterate 7 replace live := (value_tup live).2
    exact (value_tup live).1 rfl
  have keep := locked (k := "io.answer") (by rfl) v
  cases p7 with
  | atom => simp_all [Named,unspine]
  | tup f z =>
    obtain ⟨ys,e,args⟩ := Paired.arguments (xs := [(Q1,k)]) f (ordinary keep)
    cases args with
    | cons p rest =>
      cases rest
      exact ⟨_,by rw [e,z.literal .lab]; rfl,p⟩

theorem physicalWords (job a b c d : Nat) (xs : List Nat) :
    Physical ⟨u32Term job,u32Term a,u32Term b,u32Term c,u32Term d,Responses.listTerm xs⟩ :=
  ⟨numberLiteral _,numberLiteral _,numberLiteral _,numberLiteral _,numberLiteral _,bytesLiteral _⟩

theorem localDriver (ok : restored bk out ts ns = true) {es : List (Query × Protocol.Result)}
    (run : Driver (localBook bk ns) a es x) (h : Paired bk ts ns a b) (fields : ∀ e ∈ es, Physical e.1) :
    ∃ y, Driver (visible out) b es y ∧ Paired bk ts ns x y := by
  induction run generalizing b with
  | stop path =>
    obtain ⟨y,e,p⟩ := localRun ok (Evaluation.evaluates_iff.mpr path) h
    exact ⟨y,.stop (Evaluation.evaluates_iff.mp e),p⟩
  | ask path live _ ih =>
    obtain ⟨y,e,p⟩ := localRun ok (Evaluation.evaluates_iff.mpr path) h
    have value := localValue ok live p
    obtain ⟨j,rfl,cb⟩ := packetPair (fields _ (List.mem_cons_self ..)) live p
    obtain ⟨z,d,g⟩ := ih (.app (.app .ref cb) (.same _)) (fun ev mem => fields ev (List.mem_cons_of_mem _ mem))
    exact ⟨z,.ask (Evaluation.evaluates_iff.mp e) value d,g⟩

theorem checkedTrace (user : Book) (ok : specialize bk user = .ok out) :
    out = bk ∨ ∃ ts ns, agrees bk out ts = true ∧
      ∀ t es v, Driver (localBook bk ns) t es v → (∀ e ∈ es, Physical e.1) → Literal v → Driver (visible out) t es v := by
  obtain unchanged | ⟨ts,ns,_,agree,restore,_⟩ := specializationChecked bk user out ok
  · exact .inl unchanged
  refine .inr ⟨ts,ns,agree,?_⟩
  intro t es v run fields lit
  obtain ⟨y,e,p⟩ := localDriver restore run (.same t) fields
  exact p.literal lit ▸ e



theorem Paired.dataBack (h : Paired bk ts ns a b) (d : Data b) : Data a := by
  induction h <;> cases d <;> try constructor
  all_goals first | solve_by_elim | simp_all [Named,unspine]

theorem backWalk {source : Book} {e f : Env} {xs ys : List Arg} {o : Option Term} (w : Walk source a e xs o)
    (h : Paired bk ts ns b a) (env : EnvPair bk ts ns f e) (args : Spines bk ts ns ys xs) (target : Book) :
    ∃ r, Walk target b f ys r ∧ Outcome bk ts ns r o := by
  induction w generalizing b f ys with
  | done leaf => exact ⟨_,.done (h.nodeEq.trans leaf), (h.subst env).spines args⟩
  | need take =>
    cases args
    refine ⟨none,.need ?_,trivial⟩
    have no (t : Term) (named : Named t) : t.takes = false := by
      cases t <;> first | rfl | simp [Named,unspine] at named
    cases h <;> first | rfl | assumption | simp [Term.takes] at take
    case atom =>
      rename_i _ _ _ named _
      have eq := no _ named
      simp_all [Term.takes]
  | lam live copy _ ih =>
    cases args with
    | cons p args =>
      cases h with
      | lam body =>
        obtain ⟨r,t,z⟩ := ih body (env.push p) args
        exact ⟨r,.lam live (fun eq => p.dataBack (copy eq)) t,z⟩
      | atom => simp_all [Named,unspine]
  | prj live _ ih =>
    cases args with
    | cons p args =>
      cases h with
      | atom => simp_all [Named,unspine]
      | prj body =>
        cases p with
        | atom => simp_all [Named,unspine]
        | tup l r =>
          obtain ⟨_,t,z⟩ := ih body env (.cons l (.cons r args))
          exact ⟨_,.prj live t,z⟩
  | hit live _ ih =>
    cases args with
    | cons p args =>
      cases h <;> try simp_all [Named,unspine]
      cases p <;> try simp_all [Named,unspine]
      rename_i body _
      obtain ⟨_,t,z⟩ := ih body env args
      exact ⟨_,.hit live t,z⟩
  | miss live ne _ ih =>
    cases args with
    | cons p args =>
      cases h <;> try simp_all [Named,unspine]
      cases p <;> try simp_all [Named,unspine]
      rename_i body
      obtain ⟨_,t,z⟩ := ih body env (.cons .lab args)
      exact ⟨_,.miss live ne t,z⟩
  | app node _ ih =>
    have node' := h.nodeEq.trans node
    cases h with
    | app body v =>
      cases v <;> try simp_all [Named,unspine]
      obtain ⟨_,t,z⟩ := ih body env (.cons (env _) args)
      exact ⟨_,.app node' t,z⟩
    | atom => have eq := Named.notNode (a := App ..) (by assumption); simp_all


theorem moveWalk {source : Book} {t : Term} {e : Env} {xs : List Arg} {o : Option Term}
    (w : Walk source t e xs o) (target : Book) : Walk target t e xs o := by
  induction w with
  | lam l c _ ih => exact .lam l c ih
  | prj l _ ih => exact .prj l ih
  | hit l _ ih => exact .hit l ih
  | miss l ne _ ih => exact .miss l ne ih
  | app n _ ih => exact .app n ih
  | need t => exact .need t
  | done n => exact .done n

theorem liftArgs {xs : List Arg} (vs : Values (visible out) xs) : Values out xs := by
  induction vs using Values.rec (motive_1 := fun a _ => Value out a)
  case call found _ walk ih =>
    rw [visibleGet] at found
    have g := Option.filter_eq_some_iff.mp found
    exact .call g.1 ih (moveWalk walk out)
  all_goals constructor <;> solve_by_elim

theorem wrapperWalk {out : Book} {k : String} {d : Def} {xs : List Arg} {T : Term}
    (check : out.check = .ok ()) (g : out.get k = some d) (values : Values out xs)
    (typed : Typed out [] (spine (Ref k) xs) T) : ∃ o, Walk out d.v [] xs o := by
  obtain ⟨wt,lv⟩ := book_check out check
  obtain ⟨i,hi⟩ := index_of_get g
  exact walk_go wt _ _ _ (lv.2 k i d hi g) (fun j => .inr (.inr ⟨j,rfl⟩)) values
    (by rw [env_nil,sub_var]; exact sr _ _ _ _ _ wt typed (par_spine (.delta g (wt _ _ g).2.2)))

def RelatedReturn (bk : Book) (ts : Types) (ns : Names) : Option Term → Option Term → Prop
  | none, none => True
  | some a, some b => ∃ t, Pars (visible bk) a t ∧ Paired bk ts ns t b
  | some a, none => ∃ t, Pars (visible bk) a t ∧ t.takes = true
  | none, some _ => False

theorem checkedWrappers (user : Book) (input : bk.check = .ok ()) (ok : specialize bk user = .ok out) :
    out = bk ∨ ∃ ts ns, agrees bk out ts = true ∧ ∀ orig name, (orig,name) ∈ ns →
      ∃ k args d, orig.unspine [] = (Ref k,args) ∧ (visible bk).get k = some d ∧
        ∀ xs ys o T, Spines bk ts ns xs ys → Values (localBook bk ns) xs →
          Typed out [] (spine (Ref name) ys) T →
          Walk (visible bk) d.v [] (args ++ xs) o →
          ∃ r, Executes (visible out) (spine (Ref name) ys) r ∧ RelatedReturn bk ts ns o r := by
  obtain unchanged | ⟨ts,ns,_,agree,restore,checked⟩ := specializationChecked bk user out ok
  · exact .inl unchanged
  refine .inr ⟨ts,ns,agree,?_⟩
  intro orig name mem
  obtain ⟨e,g,clear,prepared⟩ := preparedCall bk out ts ns restore (book_check bk input).1 orig name mem
  obtain ⟨k,args,d,v,ty,eq,found,live,instantiated,stable,tree⟩ := prepared
  refine ⟨k,args,d,eq,transparent found live,?_⟩
  intro xs ys o T paired vals typed walk
  obtain ⟨t,path,eqv⟩ := peeled stable walk
  cases eqv _ _ _ instantiated
  have values := localValues restore vals paired
  obtain ⟨r,foundWalk⟩ := wrapperWalk checked g (liftArgs values) typed
  have step := moveWalk foundWalk (visible out)
  obtain ⟨z,w,h⟩ := backWalk step (pairedUndo restore e.v) (f := []) (fun _ => .var) paired (visible bk)
  have p := tree.walk path w
  refine ⟨r,?_,?_⟩
  · cases r with
    | none => exact Value.call (transparent g clear) values step
    | some => exact Eval.call (transparent g clear) values step
  · cases o <;> cases z <;> cases r <;> first | contradiction | trivial | exact p | exact ⟨_,p,h⟩

end

end Channels
