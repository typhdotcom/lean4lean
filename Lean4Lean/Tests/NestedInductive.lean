import Lean4Lean.Environment

/-!
Regression tests for the nested-inductive parameter check added for
leanprover/lean4#14577.

When a nested occurrence `I Ds is` is eliminated, the parametric arguments `Ds` are dropped
from the generated auxiliary type, so they escape the ordinary type checking of the
declaration. The kernel checks them separately at the end; so must we.

Both declarations are built by hand rather than elaborated, so that the environment does
not already contain them and only the kernel path is exercised.
-/

namespace Lean4Lean.Tests.NestedInductive

open Lean

/-- `inductive Tree0 (α : Type) | node : Array (Tree0 α) → Tree0 α` -/
def treeDecl : Declaration :=
  let tree := fun a => mkApp (mkConst `Tree0 []) a
  .inductDecl [] 1
    [{ name := `Tree0
       type := .forallE `α (.sort 1) (.sort 1) .default
       ctors := [{
         name := `Tree0.node
         type := .forallE `α (.sort 1)
           (.forallE `es (mkApp (mkConst ``Array [.zero]) (tree (.bvar 0)))
             (tree (.bvar 1)) .default) .default }] }]
    false

/-- As above, but the dropped parametric argument `Tree0 Bool.true` is ill typed. -/
def badDecl : Declaration :=
  .inductDecl [] 1
    [{ name := `Bad0
       type := .forallE `α (.sort 1) (.sort 1) .default
       ctors := [{
         name := `Bad0.node
         type := .forallE `α (.sort 1)
           (.forallE `es
             (mkApp (mkConst ``Array [.zero])
               (mkApp (mkConst `Bad0 []) (mkConst ``Bool.true)))
             (mkApp (mkConst `Bad0 []) (.bvar 1)) .default) .default }] }]
    false

/-- `inductive LvlTree.{u} | node : List.{max u u} LvlTree.{u} → LvlTree.{u}`, whose nested
occurrence's level is not in normal form: the recursors keep it as written. -/
def lvlDecl : Declaration :=
  let u := Level.param `u
  let tree := mkConst `LvlTree [u]
  .inductDecl [`u] 0
    [{ name := `LvlTree
       type := .sort (.succ u)
       ctors := [{
         name := `LvlTree.node
         type := .forallE `es (mkApp (mkConst ``List [.max u u]) tree) tree .default }] }]
    false

/-- `inductive LetTree | node : (let L := List LetTree; L) → LetTree`: restoring its recursors
gives terms with a `let`, which are checked. -/
def letDecl : Declaration :=
  let tree := mkConst `LetTree []
  .inductDecl [] 0
    [{ name := `LetTree
       type := .sort 1
       ctors := [{
         name := `LetTree.node
         type := .forallE `es (.letE `L (.sort 1) (mkApp (mkConst ``List [.zero]) tree) (.bvar 0)
           false) tree .default }] }]
    false

/-- `inductive MdTree | node : List MdTree → MdTree` with the field's type under metadata, which
the recursors keep. -/
def mdDecl : Declaration :=
  let tree := mkConst `MdTree []
  .inductDecl [] 0
    [{ name := `MdTree
       type := .sort 1
       ctors := [{
         name := `MdTree.node
         type := .forallE `es (.mdata (KVMap.empty.insert `k (.ofBool true))
           (mkApp (mkConst ``List [.zero]) tree)) tree .default }] }]
    false

/-- `LooseFlat (α : Type)` with `mk : ∀ α, #1 → LooseFlat #1`, whose binder's domain and result
are loose bound variables. Lean's kernel opens the parameter, lowering them, and closes it again
without raising them, so they are captured as `α`: it accepts the declaration and stores
`mk : (α : Type) → α → LooseFlat α`, a type it was not given. -/
def looseFlatDecl : Declaration :=
  let tree := fun a => mkApp (mkConst `LooseFlat []) a
  .inductDecl [] 1
    [{ name := `LooseFlat
       type := .forallE `α (.sort 1) (.sort 1) .default
       ctors := [{
         name := `LooseFlat.mk
         type := .forallE `α (.sort 1) (.forallE `y (.bvar 1) (tree (.bvar 1)) .default)
           .default }] }]
    false

/-- The same capture in a nested block: `LooseTree (α : Type)` with
`mk : ∀ α, List (LooseTree α) → #2 → LooseTree α`. -/
def looseDecl : Declaration :=
  let tree := fun a => mkApp (mkConst `LooseTree []) a
  .inductDecl [] 1
    [{ name := `LooseTree
       type := .forallE `α (.sort 1) (.sort 1) .default
       ctors := [{
         name := `LooseTree.mk
         type := .forallE `α (.sort 1)
           (.forallE `xs (mkApp (mkConst ``List [.zero]) (tree (.bvar 0)))
             (.forallE `y (.bvar 2) (tree (.bvar 2)) .default) .default) .default }] }]
    false

/-- `inductive LTree | node : List LTree → LTree`. Its recursor's rule is for its own constructor,
and the auxiliary recursor's rules are for `List`'s constructors, restored from the auxiliary
type's. -/
def listTreeDecl : Declaration :=
  let t := mkConst `LTree []
  .inductDecl [] 0
    [{ name := `LTree
       type := .sort 1
       ctors := [{
         name := `LTree.node
         type := .forallE `es (mkApp (mkConst ``List [.zero]) t) t .default }] }]
    false

/-- An inductive type named `Name.anonymous`, which both kernels accept. A nested occurrence of it
gets the auxiliary name `_nested_1`, outside the `_nested` namespace `checkNoNestedAux` reserves. -/
def anonDecl : Declaration :=
  .inductDecl [] 1
    [{ name := .anonymous
       type := .forallE `α (.sort 1) (.sort 1) .default
       ctors := [{
         name := `Anon.mk
         type := .forallE `α (.sort 1)
           (.forallE `a (.bvar 0) (mkApp (mkConst .anonymous []) (.bvar 1)) .default) .default }] }]
    false

/-- `AnonUse` nests the anonymous type, and `bad` names the auxiliary type the elimination makes for
it, which restoring would turn into `«».{} AnonUse`, a type `bad` was never checked at. -/
def anonUseDecl : Declaration :=
  let use := mkConst `AnonUse []
  .inductDecl [] 0
    [{ name := `AnonUse
       type := .sort 1
       ctors := [
         { name := `AnonUse.mk
           type := .forallE `x (mkApp (mkConst .anonymous []) use) use .default },
         { name := `AnonUse.bad
           type := .forallE `y (mkConst (Name.mkSimple "_nested_1") []) use .default }] }]
    false

run_meta do
  let kenv := (← getEnv).toKernelEnv

  -- A constructor naming an auxiliary type outside the reserved namespace is rejected.
  let .ok kenvA := kenv.addDecl {} anonDecl | throwError "Lean's kernel rejected the anonymous type"
  let .ok lenvA := Lean4Lean.addDecl kenv anonDecl | throwError "lean4lean rejected the anonymous type"
  unless (kenvA.addDecl {} anonUseDecl) matches .ok _ do throwError "Lean's kernel rejected `AnonUse`"
  if let .ok _ := Lean4Lean.addDecl lenvA anonUseDecl then throwError "`AnonUse` was accepted"

  -- A type with loose bound variables is rejected, flat or nested (earlier Lean kernels captured
  -- them; Lean v4.37.0-rc1 also rejects them).
  for (n, d) in [(`LooseFlat, looseFlatDecl), (`LooseTree, looseDecl)] do
    if let .ok _ := kenv.addDecl {} d then throwError "Lean's kernel accepted `{n}`"
    if let .ok _ := Lean4Lean.addDecl kenv d then throwError "`{n}` was accepted"

  -- The restored recursors are Lean's, levels included.
  let .ok kenv' := kenv.addDecl {} lvlDecl | throwError "Lean's kernel rejected `LvlTree`"
  match Lean4Lean.addDecl kenv lvlDecl with
  | .error e => throwError "`LvlTree` was rejected: {← (e.toMessageData {}).toString}"
  | .ok lenv =>
    for n in [`LvlTree.rec, `LvlTree.rec_1, `LvlTree.node] do
      let same := match kenv'.find? n, lenv.find? n with
        | some (.recInfo a), some (.recInfo b) => a == b
        | some (.ctorInfo a), some (.ctorInfo b) => a == b
        | _, _ => false
      unless same do throwError "`{n}` differs from Lean's"
  let .ok kenv' := kenv.addDecl {} letDecl | throwError "Lean's kernel rejected `LetTree`"
  match Lean4Lean.addDecl kenv letDecl with
  | .error e => throwError "`LetTree` was rejected: {← (e.toMessageData {}).toString}"
  | .ok lenv =>
    for n in [`LetTree.rec, `LetTree.rec_1, `LetTree.node] do
      let same := match kenv'.find? n, lenv.find? n with
        | some (.recInfo a), some (.recInfo b) => a == b
        | some (.ctorInfo a), some (.ctorInfo b) => a == b
        | _, _ => false
      unless same do throwError "`{n}` differs from Lean's"
  let .ok kenv' := kenv.addDecl {} mdDecl | throwError "Lean's kernel rejected `MdTree`"
  match Lean4Lean.addDecl kenv mdDecl with
  | .error e => throwError "`MdTree` was rejected: {← (e.toMessageData {}).toString}"
  | .ok lenv =>
    for n in [`MdTree.rec, `MdTree.rec_1, `MdTree.node] do
      let same := match kenv'.find? n, lenv.find? n with
        | some (.recInfo a), some (.recInfo b) => a == b
        | some (.ctorInfo a), some (.ctorInfo b) => a == b
        | _, _ => false
      unless same do throwError "`{n}` differs from Lean's"

  -- Each recursor rule names the constructor it reduces on: the block's own, or the one an
  -- auxiliary constructor stands for.
  let .ok kenv' := kenv.addDecl {} listTreeDecl | throwError "Lean's kernel rejected `LTree`"
  match Lean4Lean.addDecl kenv listTreeDecl with
  | .error e => throwError "`LTree` was rejected: {← (e.toMessageData {}).toString}"
  | .ok lenv =>
    for (n, ctors) in [(`LTree.rec, [`LTree.node]), (`LTree.rec_1, [``List.nil, ``List.cons])] do
      let some (.recInfo a) := kenv'.find? n | throwError "Lean's kernel has no `{n}`"
      let some (.recInfo b) := lenv.find? n | throwError "lean4lean has no `{n}`"
      unless a == b do throwError "`{n}` differs from Lean's"
      unless b.rules.map (·.ctor) == ctors do throwError "`{n}`'s rules are for the wrong constructors"

  -- A well-formed nested inductive must be accepted. Storing `aux2nested` abstracted over
  -- the parameters while checking it against a context of free variables regressed this
  -- into "type checker does not support loose bound variables" (#17).
  match Lean4Lean.addDecl kenv treeDecl with
  | .ok _ => pure ()
  | .error e =>
    throwError "nested inductive was rejected: {← (e.toMessageData {}).toString}"

  -- ... and an ill-typed dropped parameter must still be caught.
  match Lean4Lean.addDecl kenv badDecl with
  | .ok _ => throwError "nested inductive with an ill-typed parameter was accepted"
  | .error _ => pure ()

end Lean4Lean.Tests.NestedInductive
