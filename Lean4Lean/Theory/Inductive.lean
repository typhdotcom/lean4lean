module

public import Lean4Lean.Theory.VDecl
public import Lean4Lean.Theory.Typing.Basic


/-!
# Inductive types

An inductive block adds, in order, its type formers, its constructors, one recursor per type and an
iota rule per constructor, and records itself for each of its types (`VEnv.addBlock`). This
mirrors `Lean4Lean.Environment.addInductive` (`Lean4Lean/Inductive/Add.lean`): the recursor's type
and the right-hand side of each iota rule are built from the same pieces, in the same binder
order, as `AddInductive.run` builds them. Primitive projections, their computation on a
constructor and structure eta are rules of the type theory (`VEnv.IsDefEq.projDF`, `projIota` and
`projEta`), read off the recorded block.

The rules are closed equations over the recursor's binders, the way `VDefEq` states every rule:
`rec ps Ms ms (idx_c) (c ps fs) ≡ m_c fs ihs`, abstracted over `ps Ms ms fs`.

The kernel checks positivity, universe levels and a field's recursive view in separate passes
over the constructor types, so `VInductDecl.WF` states each separately and up to definitional
equality: each is then a consequence of the pass that checks it.

Two of the kernel's inductive reductions need no rule of their own here:
* K-like reduction (`toCtorWhenK`) replaces a proof of a subsingleton by its constructor; proof
  irrelevance makes the two defeq, and then the iota rule applies.
* Unit-like defeq (`isDefEqUnitLike`) relates any two inhabitants of a fieldless non-recursive
  structure; eta makes each defeq to the constructor.

Not covered: nested inductives. A declaration here is a mutual block whose constructors mention
its types only directly; the kernel turns a nested block into such a block plus auxiliary types,
and then restores the nested occurrences, which this spec does not model.
-/

@[expose] public section


namespace Lean4Lean

namespace VExpr

/-- References to a telescope of `n` binders, outermost first, whose innermost binder is
`bvar k`. -/
def bvars (n k : Nat) : List VExpr := (List.range n).reverse.map fun i => .bvar (i + k)

/-- Lift each entry of a telescope past `n` binders inserted beneath it: entry `i` sits under the
`i` entries before it, so the cutoff grows along the telescope. -/
def liftTele (n : Nat) : List VExpr → (k : Nat := 0) → List VExpr
  | [], _ => []
  | A :: As, k => A.liftN n k :: liftTele n As (k + 1)

/-- Move `e` from under the parameters, `k` fields and `l` further binders, to under the
parameters, `a` new binders, all `m` fields, `b` new binders and the same `l` binders. -/
def reseat (e : VExpr) (a k m b l : Nat) : VExpr :=
  (e.liftN (m - k + b) l).liftN a (l + m + b)

/-- Whether `e` mentions one of the constants `ns`. -/
def mentions (ns : List Name) : VExpr → Bool
  | .bvar _ | .sort _ => false
  | .const c _ => ns.contains c
  | .app f a => f.mentions ns || a.mentions ns
  | .lam A b | .forallE A b => A.mentions ns || b.mentions ns
  | .proj s _ e => ns.contains s || e.mentions ns

end VExpr

namespace VEnv
variable (env : VEnv) (U : Nat)

/-- Each entry of a telescope is a type in the context of the entries before it. -/
inductive IsTele : List VExpr → List VExpr → Prop
  | nil : IsTele Γ []
  | cons : env.IsType U Γ A → IsTele (A :: Γ) As → IsTele Γ (A :: As)

/-- Two telescopes agree entry by entry, each in the context of the second's earlier entries. -/
inductive TeleDefEq : List VExpr → List VExpr → List VExpr → Prop
  | nil : TeleDefEq Γ [] []
  | cons : env.IsDefEqU U Γ A B → TeleDefEq (B :: Γ) As Bs → TeleDefEq Γ (A :: As) (B :: Bs)

/-- Add constants one after another. -/
def addConstList (env : VEnv) (cs : List (Name × VConstant)) : Option VEnv :=
  cs.foldlM (fun env (n, ci) => env.addConst n ci) env

/-- Add rules one after another. -/
def addDefEqList (env : VEnv) (dfs : List VDefEq) : VEnv := dfs.foldl addDefEq env

end VEnv

namespace VConstructor
variable (c : VConstructor)

/-- The recursive fields, each with its position among the fields. -/
def recFields : List (Nat × VRecArg) :=
  c.fields.zipIdx.filterMap fun (f, k) => f.recArg.map (k, ·)

/-- Choice-free boolean test for `VExpr.Skips'`. -/
def _root_.Lean4Lean.VExpr.skipsB (n : Nat) : VExpr → Nat → Bool
  | .bvar i, k => !(k ≤ i && i < k + n)
  | .sort _, _ => true
  | .const _ _, _ => true
  | .app f a, k => f.skipsB n k && a.skipsB n k
  | .lam t b, k => t.skipsB n k && b.skipsB n (k + 1)
  | .forallE t b, k => t.skipsB n k && b.skipsB n (k + 1)
  | .proj _ _ e, k => e.skipsB n k

theorem _root_.Lean4Lean.VExpr.skipsB_eq_true (n : Nat) :
    ∀ (e : VExpr) (k : Nat), e.skipsB n k = true ↔ e.Skips' n k
  | .bvar i, k => by
    simp only [VExpr.skipsB, VExpr.Skips', Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not]
    constructor
    · intro h hlt
      rcases h with hnk | hge
      · exact Nat.lt_of_not_le hnk
      · exact False.elim (hge hlt)
    · intro h
      if hlt : i < k + n then exact .inl (Nat.not_le_of_gt (h hlt))
      else exact .inr hlt
  | .sort _, _ => by simp [VExpr.skipsB, VExpr.Skips']
  | .const _ _, _ => by simp [VExpr.skipsB, VExpr.Skips']
  | .app f a, k => by
    simp only [VExpr.skipsB, VExpr.Skips', Bool.and_eq_true,
      VExpr.skipsB_eq_true n f k, VExpr.skipsB_eq_true n a k]
  | .lam t b, k => by
    simp only [VExpr.skipsB, VExpr.Skips', Bool.and_eq_true,
      VExpr.skipsB_eq_true n t k, VExpr.skipsB_eq_true n b (k + 1)]
  | .forallE t b, k => by
    simp only [VExpr.skipsB, VExpr.Skips', Bool.and_eq_true,
      VExpr.skipsB_eq_true n t k, VExpr.skipsB_eq_true n b (k + 1)]
  | .proj _ _ e, k => VExpr.skipsB_eq_true n e k

/-- Choice-free boolean test for `VConstructor.Unused`. -/
def unusedB (k j : Nat) : Bool :=
  (List.range (k + 1)).all fun i =>
    !(j < i) || match List.getOpt c.fields i with
      | none => true
      | some f => f.type.skipsB 1 (i - 1 - j)

/-- The fields before the `k`th that its projection skips: no field from one of them to the `k`th
mentions it (`VConstructor.Unused`). -/
def Skipped (k j : Nat) : Prop := j < k ∧ c.Unused k j

/-- Choice-free boolean test for `VConstructor.Skipped`. -/
def skippedB (k j : Nat) : Bool :=
  decide (j < k) && c.unusedB k j

theorem unusedB_eq_true {k j : Nat} : c.unusedB k j = true ↔ c.Unused k j := by
  simp only [unusedB, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Unused]
  constructor
  · intro h i f hji hik hfi
    have hi := h i (Nat.lt_succ_of_le hik)
    rcases hi with hnj | hsk
    · exact False.elim (hnj hji)
    · rw [hfi] at hsk
      exact VExpr.skips_iff.2 ((VExpr.skipsB_eq_true 1 f.type (i - 1 - j)).1 hsk)
  · intro h i hi
    by_cases hji : j < i
    · right
      cases hfi : List.getOpt c.fields i with
      | none => rfl
      | some f =>
        exact (VExpr.skipsB_eq_true 1 f.type (i - 1 - j)).2
          (VExpr.skips_iff.1 (h i f hji (Nat.le_of_lt_succ hi) hfi))
    · exact .inl hji

theorem skippedB_eq_true {k j : Nat} : c.skippedB k j = true ↔ c.Skipped k j := by
  simp only [skippedB, Skipped, Bool.and_eq_true, decide_eq_true_eq, unusedB_eq_true]

/-- The lift from the parameters and the fields before the `i`th that are not `P`, to the
parameters and all the fields before the `i`th. -/
def keptLiftBy (P : Nat → Bool) : Nat → Lift
  | 0 => .refl
  | i + 1 => if P i then .skip (keptLiftBy P i) else .cons (keptLiftBy P i)

/-- A type under the parameters and the fields before the `i`th, with the fields that are `P`
removed. -/
def strippedTypeBy (P : Nat → Bool) (i : Nat) (A : VExpr) : VExpr :=
  A.subst (keptLiftBy P i).inv

/-- The types of the fields before the `k`th that are not `P`, each with the fields before it that
are removed. -/
def keptFieldsBy (P : Nat → Bool) (k : Nat) : List VExpr :=
  ((List.range k).filter fun j => !P j).map fun j =>
    strippedTypeBy P j (((List.getOpt c.fields j).map VField.type).getD default)

/-- The lift from the parameters and the fields before the `i`th that the `k`th projection does not
skip, to the parameters and all the fields before the `i`th. -/
def keptLift (k : Nat) : Nat → Lift := keptLiftBy (c.skippedB k)

/-- A type under the parameters and the fields before the `i`th, with the fields the `k`th
projection skips removed. -/
def strippedType (k i : Nat) (A : VExpr) : VExpr := strippedTypeBy (c.skippedB k) i A

/-- The types of the fields before the `k`th that its projection does not skip, each with the
skipped fields before it removed. -/
def keptFields (k : Nat) : List VExpr := c.keptFieldsBy (c.skippedB k) k

end VConstructor

/-- `T` at levels `ls`, parameters `ps` and indices `idx`: for an auxiliary type, the occurrence it
stands for at those parameters. -/
def VInductiveType.typeApp (T : VInductiveType) (ls : List VLevel) (ps idx : List VExpr) : VExpr :=
  match T.nested with
  | none => .appN (.const T.name ls) (ps ++ idx)
  | some n => .appN (.const n.ind (n.lvls.map (·.inst ls)))
    (n.args.map (fun a => (a.instL ls).subst (VExpr.Subst.dflt.consList ps)) ++ idx)

/-- Constructor `c` of `T` at levels `ls`, parameters `ps` and fields `fs`: for an auxiliary type,
the earlier type's constructor at the occurrence's parameters. -/
def VInductiveType.ctorApp (T : VInductiveType) (c : VConstructor) (ls : List VLevel) (ps fs : List VExpr) :
    VExpr :=
  match T.nested with
  | none => .appN (.const c.name ls) (ps ++ fs)
  | some n => .appN (.const c.name (n.lvls.map (·.inst ls)))
    (n.args.map (fun a => (a.instL ls).subst (VExpr.Subst.dflt.consList ps)) ++ fs)

/-- `T` at levels `ls` and parameters `ps`, before its indices: `typeApp` applies it to them. -/
def VInductiveType.typeHead (T : VInductiveType) (ls : List VLevel) (ps : List VExpr) : VExpr :=
  match T.nested with
  | none => .appN (.const T.name ls) ps
  | some n => .appN (.const n.ind (n.lvls.map (·.inst ls)))
    (n.args.map (fun a => (a.instL ls).subst (VExpr.Subst.dflt.consList ps)))

/-- Constructor `c` of `T` at levels `ls` and parameters `ps`, before its fields: `ctorApp` applies
it to them. -/
def VInductiveType.ctorHead (T : VInductiveType) (c : VConstructor) (ls : List VLevel)
    (ps : List VExpr) : VExpr :=
  match T.nested with
  | none => .appN (.const c.name ls) ps
  | some n => .appN (.const c.name (n.lvls.map (·.inst ls)))
    (n.args.map (fun a => (a.instL ls).subst (VExpr.Subst.dflt.consList ps)))

namespace VInductiveType
variable (T : VInductiveType)

theorem typeApp_eq (ls : List VLevel) (ps idx : List VExpr) :
    T.typeApp ls ps idx = .appN (T.typeHead ls ps) idx := by
  unfold typeApp typeHead; split <;> simp [VExpr.appN_append]

theorem ctorApp_eq (c : VConstructor) (ls : List VLevel) (ps fs : List VExpr) :
    T.ctorApp c ls ps fs = .appN (T.ctorHead c ls ps) fs := by
  unfold ctorApp ctorHead; split <;> simp [VExpr.appN_append]

theorem typeHead_subst (ls : List VLevel) (ps : List VExpr) (σ : VExpr.Subst) :
    (T.typeHead ls ps).subst σ = T.typeHead ls (ps.map (·.subst σ)) := by
  unfold typeHead; split <;>
    simp [VExpr.subst_appN, VExpr.subst, Function.comp_def, VExpr.subst_subst,
      VExpr.Subst.consList_comp, VExpr.Subst.dflt_comp]

theorem ctorHead_subst (c : VConstructor) (ls : List VLevel) (ps : List VExpr) (σ : VExpr.Subst) :
    (T.ctorHead c ls ps).subst σ = T.ctorHead c ls (ps.map (·.subst σ)) := by
  unfold ctorHead; split <;>
    simp [VExpr.subst_appN, VExpr.subst, Function.comp_def, VExpr.subst_subst,
      VExpr.Subst.consList_comp, VExpr.Subst.dflt_comp]

theorem typeApp_subst (ls : List VLevel) (ps idx : List VExpr) (σ : VExpr.Subst) :
    (T.typeApp ls ps idx).subst σ = T.typeApp ls (ps.map (·.subst σ)) (idx.map (·.subst σ)) := by
  simp [typeApp_eq, VExpr.subst_appN, typeHead_subst]

theorem ctorApp_subst (c : VConstructor) (ls : List VLevel) (ps fs : List VExpr) (σ : VExpr.Subst) :
    (T.ctorApp c ls ps fs).subst σ = T.ctorApp c ls (ps.map (·.subst σ)) (fs.map (·.subst σ)) := by
  simp [ctorApp_eq, VExpr.subst_appN, ctorHead_subst]

theorem typeHead_instL (ls ls' : List VLevel) (ps : List VExpr) :
    (T.typeHead ls ps).instL ls' = T.typeHead (ls.map (·.inst ls')) (ps.map (·.instL ls')) := by
  unfold typeHead; split <;>
    simp [VExpr.instL_appN, VExpr.instL, VExpr.instL_subst, VExpr.Subst.consList_instL,
      VExpr.instL_instL, VLevel.inst_inst, Function.comp_def] <;> rfl

theorem ctorHead_instL (c : VConstructor) (ls ls' : List VLevel) (ps : List VExpr) :
    (T.ctorHead c ls ps).instL ls' = T.ctorHead c (ls.map (·.inst ls')) (ps.map (·.instL ls')) := by
  unfold ctorHead; split <;>
    simp [VExpr.instL_appN, VExpr.instL, VExpr.instL_subst, VExpr.Subst.consList_instL,
      VExpr.instL_instL, VLevel.inst_inst, Function.comp_def] <;> rfl

theorem typeApp_instL (ls ls' : List VLevel) (ps idx : List VExpr) :
    (T.typeApp ls ps idx).instL ls' =
      T.typeApp (ls.map (·.inst ls')) (ps.map (·.instL ls')) (idx.map (·.instL ls')) := by
  simp [typeApp_eq, VExpr.instL_appN, typeHead_instL]

theorem ctorApp_instL (c : VConstructor) (ls ls' : List VLevel) (ps fs : List VExpr) :
    (T.ctorApp c ls ps fs).instL ls' =
      T.ctorApp c (ls.map (·.inst ls')) (ps.map (·.instL ls')) (fs.map (·.instL ls')) := by
  simp [ctorApp_eq, VExpr.instL_appN, ctorHead_instL]

theorem typeApp_of_none {T : VInductiveType} (h : T.nested = none) (ls ps idx) :
    T.typeApp ls ps idx = .appN (.const T.name ls) (ps ++ idx) := by
  simp [typeApp, h]

theorem ctorApp_of_none {T : VInductiveType} (h : T.nested = none) (c ls ps fs) :
    T.ctorApp c ls ps fs = .appN (.const c.name ls) (ps ++ fs) := by
  simp [ctorApp, h]

theorem typeHead_of_none {T : VInductiveType} (h : T.nested = none) (ls ps) :
    T.typeHead ls ps = .appN (.const T.name ls) ps := by
  simp [typeHead, h]

theorem ctorHead_of_none {T : VInductiveType} (h : T.nested = none) (c ls ps) :
    T.ctorHead c ls ps = .appN (.const c.name ls) ps := by
  simp [ctorHead, h]

end VInductiveType

namespace VInductDecl
open VExpr (bvars liftTele)
variable (d : VInductDecl)

/-- The names of the block's types. -/
def names : List Name := d.types.map (·.name)

/-- The block's constructors in order, each with the position of its type. -/
def ctors : List (Nat × VConstructor) :=
  (d.types.zipIdx.map fun (T, j) => T.ctors.map (j, ·)).flatten

/-- The block's types followed by its auxiliary types: what the recursors range over. -/
def allTypes : List VInductiveType := d.types ++ d.aux

/-- The constructors of the block's types and of its auxiliary types, in order, each with the
position of its type among `allTypes`. -/
def allCtors : List (Nat × VConstructor) :=
  (d.allTypes.zipIdx.map fun (T, j) => T.ctors.map (j, ·)).flatten

/-- Choice-free `Lean.Name.appendIndexAfter` (avoids `_sparseCasesOn` in `Init.Meta.Defs`). -/
def appendIndexAfter' (n : Name) (idx : Nat) : Name :=
  n.modifyBase fun x =>
    match x with
    | .str p s => p.mkStr (String.Internal.append (String.Internal.append s "_") (toString idx))
    | .anonymous => Lean.Name.mkStr .anonymous (String.Internal.append "_" (toString idx))
    | .num p k => Lean.Name.mkStr (.num p k) (String.Internal.append "_" (toString idx))

/-- The name of the `j`th recursor: for an auxiliary type, the first type's recursor's with an
index appended, as the kernel names it. -/
def recName (j : Nat) : Name :=
  if h : j < d.types.length then Lean.mkRecName d.types[j].name
  else appendIndexAfter' (Lean.mkRecName (((List.getOpt d.types 0).map (·.name)).getD .anonymous))
    (j - d.types.length + 1)

/-- The recursor eliminates into every sort, not only `Prop`. -/
def LargeElim : Prop := d.largeElim

instance : Decidable d.LargeElim := inferInstanceAs (Decidable (d.largeElim = true))

/-- When the recursor may eliminate into every sort: when the block cannot be a proposition, and
otherwise only for a single type with at most one constructor and no auxiliary types, every field
of which is a proof or appears among the indices of the constructor's result, so that it is
determined by the type being eliminated. The kernel's `isLargeEliminator` tests this
syntactically, so it can answer no where this holds; eliminating only into `Prop` is always
sound. -/
def LargeElimOK : Prop :=
  d.level.IsNeverZero ∨
  ∃ T, d.types = [T] ∧ d.aux = [] ∧ (T.ctors = [] ∨ ∃ c, T.ctors = [c] ∧
    ∀ k (f : VField), List.getOpt c.fields k = some f → ¬f.level ≈ .zero →
      .bvar (c.fields.length - 1 - k) ∈ c.indices)

/-- The kernel's `isKTarget`: a single type in `Prop` with one constructor and no fields. The
kernel reduces its recursor on any major premise whose indices match the constructor's; here that
follows from proof irrelevance and the iota rule, so it adds no rule. -/
def IsKTarget : Prop :=
  d.level ≈ .zero ∧ ∃ T c, d.types = [T] ∧ d.aux = [] ∧ T.ctors = [c] ∧ c.fields = []

def recUVars : Nat := if d.LargeElim then d.uvars + 1 else d.uvars

/-- The block's level parameters as the recursor sees them: after the motive's, when it has one. -/
def recLevels : List VLevel :=
  if d.LargeElim then (List.range d.uvars).map (.param <| · + 1) else VLevel.params d.uvars

def motiveLevel : VLevel := if d.LargeElim then .param 0 else .zero

/-! The recursor is built for block levels `ls` and motive sort `v`. -/
section
variable (ls : List VLevel) (v : VLevel)

/-- The `j`th motive's type, under the parameters and the motives before it. -/
def motiveType (j : Nat) (T : VInductiveType) : VExpr :=
  let k := T.indices.length
  .foralls (liftTele j (T.indices.map (·.instL ls))) <|
    .forallE (T.typeApp ls (bvars d.params.length (j + k)) (bvars k 0)) (.sort v)

def motiveTypes : List VExpr := d.allTypes.zipIdx.map fun (T, j) => d.motiveType ls v j T

/-- Constructor `c` of the `j`th of `allTypes`, applied as `ctorApp` does. -/
def ctorAppAt (j : Nat) (c : VConstructor) (ls : List VLevel) (ps fs : List VExpr) : VExpr :=
  ((List.getOpt d.allTypes j).getD default).ctorApp c ls ps fs

/-- The minor premise for constructor `c` of the `j`th type, under the parameters, the motives,
and the `q` minor premises before it: the fields, then an inductive hypothesis per recursive
field, concluding the motive at `c` applied to the fields. -/
def minorType (q j : Nat) (c : VConstructor) : VExpr :=
  let n := d.params.length
  let T := d.allTypes.length
  let m := c.fields.length
  let u := c.recFields.length
  let fields := liftTele (T + q) (c.fields.map (·.type.instL ls))
  let ihs := c.recFields.zipIdx.map fun ((k, ra), r) =>
    let l := ra.binders.length
    let xs := ra.binders.zipIdx.map fun (A, i) => (A.instL ls).reseat (T + q) k m r i
    let idx := ra.indices.map fun e => (e.instL ls).reseat (T + q) k m r l
    .foralls xs <| .app (.appN (.bvar (l + r + m + q + (T - 1 - ra.typeIdx))) idx)
      (.appN (.bvar (l + r + (m - 1 - k))) (bvars l 0))
  let idx := c.indices.map fun e => (e.instL ls).reseat (T + q) m m u 0
  .foralls (fields ++ ihs) <| .app (.appN (.bvar (u + m + q + (T - 1 - j))) idx)
    (d.ctorAppAt j c ls (bvars n (T + q + m + u)) (bvars m u))

def minorTypes : List VExpr := d.allCtors.zipIdx.map fun ((j, c), q) => d.minorType ls q j c

/-- The recursor's binders up to its minor premises. -/
def recBinders : List VExpr :=
  d.params.map (·.instL ls) ++ d.motiveTypes ls v ++ d.minorTypes ls

/-- The `i`th type's recursor: over the parameters, motives, minor premises, indices, and the
major premise, it concludes the `i`th motive. -/
def recType (i : Nat) (Ti : VInductiveType) : VExpr :=
  let n := d.params.length
  let T := d.allTypes.length
  let C := d.allCtors.length
  let k := Ti.indices.length
  .foralls (d.recBinders ls v ++ liftTele (T + C) (Ti.indices.map (·.instL ls))) <|
    .forallE (Ti.typeApp ls (bvars n (T + C + k)) (bvars k 0)) <|
      .app (.appN (.bvar (1 + k + C + (T - 1 - i))) (bvars k 1)) (.bvar 0)

/-- The `j`th type's recursor, at levels `recLs`. -/
def recConst (recLs : List VLevel) (j : Nat) : VExpr :=
  .const (d.recName j) recLs

/-- The iota rule for constructor `c` of the `j`th type, the `q`th constructor of the block, with
the recursors at levels `recLs`. Over the recursor's binders and `c`'s fields, the recursor at
`c` applied to the fields is the minor premise applied to the fields and to the recursor at each
recursive field. -/
def iotaRule (recLs : List VLevel) (q j : Nat) (c : VConstructor) : VDefEq :=
  let n := d.params.length
  let T := d.allTypes.length
  let C := d.allCtors.length
  let m := c.fields.length
  let binders := d.recBinders ls v ++ liftTele (T + C) (c.fields.map (·.type.instL ls))
  let ps := bvars n (T + C + m)
  let idx := c.indices.map fun e => (e.instL ls).reseat (T + C) m m 0 0
  let ctorApp := d.ctorAppAt j c ls ps (bvars m 0)
  let lhs := VExpr.appN (d.recConst recLs j)
    (ps ++ bvars T (C + m) ++ bvars C m ++ idx ++ [ctorApp])
  let ihs := c.recFields.map fun (k, ra) =>
    let l := ra.binders.length
    let xs := ra.binders.zipIdx.map fun (A, i) => (A.instL ls).reseat (T + C) k m 0 i
    let idx := ra.indices.map fun e => (e.instL ls).reseat (T + C) k m 0 l
    .lams xs <| .app
      (.appN (d.recConst recLs ra.typeIdx) (bvars n (T + C + m + l) ++
        bvars T (C + m + l) ++ bvars C (m + l) ++ idx))
      (.appN (.bvar (l + (m - 1 - k))) (bvars l 0))
  { uvars := recLs.length
    lhs := .lams binders lhs
    rhs := .lams binders <| .appN (.bvar (m + (C - 1 - q))) (bvars m 0 ++ ihs)
    type := .foralls binders <| .app (.appN (.bvar (m + C + (T - 1 - j))) idx) ctorApp }

end

def typeConsts : List (Name × VConstant) :=
  d.types.map fun T => (T.name, ⟨d.uvars, T.type⟩)

def ctorConsts : List (Name × VConstant) :=
  d.ctors.map fun p => (p.2.name, ⟨d.uvars, p.2.type⟩)

noncomputable def recConsts : List (Name × VConstant) :=
  d.allTypes.zipIdx.map fun p =>
    (d.recName p.2, ⟨d.recUVars, d.recType d.recLevels d.motiveLevel p.2 p.1⟩)

noncomputable def iotaRules : List VDefEq :=
  d.allCtors.zipIdx.map fun ((j, c), q) =>
    d.iotaRule d.recLevels d.motiveLevel (VLevel.params d.recUVars) q j c

/-- The view of a recursive field the kernel's `isRecArg` takes, which the recursor's inductive
hypothesis is built from. `k` fields precede it, under the parameters. Its binders and indices do
not mention the block's types, as positivity asks of the field. A field the kernel does not see as
recursive gets no inductive hypothesis, which only weakens the recursor. -/
def RecArgWF (env : VEnv) (Γ : List VExpr) (k : Nat) (f : VField) : Prop :=
  match f.recArg with
  | some ra => ∃ T, List.getOpt d.allTypes ra.typeIdx = some T ∧ ra.indices.length = T.indices.length ∧
    env.IsDefEqU d.uvars Γ f.type (.foralls ra.binders <| T.typeApp (VLevel.params d.uvars)
      (bvars d.params.length (k + ra.binders.length)) ra.indices) ∧
    ra.binders.all (!·.mentions d.names) ∧ ra.indices.all (!·.mentions d.names)
  | none => True

/-- Strict positivity, the kernel's `checkPositivity`, up to definitional equality: under `Γ`,
`k` binders below the parameters, `t` is free of the block's types, or is a pi whose domain is
free of them and whose codomain is positive, or applies a type of the block to the parameters and
to indices free of them. -/
inductive Positive (env : VEnv) : List VExpr → Nat → VExpr → Prop
  | none : env.IsDefEqU d.uvars Γ t A → !A.mentions d.names → Positive env Γ k t
  | pi : env.IsDefEqU d.uvars Γ t (.forallE A B) → !A.mentions d.names →
    Positive env (A :: Γ) (k + 1) B → Positive env Γ k t
  | app {T : VInductiveType} {j : Nat} {is : List VExpr} : List.getOpt d.allTypes j = some T →
    is.length = T.indices.length →
    env.IsDefEqU d.uvars Γ t (T.typeApp (VLevel.params d.uvars) (bvars d.params.length k) is) →
    is.all (!·.mentions d.names) → Positive env Γ k t

/-- `FieldsWF env Γ k Ds fs`: the fields `fs` of a constructor whose declared field domains are
`Ds`, checked in `Γ`, the parameters followed by `k` fields. The universe bound is checked at the
sort the kernel infers for the declared domain, and `f.level` is the sort the elimination test
infers; the two agree up to uniqueness of typing. -/
inductive FieldsWF (env : VEnv) : List VExpr → Nat → List VExpr → List VField → Prop
  | nil : FieldsWF env Γ k [] []
  | cons :
    env.IsDefEqU d.uvars Γ D f.type →
    env.HasType d.uvars Γ f.type (.sort f.level) →
    f.level.WF d.uvars →
    (∃ u, env.HasType d.uvars Γ f.type (.sort u) ∧ (d.level ≈ .zero ∨ u ≤ d.level)) →
    (d.isUnsafe = false → d.Positive env Γ k f.type) →
    d.RecArgWF env Γ k f →
    FieldsWF env (f.type :: Γ) (k + 1) Ds fs →
    FieldsWF env Γ k (D :: Ds) (f :: fs)

/-- The fields of `c`, whose declared domains are `Ds`, with any earlier fields `P` removed that
no field up to the `k`th mentions: the `k`th field's type is still a type of its sort over the
parameters and the fields kept, and its declared domain, if it does not mention them either, is
still that type. `inferProj` relies on this when it lets a projection past fields. -/
def FieldsKeptWF (env : VEnv) (c : VConstructor) (Ds : List VExpr) : Prop :=
  ∀ (P : Nat → Bool) k, k < c.fields.length →
    (∀ i ≤ k, ∀ f : VField, List.getOpt c.fields i = some f → ∀ j < i, P j = true → f.type.Skips 1 (i - 1 - j)) →
    (∀ f : VField, List.getOpt c.fields k = some f →
      env.HasType d.uvars ((c.keptFieldsBy P k).reverse ++ d.params.reverse)
        (VConstructor.strippedTypeBy P k f.type) (.sort f.level)) ∧
    (∀ (D : VExpr) (f : VField), List.getOpt Ds k = some D → List.getOpt c.fields k = some f →
      (∀ j < k, P j = true → D.Skips 1 (k - 1 - j)) →
      env.IsDefEqU d.uvars ((c.keptFieldsBy P k).reverse ++ d.params.reverse)
        (VConstructor.strippedTypeBy P k D) (VConstructor.strippedTypeBy P k f.type))

end VInductDecl

/-- `n` is defined in `env` as the function of its `k` arguments returning the first. -/
def VEnv.ReturnsFirstRule (env : VEnv) (n : Name) (k : Nat) : Prop :=
  ∃ (df : VDefEq) (As : List VExpr), env.defeqs df ∧ df.lhs = .const n (VLevel.params df.uvars) ∧
    As.length = k ∧ df.rhs = .lams As (.bvar (k - 1))

/-- A type annotation `VExpr.StripsTo` strips, as `env` defines it: returning the type it
annotates, so a binder's declared type unfolds to the type stripped of it. -/
def VEnv.AnnotDef (env : VEnv) (c : Name) : Prop :=
  env.ReturnsFirstRule c (if c = ``outParam ∨ c = ``semiOutParam then 1 else 2)

theorem VEnv.ReturnsFirstRule.mono {env env' : VEnv} (le : env ≤ env') {n k}
    (H : env.ReturnsFirstRule n k) : env'.ReturnsFirstRule n k :=
  let ⟨df, As, h1, h2, h3, h4⟩ := H; ⟨df, As, le.defeqs h1, h2, h3, h4⟩

theorem VEnv.addConst_defeqs {env env' : VEnv} {n ci} (h : env.addConst n ci = some env') :
    env'.defeqs = env.defeqs := by
  unfold VEnv.addConst at h; split at h <;> cases h; rfl

theorem VEnv.addConstList_defeqs' : ∀ {env env' : VEnv} {cs : List (Name × VConstant)},
    env.addConstList cs = some env' → env'.defeqs = env.defeqs
  | _, _, [], h => by cases h; rfl
  | _, _, _ :: _, h => by
    simp only [VEnv.addConstList, List.foldlM, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, h1, h2⟩ := h
    exact (addConstList_defeqs' h2).trans (VEnv.addConst_defeqs h1)

/-- A rule `env'` has is `env`'s, when `env'` only adds constants to it. -/
theorem VEnv.ReturnsFirstRule.of_addConstList {env env' : VEnv} {cs} (h : env.addConstList cs = some env')
    {n k} (H : env'.ReturnsFirstRule n k) : env.ReturnsFirstRule n k :=
  let ⟨df, As, h1, h2, h3, h4⟩ := H
  ⟨df, As, (VEnv.addConstList_defeqs' h) ▸ h1, h2, h3, h4⟩

theorem VEnv.AnnotDef.mono {env env' : VEnv} (le : env ≤ env') {c}
    (H : env.AnnotDef c) : env'.AnnotDef c := VEnv.ReturnsFirstRule.mono le H

/-- A type former's index telescope, read off its type as the recursor reads it: in an environment
with the block's types, which the kernel normalizes in. -/
structure VInductiveType.WF (env : VEnv) (d : VInductDecl) (T : VInductiveType) : Prop where
  indices : env.IsTele d.uvars d.params.reverse T.indices
  defeq : env.IsDefEqU d.uvars [] T.type (.foralls (d.params ++ T.indices) (.sort d.level))

/-- A constructor of `T`, as `checkConstructors` checks it, in an environment with the block's
types. Its declared type is syntactically a telescope of parameters agreeing with the block's,
then fields, ending in `T` at the parameters and indices that do not mention the block. Each
field's view mentions no variable its declared domain does not: the kernel reads it off the
domain by stripping annotations, and `inferProj` decides which projections it may skip from the
declared domains. The fields stay types with earlier fields removed that none of them mentions
(`FieldsKeptWF`), which `inferProj` relies on. -/
structure VConstructor.WF (env : VEnv) (d : VInductDecl) (T : VInductiveType)
    (c : VConstructor) : Prop where
  type : env.IsType d.uvars [] c.type
  shape : ∃ ps Ds, c.type = .foralls (ps ++ Ds) (T.typeApp (VLevel.params d.uvars)
      (VExpr.bvars d.params.length c.fields.length) c.indices) ∧
    env.TeleDefEq d.uvars [] ps d.params ∧ d.FieldsWF env d.params.reverse 0 Ds c.fields ∧
    (∀ (k : Nat) (D : VExpr) (f : VField), List.getOpt Ds k = some D → List.getOpt c.fields k = some f →
      ∀ j, D.Skips 1 j → f.type.Skips 1 j) ∧
    d.FieldsKeptWF env c Ds
  indices : c.indices.length = T.indices.length ∧ c.indices.all (!·.mentions d.names)
  /-- Each field's view is its declared domain with type annotations stripped that `env` defines
  as returning the type they annotate. -/
  strips : ∀ ps Ds B, c.type = .foralls (ps ++ Ds) B → ps.length = d.params.length →
    ∀ (k : Nat) (D : VExpr) (f : VField), List.getOpt Ds k = some D → List.getOpt c.fields k = some f →
      D.StripsToBy env.AnnotDef f.type

/-- What makes `T` an auxiliary type of the block `d`, standing for the occurrence `n` in `env`,
the environment with the block's types: `n` is the `tI`th type of a block `dI` recorded there, at
levels and parameters typed for it, and `T`'s declared type and constructors are that type's and
its constructors', with its parameters instantiated by the occurrence's, under the block's, up to
equivalent universe levels (the kernel simplifies the levels it instantiates). The earlier type's
declared type begins with its parameters, and `T`'s with the block's. -/
structure VInductiveType.AuxWF (env : VEnv) (d : VInductDecl) (T : VInductiveType) (n : VNested) :
    Prop where
  ind : ∃ dI tI TI, env.inducts n.ind = some (dI, tI) ∧ List.getOpt dI.types tI = some TI ∧
    n.lvls.length = dI.uvars ∧ (∀ l ∈ n.lvls, l.WF d.uvars) ∧ n.args.length = dI.params.length ∧
    (∀ i (a P : VExpr), List.getOpt n.args i = some a → List.getOpt dI.params i = some P →
      env.HasType d.uvars d.params.reverse a
        ((P.instL n.lvls).subst (VExpr.Subst.dflt.consList (n.args.take i)))) ∧
    (∃ ps B, TI.type = .foralls ps B ∧ env.TeleDefEq dI.uvars [] ps dI.params ∧ ∃ ps' Y,
      env.TeleDefEq d.uvars [] ps' d.params ∧ T.type = .foralls ps' Y ∧
      VEnv.EqUpToLevels d.uvars Y ((B.instL n.lvls).subst (VExpr.Subst.dflt.consList n.args))) ∧
    List.Forall₂ (fun cI c => c.name = cI.name ∧ ∃ ps B, cI.type = .foralls ps B ∧
        ps.length = dI.params.length ∧ ∃ ps' Y, ps'.length = d.params.length ∧
          c.type = .foralls ps' Y ∧
          VEnv.EqUpToLevels d.uvars Y ((B.instL n.lvls).subst (VExpr.Subst.dflt.consList n.args)))
      TI.ctors T.ctors

/-- An inductive block as `addInductive` checks it: its types, then the auxiliary types its
nested occurrences give. -/
structure VInductDecl.WF (env : VEnv) (d : VInductDecl) : Prop where
  nonempty : d.types ≠ []
  level : d.level.WF d.uvars
  params : env.IsTele d.uvars [] d.params
  types : ∀ T ∈ d.types, env.IsType d.uvars [] T.type ∧ T.nested = none
  /-- Each type's indices are a telescope over the parameters before the block exists: they do
  not depend on its types. -/
  indices : ∀ T ∈ d.allTypes, env.IsTele d.uvars d.params.reverse T.indices
  /-- Each type's declared type is a pi over the parameters and its indices into the block's sort
  before the block exists, as `checkInductiveTypes` checks it. -/
  typeDefEq : ∀ T ∈ d.types,
    env.IsDefEqU d.uvars [] T.type (.foralls (d.params ++ T.indices) (.sort d.level))
  aux : ∀ T ∈ d.aux, ∃ n, T.nested = some n ∧ ∀ env', env.addConstList d.typeConsts = some env' →
    T.AuxWF env' d n
  ctors : ∀ env', env.addConstList d.typeConsts = some env' →
    ∀ T ∈ d.allTypes, T.WF env' d ∧ ∀ c ∈ T.ctors, c.WF env' d T
  isRec : d.isRec = false → ∀ T ∈ d.allTypes, ∀ c ∈ T.ctors, ∀ f ∈ c.fields, f.recArg = none
  largeElim : d.LargeElim → d.LargeElimOK

/-- What `VEnv.addInduct` adds is well typed: the recursors given the types and constructors, and
the iota rules given the recursors. For a well-formed declaration this is a theorem
(`VInductDecl.generatedWF`); `VDecl.WF` asks for it alongside, so that a well-formed environment
is ordered without that theorem, which needs uniqueness of typing in well-formed environments. -/
def VInductDecl.GeneratedWF (env : VEnv) (d : VInductDecl) : Prop :=
  ∀ envT envC envR, env.addConstList d.typeConsts = some envT →
    envT.addConstList d.ctorConsts = some envC → envC.addConstList d.recConsts = some envR →
    (∀ p ∈ d.recConsts, p.2.WF envC) ∧ ∀ df ∈ d.iotaRules, df.WF envR

noncomputable def VEnv.addInduct (env : VEnv) (d : VInductDecl) : Option VEnv := do
  let env ← env.addConstList d.typeConsts
  let env ← env.addConstList d.ctorConsts
  let env ← env.addConstList d.recConsts
  (env.addDefEqList d.iotaRules).addBlock d
