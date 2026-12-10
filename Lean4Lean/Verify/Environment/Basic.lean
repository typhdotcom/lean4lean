import Lean4Lean.Verify.LocalContext
import Lean4Lean.Verify.Typing.Drop
import Lean4Lean.Theory.Typing.EnvLemmas
import Lean4Lean.Theory.Typing.InductiveRules

namespace Lean.ConstMap

structure WF (s : ConstMap) : Prop where
  map₂ : s.map₂.WF
  disjoint : ∀ a, s.map₂.contains a → s.map₁.findConstCached? a = none

theorem WF.empty : WF ({} : ConstMap) :=
  ⟨.empty, fun a h => by
    rw [show ({} : ConstMap).map₂ = PersistentHashMap.empty from rfl,
      PersistentHashMap.find?_isSome] at h
    simp [PersistentHashMap.WF.empty.find?_eq] at h⟩

@[simp] theorem find?_empty (a : Name) : ({} : ConstMap).find? a = none := by
  show ((PersistentHashMap.empty : PHashMap Name ConstantInfo).find? a <|>
    ImportedConsts.empty.findConstCached? a) = none
  simp [PersistentHashMap.WF.empty.find?_eq]

protected nonrec theorem WF.insert {s : ConstMap}
    (h : s.WF) (k : Name) (v : ConstantInfo) (hn : s.find? k = none) : (s.insert k v).WF := by
  refine ⟨h.map₂.insert .., fun a h1 => ?_⟩
  simp only [ConstMap.insert] at h1
  rw [PersistentHashMap.find?_isSome, h.map₂.find?_insert] at h1
  split at h1
  · rename_i heq
    rw [beq_iff_eq] at heq; subst heq
    simp only [ConstMap.find?] at hn
    cases h2 : s.map₂.find? k <;> simp [h2] at hn
    exact hn
  · exact h.disjoint a (by rwa [PersistentHashMap.find?_isSome])

theorem WF.find?_insert {s : ConstMap} (h : s.WF) :
    (s.insert k v).find? x = if k == x then some v else s.find? x := by
  simp only [ConstMap.insert, ConstMap.find?, h.map₂.find?_insert]
  split <;> rfl

theorem WF.find?'_eq_find? {s : ConstMap} (h : s.WF) (a : Name) : s.find?' a = s.find? a := by
  simp only [ConstMap.find?, ConstMap.find?']
  cases e2 : s.map₂.find? a with
  | none => cases s.map₁.findConstCached? a <;> rfl
  | some v =>
    have hd := h.disjoint a (by simp [PersistentHashMap.find?_isSome, e2])
    simp [hd]

theorem find?_isSome (m : ConstMap) (a : Name) : m.contains a = (m.find? a).isSome := by
  simp only [ConstMap.contains, ConstMap.find?, PersistentHashMap.find?_isSome]
  cases m.map₂.find? a <;> simp

end Lean.ConstMap

namespace Lean4Lean
open Lean hiding Environment Exception
open Kernel

theorem ConstantInfo.hasValue_eq (ci : ConstantInfo) : ci.hasValue = ci.value?.isSome := by
  cases ci <;> rfl

theorem ConstantInfo.value!_eq (ci : ConstantInfo) : ci.value! = ci.value?.get! := by
  cases ci <;> simp [ConstantInfo.value?, ConstantInfo.value!]

def _root_.Lean.ConstantInfo.safety (ci : ConstantInfo) : DefinitionSafety :=
  if ci.isUnsafe then .unsafe else if ci.isPartial then .partial else .safe

variable (safety : DefinitionSafety) (env : VEnv) in
def TrConstant (ci : ConstantInfo) (ci' : VConstant) : Prop :=
  safety ≤ ci.safety ∧ ci.levelParams.length = ci'.uvars ∧
  TrExprS env ci.levelParams [] ci.type ci'.type

variable (safety : DefinitionSafety) (env : VEnv) in
def TrConstVal (ci : ConstantInfo) (ci' : VConstVal) : Prop :=
  TrConstant safety env ci ci'.toVConstant ∧ ci.name = ci'.name

variable (safety : DefinitionSafety) (env : VEnv) in
def TrDefVal (ci : ConstantInfo) (ci' : VDefVal) : Prop :=
  TrConstVal safety env ci ci'.toVConstVal ∧
  TrExprS env ci.levelParams [] (ci.value! (allowOpaque := true)) ci'.value

/-- The step an abstract environment takes when `ci`, modelled by `ci'`, is added.

At safety levels where the declaration is visible the constant is added; where it is not, the
environment is unchanged, matching `TrEnv'.ignore`. Stating this rather than just `venv ≤ venv'`
is what lets a caller see *which* constant a step added. -/
def VEnv.AddConst (venv : VEnv) (safety : DefinitionSafety) (ci : ConstantInfo)
    (ci' : VConstant) (venv' : VEnv) : Prop :=
  if safety ≤ ci.safety then
    TrConstant safety venv ci ci' ∧ ci'.WF venv ∧ venv.addConst ci.name ci' = some venv'
  else
    venv' = venv

theorem VEnv.AddConst.le {venv venv' : VEnv} {ci ci'}
    (H : VEnv.AddConst venv safety ci ci' venv') : venv ≤ venv' := by
  unfold VEnv.AddConst at H; split at H
  · exact addConst_le H.2.2
  · exact H ▸ VEnv.LE.rfl

/-- As `VEnv.AddConst`, for a definition: the constant is added and then its defining equation,
matching `TrEnv'.defn`. -/
def VEnv.AddDef (venv : VEnv) (safety : DefinitionSafety) (ci : ConstantInfo)
    (ci' : VDefVal) (venv' : VEnv) : Prop :=
  if safety ≤ ci.safety then
    ∃ base, TrDefVal safety venv ci ci' ∧ ci'.WF venv ∧
      venv.addConst ci.name ci'.toVConstant = some base ∧
      venv' = base.addDefEq ci'.toDefEq
  else
    venv' = venv

theorem VEnv.AddDef.le {venv venv' : VEnv} {ci ci'}
    (H : VEnv.AddDef venv safety ci ci' venv') : venv ≤ venv' := by
  unfold VEnv.AddDef at H; split at H
  · obtain ⟨base, _, _, hadd, rfl⟩ := H
    exact (addConst_le hadd).trans (VEnv.addDefEq_le ..)
  · exact H ▸ VEnv.LE.rfl

def AddQuot1 (name : Name) (kind : QuotKind) (ci' : VConstant) (P : ConstMap → VEnv → Prop)
    (m : ConstMap) (env : VEnv) : Prop :=
  ∃ levelParams type env',
    let ci := .quotInfo { name, kind, levelParams, type }
    TrConstant .safe env ci ci' ∧
    m.find? name = none ∧
    env.addConst name ci' = some env' ∧
    P (m.insert name ci) env'

theorem AddQuot1.to_addQuot
    (H1 : ∀ m env, P m env → f env = some env')
    (m env) (H : AddQuot1 name kind ci' P m env) :
    env.addConst name ci' >>= f = some env' := by
  let ⟨_, _, _, h1, _, h2, h3⟩ := H
  simpa using ⟨_, h2, H1 _ _ h3⟩

theorem AddQuot1.le
    (H1 : ∀ m env, P m env → env ≤ env₀)
    (m env) (H : AddQuot1 name kind ci' P m env) : env ≤ env₀ :=
  let ⟨_, _, _, _, _, h2, h3⟩ := H
  .trans (VEnv.addConst_le h2) (H1 _ _ h3)

def AddQuot (m₁ m₂ : ConstMap) (env₁ env₂ : VEnv) : Prop :=
  AddQuot1 ``Quot .type quotConst (m := m₁) (env := env₁) <|
  AddQuot1 ``Quot.mk .ctor quotMkConst <|
  AddQuot1 ``Quot.lift .lift quotLiftConst <|
  AddQuot1 ``Quot.ind .ind quotIndConst (· = m₂ ∧ ·.addDefEq quotDefEq = env₂)

nonrec theorem AddQuot.to_addQuot (H : AddQuot m₁ m₂ env₁ env₂) : env₁.addQuot = some env₂ :=
  open AddQuot1 in (to_addQuot <| to_addQuot <| to_addQuot <| to_addQuot (by simp)) _ _ H

nonrec theorem AddQuot.le (H : AddQuot m₁ m₂ env₁ env₂) : env₁ ≤ env₂ :=
  open AddQuot1 in (le <| le <| le <| le fun _ _ h => h.2 ▸ VEnv.addDefEq_le) _ _ H

/-- Insert constants into the map one after another. -/
def insertConsts (C : ConstMap) (cis : List ConstantInfo) : ConstMap :=
  cis.foldl (fun C ci => C.insert ci.name ci) C

section
variable (decl : VInductDecl) (lparams : List Name)

/-- What `addInductive` records about a type of `decl`, besides its type, with `nn` auxiliary
types. -/
def TrInductValN (nn : Nat) (T : VInductiveType) (v : InductiveVal) : Prop :=
  v.name = T.name ∧ v.levelParams = lparams ∧ v.numParams = decl.params.length ∧
  v.numIndices = T.indices.length ∧ v.all = decl.names ∧ v.ctors = T.ctors.map (·.name) ∧
  v.numNested = nn ∧ v.isRec = decl.isRec ∧ v.isUnsafe = decl.isUnsafe

/-- What `addInductive` records about a type of `decl`, besides its type. -/
abbrev TrInductVal (T : VInductiveType) (v : InductiveVal) : Prop :=
  TrInductValN decl lparams decl.aux.length T v

/-- What `addInductive` records about constructor `c` of the `j`th type, besides its type, whose
leading binders are syntactically its parameters and fields. -/
def TrCtorVal (j : Nat) (c : VConstructor) (v : ConstructorVal) : Prop :=
  ∃ T, decl.types[j]? = some T ∧ T.ctors[v.cidx]? = some c ∧
  v.name = c.name ∧ v.levelParams = lparams ∧ v.induct = T.name ∧
  v.numParams = decl.params.length ∧ v.numFields = c.fields.length ∧ v.isUnsafe = decl.isUnsafe ∧
  v.type.leadingForalls = decl.params.length + c.fields.length

/-- What `addInductive` records about the recursor of `T`, the `i`th of the block's types and
auxiliary types, besides its type: in particular each rule's right-hand side, which translates to
that of `VEnv.addInduct`'s iota rule, in `env`, which has the recursors. The motive's level
parameter, when there is one, comes first. The major premise of an auxiliary type's recursor is of
the earlier type it stands for, and its rules are for that type's constructors. -/
def TrRecVal (env : VEnv) (i : Nat) (T : VInductiveType) (v : RecursorVal) : Prop :=
  v.name = decl.recName i ∧ v.getMajorInduct = (T.nested.map (·.ind)).getD T.name ∧
  (decl.LargeElim → ∃ u, u ∉ lparams ∧ v.levelParams = u :: lparams) ∧
  (¬decl.LargeElim → v.levelParams = lparams) ∧
  v.numParams = decl.params.length ∧ v.numIndices = T.indices.length ∧
  v.numMotives = decl.allTypes.length ∧ v.numMinors = decl.allCtors.length ∧ v.all = decl.names ∧
  (v.k = true ↔ decl.IsKTarget) ∧ v.isUnsafe = decl.isUnsafe ∧
  List.Forall₂ (fun rule ((j, c), q) => j = i ∧ rule.ctor = c.name ∧
      rule.nfields = c.fields.length ∧
      TrExprS env v.levelParams [] rule.rhs
        (decl.iotaRule decl.recLevels decl.motiveLevel (VLevel.params decl.recUVars) q j c).rhs)
    v.rules (decl.allCtors.zipIdx.filter (·.1.1 = i))

end

/-- The constants `addInductive` inserts: the types, then the constructors, then the recursors. -/
def inductConsts (types : List InductiveVal) (ctors : List ConstructorVal)
    (recs : List RecursorVal) : List ConstantInfo :=
  types.map .inductInfo ++ ctors.map .ctorInfo ++ recs.map .recInfo

/-- The step `addInductive` takes for a block, modelled by `decl`: each constant it inserts
translates, at the safety level, to the one `VEnv.addInduct` adds under the same name, against the
environment as it was before that group of constants. A type declared as a pi over as many binders
as there are parameters has those binders agree with the parameters, which `checkInductiveTypes`
checks one by one. The constants go in in some order: a block
without nested occurrences inserts its types, constructors and recursors in turn, a nested one each
type with its constructors and recursor, then the auxiliary types' recursors. `AddInductN nn`
records `nn` as the number of auxiliary types, which is what the kernel's check of a nested
block's translation records; `AddInduct` is the step itself. -/
inductive AddInductN (nn : Nat) (safety : DefinitionSafety) (m₁ : ConstMap) (env₁ : VEnv)
    (decl : VInductDecl) (m₂ : ConstMap) (env₂ : VEnv) : Prop
  | mk {lparams : List Name} {envT envC envR : VEnv} {types : List InductiveVal}
      {ctors : List ConstructorVal} {recs : List RecursorVal} :
    lparams.length = decl.uvars →
    List.Forall₂ (fun v T => TrInductValN decl lparams nn T v ∧
      TrConstant safety env₁ (.inductInfo v) ⟨decl.uvars, T.type⟩ ∧
      (decl.params.length ≤ v.type.leadingForalls → ∀ ps B, T.type = .foralls ps B →
        ps.length = decl.params.length → env₁.TeleDefEq decl.uvars [] ps decl.params))
      types decl.types →
    List.Forall₂ (fun v (j, c) => TrCtorVal decl lparams j c v ∧
      TrConstant safety envT (.ctorInfo v) ⟨decl.uvars, c.type⟩ ∧
      CtorDoms envT lparams decl.params.length c.fields.length v.type) ctors decl.ctors →
    List.Forall₂ (fun v (T, i) => TrRecVal decl lparams envR i T v ∧
      TrConstant safety envC (.recInfo v)
        ⟨decl.recUVars, decl.recType decl.recLevels decl.motiveLevel i T⟩)
      recs decl.allTypes.zipIdx →
    ((inductConsts types ctors recs).map (·.name)).Nodup →
    (∀ ci ∈ inductConsts types ctors recs, m₁.find? ci.name = none) →
    (∃ cis, cis.Perm (inductConsts types ctors recs) ∧ m₂ = insertConsts m₁ cis) →
    env₁.addConstList decl.typeConsts = some envT →
    envT.addConstList decl.ctorConsts = some envC →
    envC.addConstList decl.recConsts = some envR →
    (envR.addDefEqList decl.iotaRules).addBlock decl = some env₂ →
    AddInductN nn safety m₁ env₁ decl m₂ env₂

/-- The step `addInductive` takes for a block, modelled by `decl`. -/
abbrev AddInduct (safety : DefinitionSafety) (m₁ : ConstMap) (env₁ : VEnv)
    (decl : VInductDecl) (m₂ : ConstMap) (env₂ : VEnv) : Prop :=
  AddInductN decl.aux.length safety m₁ env₁ decl m₂ env₂

theorem AddInductN.to_addInduct
    (H : AddInductN nn safety m₁ env₁ decl m₂ env₂) : env₁.addInduct decl = some env₂ := by
  obtain ⟨-, -, -, -, -, -, -, hT, hC, hR, hB⟩ := H
  simp [VEnv.addInduct, hT, hC, hR, hB]

theorem AddInduct.to_addInduct
    (H : AddInduct safety m₁ env₁ decl m₂ env₂) : env₁.addInduct decl = some env₂ :=
  AddInductN.to_addInduct H

/-- Insert a whole block of definitions into the constant map. -/
def insertDefs (C : ConstMap) (cis : List DefinitionVal) : ConstMap :=
  cis.foldl (fun C ci => C.insert ci.name (.defnInfo ci)) C

variable (safety : DefinitionSafety) (env env' : VEnv) in
/-- Translation data for a mutual block: the headers are translated against the environment
before the block is added, the values against the environment that already has every constant
of the block, mirroring the kernel adding them all as axioms first. -/
def TrDefBlock (cis : List DefinitionVal) (cis' : List VDefVal) : Prop :=
  List.Forall₂ (fun ci ci' =>
    TrConstVal safety env (.defnInfo ci) ci'.toVConstVal ∧
    TrExprS env' ci.levelParams [] ci.value ci'.value) cis cis'

variable (safety : DefinitionSafety) in
inductive TrEnv' : ConstMap → Bool → VEnv → Prop where
  | empty : TrEnv' {} false .empty
  | ignore :
    C.find? ci.name = none → ¬safety ≤ ci.safety →
    TrEnv' C Q env →
    TrEnv' (C.insert ci.name ci) Q env
  | axiom :
    TrConstant safety env (.axiomInfo ci) ci' →
    C.find? ci.name = none → ci'.WF env →
    env.addConst ci.name ci' = some env' →
    TrEnv' C Q env →
    TrEnv' (C.insert ci.name (.axiomInfo ci)) Q env'
  | defn {ci' : VDefVal} :
    TrDefVal safety env (.defnInfo ci) ci' →
    C.find? ci.name = none → ci'.WF env →
    env.addConst ci.name ci'.toVConstant = some env' →
    TrEnv' C Q env →
    TrEnv' (C.insert ci.name (.defnInfo ci)) Q (env'.addDefEq ci'.toDefEq)
  /-- A mutual block, and an unsafe definition as the one-element case. -/
  | mutualDef {cis : List DefinitionVal} {cis' : List VDefVal} :
    TrDefBlock safety env env' cis cis' →
    -- the block's names are distinct; `addMutual` checks this, as does lean4#14632
    (cis.map (·.name)).Nodup →
    (∀ ci ∈ cis, C.find? ci.name = none) →
    (∀ ci' ∈ cis', ci'.toVConstant.WF env) →
    env.addConsts cis' = some env' →
    (∀ ci' ∈ cis', ci'.WF env') →
    TrEnv' C Q env →
    TrEnv' (insertDefs C cis) Q (env'.addDefEqs cis')
  | thm {ci' : VDefVal} :
    TrDefVal safety env (.thmInfo ci) ci' →
    C.find? ci.name = none → ci'.WF env →
    env.HasType ci'.uvars [] ci'.type (.sort .zero) →
    env.addConst ci.name ci'.toVConstant = some env' →
    TrEnv' C Q env →
    TrEnv' (C.insert ci.name (.thmInfo ci)) Q env'
  | opaque {ci' : VDefVal} :
    TrDefVal safety env (.opaqueInfo ci) ci' →
    C.find? ci.name = none → ci'.WF env →
    env.addConst ci.name ci'.toVConstant = some env' →
    TrEnv' C Q env →
    TrEnv' (C.insert ci.name (.opaqueInfo ci)) Q env'
  | quot :
    env.QuotReady →
    AddQuot C C' env env' →
    TrEnv' C false env →
    TrEnv' C' true env'
  | induct :
    decl.WF env →
    AddInduct safety C env decl C' env' →
    TrEnv' C Q env →
    TrEnv' C' Q env'

def TrEnv (safety : DefinitionSafety) (env : Environment) (venv : VEnv) : Prop :=
  TrEnv' safety env.constants env.quotInit venv

theorem TrEnv'.wf [VEnv.Injective] (H : TrEnv' safety C Q venv) : venv.WF := by
  induction H with
  | empty => exact ⟨_, .empty⟩
  | ignore _ _ _ ih => exact ih
  | «axiom» _ _ h1 h2 _ ih =>
    have ⟨_, H⟩ := ih
    exact ⟨_, H.decl <| .axiom (ci := ⟨_, _⟩) h1 h2⟩
  | defn h1 _ h2 h3 _ ih =>
    have ⟨_, H⟩ := ih
    have := h1.1.2; dsimp [ConstantInfo.name, ConstantInfo.toConstantVal] at this
    exact ⟨_, H.decl <| .def h2 (this ▸ h3)⟩
  | mutualDef _ _ _ h2 h3 h4 _ ih =>
    have ⟨_, H⟩ := ih
    exact ⟨_, H.decl <| .mutualDef h2 h3 h4⟩
  | thm h1 _ h2 h3 h4 _ ih =>
    have ⟨_, H⟩ := ih
    have hn := h1.1.2
    dsimp [ConstantInfo.name, ConstantInfo.toConstantVal] at hn
    exact ⟨_, (H.decl (.example h2)).decl (.axiom ⟨_, h3⟩ (hn ▸ h4))⟩
  | «opaque» h1 _ h2 h3 _ ih =>
    have ⟨_, H⟩ := ih
    have := h1.1.2; dsimp [ConstantInfo.name, ConstantInfo.toConstantVal] at this
    exact ⟨_, H.decl <| .opaque h2 (this ▸ h3)⟩
  | quot h1 h2 _ ih =>
    have ⟨_, H⟩ := ih
    exact ⟨_, H.decl <| .quot h1 h2.to_addQuot⟩
  | induct h1 h2 _ ih =>
    have ⟨_, H⟩ := ih
    exact ⟨_, H.decl <| .induct h1 (VInductDecl.generatedWF ⟨_, H⟩ h1) h2.to_addInduct⟩
