import Lean4Lean.Theory.Typing.Labelled.EnvRules

/-!
# The iota rules the model proves, at every well-formed environment

An iota rule is sound when it is `IotaCovered` (`IsC1Iota`, `IsPropRule`, `IsAuxIota` or
`IsEtaIota`). Under the remaining hypotheses:

- a rule typed at a sort `≈ zero` is `IsPropRule`, by sort uniqueness (`WF.isPropRule_iff`);
- at a chain's model, an iota rule of one of a block's own types, when the block eliminates into
  every sort, is `IsC1Iota` at a constructor of an informative instance that is not a
  structure's with η, and at the one constructor of a proposition instance whose fields are
  proofs or indices (`WF'.isC1Iota`). `RecSpec`, the table's and the type formers' absence at the
  recursor and the constructor (`WF'.block_names`), and the proofs' sorts in the rule's context
  (`iotaCtx_field_sort`, `WF'.propIotaClass`) are theorems.
-/

namespace Lean4Lean
open VExpr Labelled

namespace Labelled
variable [LModel]

/-- **A field of an iota rule's context lives in its declared sort there**: its type over the
parameters and the earlier fields, weakened past the motives and minor premises and the later
fields. -/
theorem iotaCtx_field_sort {rn d j Tj} (hr : RecSpec rn d j Tj) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) {q : Nat} {c : VConstructor}
    (hq : d.allCtors[q]? = some (j, c)) {k : Nat} {f : VField} (hk : c.fields[k]? = some f) :
    ∃ A, Lookup ((iotaCtx d c).map (·.instL ls)).reverse (c.fields.length - 1 - k) A ∧
      ((iotaCtx d c).map (·.instL ls)).reverse ⊢ A :
        .sort (f.level.inst (d.recLevels.map (·.inst ls))) :=
  iotaCtx_field_sort_env henv hls hk (hr.1.fieldTy hq hk)

end Labelled

namespace VEnv

section
variable (hq : QuotSound)
include hq

/-- Sort uniqueness at every well-formed environment. -/
theorem WF.sort_uniq_of_rules {env : VEnv} (hwf : env.WF) (U : Nat) {Γ : List VExpr}
    {X : VExpr} {u v : VLevel} (hΓ : OnCtx Γ (env.IsType U)) (h1 : env.HasType U Γ X (.sort u))
    (h2 : env.HasType U Γ X (.sort v)) : u ≈ v :=
  let ⟨_, h⟩ := hwf
  HasType.sort_uniq_labelled (VEnv.WF.ordered ⟨_, h⟩) _ h.table_unfold
    (h.goodChain hq |>.labelledSound hq U)
    (@IndFacts.of_wf (chainModel h U) ⟨_, h⟩) hΓ h1 h2

/-- **A rule is `IsPropRule` exactly when it is typed at a sort `≈ zero`**, in every model of a
well-formed environment. -/
theorem WF.isPropRule_iff {env : VEnv} (hwf : env.WF) (M : LModel) (hM : M.env = env)
    {df : VDefEq} {ls : List VLevel} {u : VLevel}
    (hT : M.env.HasType M.U [] (df.type.instL ls) (.sort u)) :
    @IsPropRule M df ls ↔ u ≈ .zero := by
  refine ⟨fun hp => hp u hT, fun h0 v hv => ?_⟩
  have e := hwf.sort_uniq_of_rules hq M.U (Γ := []) trivial (hM ▸ hv) (hM ▸ hT)
  exact VLevel.equiv_def'.2 ((VLevel.equiv_def'.1 e).trans (VLevel.equiv_def'.1 h0))

/-- **The proposition-instance class from its fields**: the proofs' types have only sorts
`≈ zero` in the iota rule's context, by sort uniqueness at their declared sort. -/
theorem WF'.propIotaClass {ds : List VDecl} {env : VEnv} (h : WF' ds env) (U : Nat)
    {s d t j Tj} {q : Nat} {c} {ls : List VLevel} (hs : env.inducts s = some (d, t)) (hlarge : d.LargeElim)
    (hj : d.types[j]? = some Tj) (hq' : d.allCtors[q]? = some (j, c))
    (hls : ∀ l ∈ ls, l.WF U)
    (hrel : (Univ.mk (d.level.inst (d.recLevels.map (·.inst ls)))).rel = false)
    (h1 : d.allCtors = [(j, c)])
    (hkind : ∀ k f, c.fields[k]? = some f → @FieldKind (chainModel h U) d Tj ls c k f) :
    @PropIotaClass (chainModel h U) d j Tj ls c := by
  letI := chainModel h U
  have hwf : env.WF := ⟨_, h⟩
  have hr : RecSpec (d.recName j) d j Tj :=
    hwf.recSpec_of_rules hq hs hlarge hj _ rfl
  have hLS : @LabelledSound (chainModel h U) :=
    (h.goodChain hq).labelledSound hq U
  refine ⟨hrel, h1, hkind, fun hlen => ?_,
    fun k f A hf h0 hlk => ?_⟩
  · haveI := hLS
    have hargs := hr.1.args hq' hls hlen
    exact teleSem_of_env (LabelledSound.soundOn fun hs ht hc => h.ctor_of_rules hq U hs ht hc)
      hwf.ordered (hr.ctx' hls hq') (hr.tele' hls)
      hargs.1 hargs.2.2
  obtain ⟨A', hlk', hA'⟩ := iotaCtx_field_sort hr hls hq' hf
  cases hlk.uniq hlk'
  exact ⟨_, h0, (hA'.sound (hr.ctx' hls hq')).ty.typedAt⟩

/-- **The iota rules `IsC1Iota` covers**, at a chain's model: of one of a block's own types, when
the block eliminates into every sort, at a constructor of an informative instance that is not a
structure's with η, or at the one constructor of a proposition instance whose fields are proofs or
indices (`FieldKind`). -/
theorem WF'.isC1Iota {ds : List VDecl} {env : VEnv} (h : WF' ds env) (U : Nat) {s d t j Tj q c}
    {ls : List VLevel} (hs : env.inducts s = some (d, t)) (hlarge : d.LargeElim)
    (hj : d.types[j]? = some Tj) (hq' : d.allCtors[q]? = some (j, c))
    (hls : ∀ l ∈ ls, l.WF U)
    (hcase : (Univ.mk (d.level.inst (d.recLevels.map (·.inst ls)))).rel = true ∧
        ¬(Tj.ctors.length = 1 ∧ Tj.indices = [] ∧ d.isRec = false) ∨
      (Univ.mk (d.level.inst (d.recLevels.map (·.inst ls)))).rel = false ∧
        d.allCtors = [(j, c)] ∧
        ∀ k f, c.fields[k]? = some f → @FieldKind (chainModel h U) d Tj ls c k f) :
    @IsC1Iota (chainModel h U)
      (d.iotaRule d.recLevels d.motiveLevel (VLevel.params d.recUVars) q j c) ls := by
  letI := chainModel h U
  have hwf : env.WF := ⟨_, h⟩
  have hr : RecSpec (d.recName j) d j Tj :=
    hwf.recSpec_of_rules hq hs hlarge hj _ rfl
  have hj' : d.allTypes[j]? = some Tj := VInductDecl.allTypes_getElem?_of_types hj
  have hrn := h.block_names hs (n := d.recName j)
    (List.mem_map.2 ⟨_, List.mem_append_right _ (VInductDecl.recConst_mem hj'), rfl⟩)
  have hcm : (j, c) ∈ d.ctors := by
    exact List.mem_of_getElem? (VInductDecl.ctors_getElem?_of_allCtors hq' (List.getElem?_eq_some_iff.1 hj).1)
  have hcn := h.block_names hs (n := c.name)
    (List.mem_map.2 ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨_, hcm, rfl⟩), rfl⟩)
  refine ⟨_, d, j, Tj, q, c, hr, hq', rfl, hrn.2, hrn.1, hcn.2, hcn.1, ?_⟩
  refine hcase.imp (fun ⟨hrel, hne⟩ => ⟨hrel, fun ⟨d', t', T', c', hcs', h1, h2, h3⟩ => ?_⟩)
    fun ⟨hrel, h1, hkind⟩ =>
      h.propIotaClass hq U hs hlarge hj hq' hls hrel h1 hkind
  obtain ⟨rfl, -, rfl, -⟩ := (hr.1.ctors hq').2 hcs'.1
  exact hne ⟨h1, h2, h3⟩

end

end VEnv
end Lean4Lean
