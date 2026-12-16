import Lean4Lean.Theory.Typing.Labelled.RecSpecsAux

/-!
# Every iota rule of a well-formed environment, classified

Each iota rule of a recorded block, at every level, is `IotaCovered` (sound in the model;
`VEnv.WF'.iota_classify`), given the rule hypotheses: the auxiliary types' rules are `IsAuxIota`,
or `IsEtaIota` when their head constructor is an η-structure's (`VEnv.WF'.isAuxIota`), an own
η-structure's at an informative instance are `IsEtaIota`, a proposition instance's are `IsC1Iota`
at `FieldKind`, and a block that eliminates only into `Prop` has `IsPropRule` rules
(`WF.isPropRule_of_not_large`). The
same classification, without the hypotheses, is `blockIota`, which the chain's facts use.
-/

namespace Lean4Lean
open VExpr Labelled

namespace VEnv

section
variable (hq : QuotSound)
include hq

/-- **An auxiliary type's iota rule is `IsAuxIota`**, at a chain's model, when its head
constructor is not a structure's with η, and `IsEtaIota` when it is: `RecSpecA`, the names'
absence from the table and the type formers, the head's semantic facts from the model's soundness,
and the head's projections allowed. -/
theorem WF'.isAuxIota {ds : List VDecl} {env : VEnv} (h : WF' ds env) (U : Nat) {s d t j Tj q c}
    {ls : List VLevel} (hs : env.inducts s = some (d, t)) (hlarge : d.LargeElim)
    (hj : d.allTypes[j]? = some Tj) (hjt : d.types.length ≤ j)
    (hq' : d.allCtors[q]? = some (j, c)) (hls : ∀ l ∈ ls, l.WF U) :
    @IsAuxIota (chainModel h U)
      (d.iotaRule d.recLevels d.motiveLevel (VLevel.params d.recUVars) q j c) ls ∨
    @IsEtaIota (chainModel h U)
      (d.iotaRule d.recLevels d.motiveLevel (VLevel.params d.recUVars) q j c) ls := by
  have hLS : @LabelledSound (chainModel h U) :=
    (h.goodChain hq).labelledSound hq U
  letI := chainModel h U
  have hwf : env.WF := ⟨_, h⟩
  have hr : RecSpecA (d.recName j) d j Tj :=
    hwf.recSpecA_of_rules hq hs hlarge hj hjt _ rfl
  have hrn := h.block_names hs (n := d.recName j)
    (List.mem_map.2 ⟨_, List.mem_append_right _ (VInductDecl.recConst_mem hj), rfl⟩)
  obtain ⟨dH, tH, TH, cH, hcs, hH⟩ := hr.1.head hq'
  have hcm : (tH, cH) ∈ dH.ctors := VInductDecl.mem_ctors_iff.2 ⟨_, hcs.1.ind.type, hcs.1.mem⟩
  have hcn := h.block_names hcs.1.ind.inducts (n := c.name)
    (List.mem_map.2 ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨_, hcm, rfl⟩), by
      simp [hcs.1.name]⟩)
  suffices HS : ls.length = d.recUVars → ∀ {dH' tH' TH' cH'}, CtorSpec c.name dH' tH' TH' cH' →
      HeadSem d Tj c ls dH' cH' by
    by_cases hη : TH.ctors.length = 1 ∧ TH.indices = [] ∧ dH.isRec = false
    · refine .inr ⟨_, d, j, Tj, q, c, .inr hr, hq', rfl, hrn.2, hrn.1, hcn.2, hcn.1,
        hr.1.rel hls, ⟨dH, tH, TH, cH, hcs, hη⟩, fun {dH' tH' TH' cH'} hcs' k hk => ?_,
        fun _ => HS⟩
      obtain ⟨_, env₀, _, -, hdW, -, -, -⟩ := h.inducts_gen hs
      have hlen' : (padL d.recUVars ls).length = d.recUVars := padL_length
      have := headProjAllowed_aux hdW hlarge hr.1 hj hjt hq' (padL_wf hls) hlen' hcs' k hk
      rwa [recLevels_padL] at this
    · refine .inl ⟨_, d, j, Tj, q, c, hr, hq', rfl, hrn.2, hrn.1, hcn.2, hcn.1,
        fun ⟨d', t', T', c', hcs', h1, h2, h3⟩ => ?_, HS⟩
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hcs.unique hcs'
      exact hη ⟨h1, h2, h3⟩
  intro hlen dH' tH' TH' cH' hcs'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hcs.unique hcs'
  haveI := hLS
  obtain ⟨hlsH, -, -, -, hcargs, -, -⟩ := hH hls hlen
  have hΓ := RecSpecG.ctx' (.inr hr) hls hq'
  have hTs : ⊢ (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls)))).reverse :=
    hcs.tele' hlsH
  -- an entry and its context
  have hentry : ∀ r (hr : r < (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls)))).length),
      ⊢ teleCtx (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls)))) r ∧
      ∃ u, teleCtx (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls)))) r ⊢
        teleEntry (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls)))) r : .sort u := by
    intro r hr
    have e := List.take_append_drop r (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls))))
    rw [List.drop_eq_getElem_cons hr] at e
    have hT := hTs; rw [← e] at hT
    have hte : teleEntry (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls)))) r =
        (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls))))[r] := by
      simp [teleEntry, List.getElem?_eq_getElem hr]
    rw [hte]
    refine ⟨?_, tele_entry hT⟩
    have : ⊢ ((ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls)))).drop (r + 1)).reverse ++
        (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls))))[r] ::
        teleCtx (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls)))) r := by
      simpa only [List.reverse_append, List.reverse_cons, List.append_assoc,
        List.singleton_append, teleCtx] using hT
    exact (onCtx_append_right this).1
  -- an entry at the arguments before it
  have htyped : ∀ r (hr : r < (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls)))).length),
      ∃ u, ((iotaCtx d c).map (·.instL ls)).reverse ⊢
        (teleEntry (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls)))) r).subst
          (Subst.dflt.consList ((iotaHeadArgs d Tj c ls).take r)) : .sort u := by
    intro r hr
    obtain ⟨-, u, hA⟩ := hentry r hr
    exact ⟨u, hA.Lsubst hΓ (ArgsEq.prefix hcargs (Nat.le_of_lt hr))⟩
  refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · have hal := hcargs.1
    have hdf := SubstEq.getElemDF' (Δ := []) _ rfl (by rw [List.append_nil]; exact hcargs.2.2)
      hal hal r (by omega) (by omega) hr
    have hte : teleEntry (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls)))) r =
        (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls))))[r] := by
      simp [teleEntry, List.getElem?_eq_getElem hr]
    rw [hte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact (hdf.sound hΓ).ty
  · obtain ⟨u, hA⟩ := htyped r hr
    exact ((hA.sound hΓ).ty.isTypeAt hA).1
  · obtain ⟨hctx, u, hA⟩ := hentry r hr
    exact (hA.sound hctx).pin

/-- **Every iota rule is covered**, at a chain's model and every level. -/
theorem WF'.iota_classify {ds : List VDecl} {env : VEnv} (h : WF' ds env) (U : Nat) {s d t df}
    {ls : List VLevel} (hs : env.inducts s = some (d, t)) (hdf : df ∈ d.iotaRules)
    (hls : ∀ l ∈ ls, l.WF U) :
    @IotaCovered (chainModel h U) df ls := by
  have hdf' := hdf
  obtain ⟨q, j, c, hq', rfl⟩ := VInductDecl.mem_iotaRules hdf
  by_cases hl : ¬d.LargeElim
  · exact .inr (.inl (WF.isPropRule_of_not_large hq ⟨_, h⟩ (chainModel h U) rfl hs hl
      hdf' hls))
  replace hl : d.LargeElim := Decidable.of_not_not hl
  letI := chainModel h U
  have hjA : j < d.allTypes.length := by
    obtain ⟨T', hT', -⟩ := VInductDecl.mem_allCtors_iff.1 (List.mem_of_getElem? hq')
    exact (List.getElem?_eq_some_iff.1 hT').1
  by_cases hjt : ¬j < d.types.length
  · -- an auxiliary type's: through its head constructor
    have hj : d.allTypes[j]? = some d.allTypes[j] := List.getElem?_eq_getElem hjA
    generalize d.allTypes[j] = Tj at hj
    have hr : RecSpecA (d.recName j) d j Tj :=
      (VEnv.WF.recSpecA_of_rules hq ⟨_, h⟩ hs hl hj (by omega) _ rfl)
    exact .inr (.inr (h.isAuxIota hq U hs hl hj (by omega) hq' hls))
  replace hjt : j < d.types.length := by omega
  have hj : d.types[j]? = some d.types[j] := List.getElem?_eq_getElem hjt
  generalize d.types[j] = Tj at hj
  have hcm : c ∈ Tj.ctors := by
    obtain ⟨T', hT', hcm⟩ := VInductDecl.mem_allCtors_iff.1 (List.mem_of_getElem? hq')
    rw [VInductDecl.allTypes_getElem?_of_types hj] at hT'
    cases hT'; exact hcm
  have hcs := WF.ctorSpec_of_rules hq ⟨_, h⟩ U
    (VEnv.WF.inducts_getElem ⟨_, h⟩ hs hj) hj hcm (chainModel h U) rfl rfl
  cases hrel : (Univ.mk (d.level.inst (d.recLevels.map (·.inst ls)))).rel
  · -- a proposition instance: one type with one constructor
    obtain ⟨_, env₀, _, h₀, hdW, -, hadd, hle⟩ := h.inducts_gen hs
    obtain ⟨envT, envC, envR, hT, hC, hR, hB⟩ := VEnv.addInduct_cases hadd
    obtain ⟨_, hTc⟩ := h₀.addConstList (fun p hp => by
      obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hp
      exact (hdW.types T hT).1) hT
    have hleT : envT ≤ env := (VEnv.addConstList_le hC).trans <| (VEnv.addConstList_le hR).trans <|
      VEnv.addDefEqList_le.trans ((VEnv.addBlock_le hB).trans hle)
    rcases hdW.largeElim hl with hnz | ⟨T, hT1, haux, hc⟩
    · rw [hnz.rel_inst] at hrel; cases hrel
    have hj0 := hj
    rw [hT1] at hj0
    obtain rfl : j = 0 := by cases j <;> simp at hj0 ⊢
    obtain rfl : T = Tj := by simpa using hj0
    have hall : d.allCtors = T.ctors.map (0, ·) := by
      rw [VInductDecl.allCtors_of_aux haux]
      simp [VInductDecl.ctors, hT1]
    rcases hc with hc | ⟨c', hc, hfk⟩
    · simp [hc] at hcm
    simp only [hc, List.mem_singleton] at hcm
    subst hcm
    have hs1 : d.allCtors = [(0, c)] := by rw [hall, hc]; rfl
    refine .inl (h.isC1Iota hq U hs hl hj hq' hls (.inr ⟨hrel, hs1, ?_⟩))
    intro k f hf
    cases h0 : (f.level.inst (d.recLevels.map (·.inst ls))).isZero
    · have hnz : ¬f.level ≈ .zero := fun e => by
        have := VLevel.inst_congr_l (ls := d.recLevels.map (·.inst ls)) e
        rw [VLevel.isZero_iff.2 this] at h0; cases h0
      obtain ⟨i, hi'⟩ := idxOfBVar_of_mem (hfk k f (by rwa [List.getOpt_eq_getElem?]) hnz)
      obtain ⟨u, D⟩ := fieldKind_of_block hdW hT (VEnv.WF.ordered ⟨_, hTc⟩)
        (WF.typingInv_of_rules hq ⟨_, hTc⟩) hj (by rw [hc]; simp) hf hi'
      exact .inr ⟨i, u, hi', D.mono hleT⟩
    · exact .inl (VLevel.isZero_iff.1 h0)
  · by_cases hη : Tj.ctors.length = 1 ∧ Tj.indices = [] ∧ d.isRec = false
    · -- a structure with η
      have hr : RecSpec (d.recName j) d j Tj :=
        VEnv.WF.recSpec_of_rules hq ⟨_, h⟩ hs hl hj _ rfl
      have hj' : d.allTypes[j]? = some Tj := VInductDecl.allTypes_getElem?_of_types hj
      have hrn := h.block_names hs (n := d.recName j)
        (List.mem_map.2 ⟨_, List.mem_append_right _ (VInductDecl.recConst_mem hj'), rfl⟩)
      have hcm' : (j, c) ∈ d.ctors :=
        List.mem_of_getElem? (VInductDecl.ctors_getElem?_of_allCtors hq'
          (List.getElem?_eq_some_iff.1 hj).1)
      have hcn := h.block_names hs (n := c.name)
        (List.mem_map.2 ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨_, hcm', rfl⟩), rfl⟩)
      obtain ⟨_, env₀, _, -, hdW, -, -, -⟩ := h.inducts_gen hs
      exact .inr (.inr (.inr ⟨_, d, j, Tj, q, c, .inl hr, hq', rfl, hrn.2, hrn.1, hcn.2, hcn.1,
        hrel, ⟨d, j, Tj, c, hcs, hη⟩, headProjAllowed_own hdW hl hr hj hcs hη,
        fun h' => absurd hr.1 h'.1.notOwn⟩))
    · exact .inl (h.isC1Iota hq U hs hl hj hq' hls (.inl ⟨hrel, hη⟩))

end

end VEnv

end Lean4Lean
