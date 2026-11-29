import Lean4Lean.Theory.Typing.Labelled.EnvIota
import Lean4Lean.Theory.Typing.Labelled.BlockSpecs

/-!
# The iota rules of a block that eliminates only into `Prop`

Its motives end in `Prop`, so the motive's application under an iota rule's binders is a
proposition, and the rule's type is a Π-type into it (`iotaRule_type_sort_zero`): every such rule
is `IsPropRule` at every level, by sort uniqueness (`VEnv.WF.isPropRule_of_not_large`).
-/

namespace Lean4Lean
open VExpr Labelled

namespace VEnv

section
variable (hq : QuotSound)
include hq

/-- **The iota rules of a block that eliminates only into `Prop` are `IsPropRule`**, at every
level, in every model of a well-formed environment. -/
theorem WF.isPropRule_of_not_large {env : VEnv} (hwf : env.WF) (M : LModel) (hM : M.env = env)
    {s d t} (hs : env.inducts s = some (d, t)) (hl : ¬d.LargeElim) {df : VDefEq}
    (hdf : df ∈ d.iotaRules) {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF M.U) :
    @IsPropRule M df ls := by
  obtain ⟨_, h⟩ := hwf
  obtain ⟨_, _, _, h₀, hdW, hgW, hadd, hle⟩ := h.inducts_gen hs
  obtain ⟨envT, envC, envR, hT, hC, hR, hB⟩ := VEnv.addInduct_cases hadd
  obtain ⟨_, hTc⟩ := h₀.addConstList (fun p hp => by
    obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hp
    exact (hdW.types T hT).1) hT
  obtain ⟨_, hCc⟩ := hTc.addConstList (fun p hp => by
    obtain ⟨⟨j', c⟩, hjc, rfl⟩ := List.mem_map.1 hp
    obtain ⟨T, hT', hc'⟩ := VInductDecl.mem_ctors_iff.1 hjc
    exact ((hdW.ctors envT hT T (List.mem_append_left _ (List.mem_of_getElem? hT'))).2 c hc').type)
    hC
  obtain ⟨_, hRc⟩ := hCc.addConstList (hgW envT envC envR hT hC hR).1 hR
  have hleR : envR ≤ env := VEnv.addDefEqList_le.trans ((VEnv.addBlock_le hB).trans hle)
  have hdfW := (hgW envT envC envR hT hC hR).2 _ hdf
  obtain ⟨q, j, c, hq', rfl⟩ := VInductDecl.mem_iotaRules hdf
  obtain ⟨Tj, hTj, hc⟩ := VInductDecl.mem_allCtors_iff.1 (List.mem_of_getElem? hq')
  have hlen := ((hdW.ctors envT hT Tj (List.mem_of_getElem? hTj)).2 c hc).indices.1
  have hu : (d.iotaRule d.recLevels d.motiveLevel (VLevel.params d.recUVars) q j c).uvars =
      d.uvars := by
    simp [VInductDecl.iotaRule, VInductDecl.recUVars_of_not_large hl]
  have hdfR := hdfW.2
  rw [hu] at hdfR
  obtain ⟨w, hw, hw0⟩ := iotaRule_type_sort_zero (VEnv.WF.ordered ⟨_, hRc⟩)
    (WF.typingInv_of_rules hq ⟨_, hRc⟩ d.uvars) hl hTj hlen hdfR
  intro u hu'
  have hw' := (hw.instL hls).mono (hM ▸ hleR)
  have e := WF.sort_uniq_of_rules hq ⟨_, h⟩ M.U (Γ := []) trivial (hM ▸ hu')
    (hM ▸ hw')
  have e0 : w.inst ls ≈ VLevel.zero := VLevel.inst_congr_l (ls := ls) hw0
  exact VLevel.equiv_def'.2 ((VLevel.equiv_def'.1 e).trans (VLevel.equiv_def'.1 e0))

end

end VEnv

end Lean4Lean
