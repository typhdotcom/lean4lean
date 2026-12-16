import Lean4Lean.Theory.Typing.Labelled.TeleDom

/-!
# The iota rules of an auxiliary type's recursor

An auxiliary type's constructor is the earlier type's, at the occurrence's levels and parameters
(`RecSpecA0.head`); its recursor's iota rule's left side applies the recursor to that constructor
at the fields (`iotaArgsA`). From left to right (`iota_toA`) the major premise's constructor shape
fixes the field labels as for a block's own type, through the head (`RecSpecG.lab_pair`).
-/

namespace Lean4Lean.Labelled
set_option linter.unusedSectionVars false
open VExpr
variable [LModel]

/-- **An auxiliary type's iota rule, from left to right, under its binders.** -/
theorem iota_toA {rn d j Tj} (hrA : RecSpecA rn d j Tj) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.recUVars)
    (hδ : LModel.δ rn = none) (hi : LModel.env.inducts rn = none) {q : Nat} {c : VConstructor}
    (hq : d.allCtors[q]? = some (j, c)) (hcδ : LModel.δ c.name = none)
    (hci : LModel.env.inducts c.name = none) {Δ σ ρ}
    (hAdm : Adm Δ ((iotaCtx d c).map (·.instL ls)).reverse σ ρ) {m : TShape}
    (h : Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse
      (.appN (.const rn ls) (iotaArgsA d Tj c ls)) σ ρ m) :
    Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse ((iotaBody d q c).instL ls) σ ρ m := by
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have hargs := hrA.1.args hq hls hlen
  have hlA := hargs.1
  have hrG : RecSpecG rn d j Tj := .inr hrA
  obtain ⟨c₀, xs, -, hxsW, hxsI, hc₀, hle₀⟩ := spine_invI (recOut_curriedOut hrG hls)
    (recOut_compat hrG hls) (hrG.tele' hls) hΔ W (recConst_base hrG hls hΔ hδ hi) _
    (Nat.le_of_eq hlA) (by rw [hlA, List.take_of_length_le (Nat.le_refl _)]; exact hargs) h
  rw [hlA, List.drop_length] at hc₀
  rcases hc₀ with hb | ⟨hpA, q', c', fs, hW, hI⟩
  · exact Interp.of_bot (TShape.le_bot hΔ hb hle₀)
  -- the major premise and its approximant
  unfold iotaArgsA at hxsI
  obtain ⟨xs₀, x, rfl, hxs₀I, hxI⟩ := Forall₂.append_single_inv_left hxsI
  obtain ⟨dH, tH, TH, cH, hc, hH⟩ := hrA.1.head hq
  obtain ⟨hlsH, hlenH, -, hpH, hcargs, -, -⟩ := hH hls hlen
  have hlsR : ∀ l ∈ d.recLevels.map (·.inst ls), l.WF LModel.U := by
    intro l hl; obtain ⟨l₀, -, rfl⟩ := List.mem_map.1 hl; exact VLevel.WF.inst hls
  have hlenR : (d.recLevels.map (·.inst ls)).length = d.uvars := by
    simp [VInductDecl.recLevels_length]
  have hlCA := hcargs.1
  obtain ⟨c₁, ys, -, -, hysI, hc₁, hle₁⟩ := spine_invI (hc.curriedOut hlsH hlenH _)
    (hc.curriedOut_compat hlsH hlenH _) (hc.tele' hlsH) hΔ W (ctorConst_base hc hcδ hci) _
    (Nat.le_of_eq hlCA) (by rw [hlCA, List.take_of_length_le (Nat.le_refl _)]; exact hcargs) hxI
  rw [hlCA, List.drop_length] at hc₁
  have hctxlen : ((iotaCtx d c).map (·.instL ls)).reverse.length = recNB d + c.fields.length := by
    simp [iotaCtx, length_recBinders]; omega
  have hl₀ : recNB d ≤ xs₀.length := by
    have := Lean4Lean.List.Forall₂.length_eq hxs₀I; simp [bvars] at this; omega
  have htx : (xs₀ ++ [x]).take (recNB d) = xs₀.take (recNB d) :=
    List.take_append_of_le_length hl₀
  have hI₀ : List.Forall₂ (fun a x => Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse a σ ρ x)
      (bvars (recNB d) c.fields.length) ((xs₀ ++ [x]).take (recNB d)) := by
    rw [htx]
    have := Forall₂.take' (recNB d) hxs₀I
    rwa [List.take_append_of_le_length (by simp [bvars]),
      List.take_of_length_le (by simp [bvars])] at this
  obtain ⟨hq', hW⟩ := hW
  have hlast : (xs₀ ++ [x]).getLast?.getD TShape.bot = x := by simp
  have hHtake : (iotaHeadArgs d Tj c ls).take dH.params.length =
      headPs Tj (d.recLevels.map (·.inst ls))
        (bvars d.params.length (d.allTypes.length + d.allCtors.length + c.fields.length)) := by
    unfold iotaHeadArgs
    rw [List.take_append_of_le_length (by rw [hpH]; exact Nat.le_refl _),
      List.take_of_length_le (by rw [hpH]; exact Nat.le_refl _)]
  have hHdrop : (iotaHeadArgs d Tj c ls).drop dH.params.length = bvars c.fields.length 0 := by
    unfold iotaHeadArgs
    rw [List.drop_append_of_le_length (by rw [hpH]; exact Nat.le_refl _),
      List.drop_of_length_le (by rw [hpH]; exact Nat.le_refl _)]
    simp [hpH]
  have hAtake : (iotaArgsA d Tj c ls).take (recNB d) = bvars (recNB d) c.fields.length := by
    unfold iotaArgsA
    rw [List.append_assoc, List.take_append_of_le_length (by simp [bvars])]
    exact List.take_of_length_le (by simp [bvars])
  have hAtakeP : (iotaArgsA d Tj c ls).take d.params.length =
      bvars d.params.length (d.allTypes.length + d.allCtors.length + c.fields.length) := by
    have hn : d.params.length ≤ recNB d := by simp [recNB]; omega
    rw [show (iotaArgsA d Tj c ls).take d.params.length =
        ((iotaArgsA d Tj c ls).take (recNB d)).take d.params.length by
          rw [List.take_take, Nat.min_eq_left hn], hAtake,
      show recNB d = d.params.length + (d.allTypes.length + d.allCtors.length) by simp [recNB]; omega,
      ← VExpr.bvars_append, List.take_append_of_le_length (by simp [bvars])]
    rw [List.take_of_length_le (by simp [bvars])]
  have htk : ((iotaHeadArgs d Tj c ls).map (·.subst σ)).take dH.params.length =
      headPs Tj (d.recLevels.map (·.inst ls))
        (((iotaArgsA d Tj c ls).map (·.subst σ)).take d.params.length) := by
    rw [← List.map_take, hHtake, headPs_subst, ← List.map_take, hAtakeP]
  have hagree : ∀ i < ((iotaCtx d c).map (·.instL ls)).reverse.length,
      iotaStage d ((iotaArgsA d Tj c ls).map (·.subst σ))
        (((iotaHeadArgs d Tj c ls).map (·.subst σ)).drop dH.params.length) i = σ i := by
    intro i hi
    simp only [iotaStage]
    rw [← List.map_take, ← List.map_drop, hAtake, hHdrop, ← List.map_append,
      show bvars (recNB d) c.fields.length ++ bvars c.fields.length 0 =
        bvars (recNB d + c.fields.length) 0 by simpa using VExpr.bvars_append (recNB d) c.fields.length 0]
    exact consList_bvars_map (by omega)
  have hyl : (ys.drop dH.params.length).length = c.fields.length := by
    have := Lean4Lean.List.Forall₂.length_eq (Forall₂.drop dH.params.length hysI)
    rw [← this, hHdrop]; simp [bvars]
  have hpl := recNB_le (d := d) (j := j) (Tj := Tj) (ls := ls)
  have hlp : (((iotaArgsA d Tj c ls).map (·.subst σ)).take d.params.length).length =
      d.params.length := by
    rw [List.length_take, hpA.1]; simp [recNB] at hpl ⊢; omega
  obtain hAE | ⟨hrel, -⟩ : (_ ∨ _) ∨ _ :=
    hW.elim (fun h => .inl (.inl h)) (fun h => h.elim .inr (fun h => .inl (.inr h)))
  case inr => rw [hrA.1.rel hls] at hrel; cases hrel
  rw [hlast] at *
  obtain ⟨hrelT, rfl, rfl, hst', hfsl⟩ :
      (Univ.mk (d.level.inst (d.recLevels.map (·.inst ls)))).rel = true ∧ q = q' ∧ c = c' ∧
      SubstEq Δ (iotaStage d ((iotaArgsA d Tj c ls).map (·.subst σ)) fs) σ
        ((iotaCtx d c).map (·.instL ls)).reverse ∧
      List.Forall₂ (TShape.LE Δ) (padSlots c.fields.length (fieldSlots x))
        (ys.drop dH.params.length) := by
    have hfsl₀ := padSlots_fieldSlots_le_ys hΔ hyl hle₁ hc₁
    refine ⟨hAE.elim (·.1) (·.1), ?_⟩
    rcases hAE with hA | hE
    · obtain ⟨hrelT, -, kK, lsK, psK, flK, fvK, hxl, hcl⟩ := hA
      rcases hc₁ with hb | ⟨-, k₀, ls₀, ps₀, fl₀, fv₀, rfl, hK₀, -, hfv₀⟩
      · have := TShape.le_bot hΔ hb hle₁; rw [hxl] at this; cases this
      rcases TShape.le_ctor hΔ hle₁ with hb | ⟨k', ls', ps', fl', fv', hxe, hKlab, hfvle⟩
      · rw [hxl] at hb; cases hb
      have e := congrArg TShape.ctorLabels (hxl.symm.trans hxe)
      simp only [TShape.ctorLabels, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨hn, rfl, rfl, rfl⟩ := e
      obtain ⟨hqq, hcc⟩ := hrG.name_inj hq hq' hn.symm
      subst q' c'
      have hchain := (hcl.symm hΔ).trans hΔ (hKlab.trans hΔ hK₀)
      rw [htk] at hchain
      obtain ⟨hf1, hf2, W'⟩ := hrG.lab_pair hls hq hΔ hlp hlp (params_substEq hpA).left hchain
      exact ⟨rfl, rfl, (hrG.iotaStage_substEq hls hq hpA W' hf1 hf2).congr_right hagree,
        hfsl₀⟩
    · obtain ⟨-, heE, hpaE, eE, heE', hclE⟩ := hE
      obtain ⟨hqq, hcc⟩ := hrG.eta_unique hq' hq heE
      subst q' c'
      obtain ⟨dH', tH', TH', cH', hcH', h1, hTI, hIS, hTjI, hflH, -, -, hP⟩ :=
        hrG.eta_head hls hq heE
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hc.unique hcH'
      obtain ⟨hPl, -, WP⟩ := hP hΔ hpA
      obtain ⟨e₀, e₀', he₀, he₀', u₀, hS₀, hX⟩ := hrG.major_defeq hls hTjI hΔ hpA
      have hlastT : ((iotaArgsA d Tj c ls).map (·.subst σ)).getLast? =
          some (.appN (.const c.name (headLvls Tj (d.recLevels.map (·.inst ls))))
            ((iotaHeadArgs d Tj c ls).map (·.subst σ))) := by
        unfold iotaArgsA; simp [subst_appN, VExpr.subst]
      cases heE'.symm.trans hlastT; cases he₀.symm.trans hlastT; cases he₀'.symm.trans hlastT
      have hsplitC : (iotaHeadArgs d Tj c ls).map (·.subst σ) =
          ((iotaHeadArgs d Tj c ls).map (·.subst σ)).take dH.params.length ++
            ((iotaHeadArgs d Tj c ls).map (·.subst σ)).drop dH.params.length :=
        (List.take_append_drop ..).symm
      have Wf : SubstEq Δ (Subst.dflt.consList
          (((iotaHeadArgs d Tj c ls).map (·.subst σ)).take dH.params.length ++
            ((iotaHeadArgs d Tj c ls).map (·.subst σ)).drop dH.params.length))
          (Subst.dflt.consList
          (((iotaHeadArgs d Tj c ls).map (·.subst σ)).take dH.params.length ++
            ((iotaHeadArgs d Tj c ls).map (·.subst σ)).drop dH.params.length))
          (ctorTele dH cH (headLvls Tj (d.recLevels.map (·.inst ls)))) := by
        rw [← hsplitC]; exact (hcargs.subst hΔ W).2.2
      rw [hsplitC, htk] at hX hclE
      rw [htk] at Wf
      have hFl : (((iotaHeadArgs d Tj c ls).map (·.subst σ)).drop dH.params.length).length =
          cH.fields.length := by rw [← List.map_drop, List.length_map, hHdrop]; simp [bvars, hflH]
      have hpm := hIS.projs_mk h1 hlsH hlenH hTI hc hΔ hPl hFl WP Wf hX (hpaE hc)
      rw [hflH] at hpm
      have hchain := (hclE.symm hΔ).trans hΔ hpm
      obtain ⟨hf1, hf2, W'⟩ := hrG.lab_pair hls hq hΔ hlp hlp (params_substEq hpA).left hchain
      exact ⟨rfl, rfl, (hrG.iotaStage_substEq hls hq hpA W' hf1 hf2).congr_right hagree,
        hfsl₀⟩
  have hsrc : fieldSrc d ls c = none := by simp [fieldSrc, hrelT]
  obtain ⟨B, hB⟩ := hrG.body' hls hq
  have hI' := hI.stage hΔ (hrG.ctx' hls hq) hB hst'
  have hle₂ : List.Forall₂ (TShape.LE Δ)
      ((xs₀ ++ [x]).take (recNB d) ++ padSlots c.fields.length (fieldSlots x))
      ((xs₀ ++ [x]).take (recNB d) ++ ys.drop dH.params.length) := by
    exact Forall₂.append' (Forall₂.of_refl fun z hz => .refl (hxsW z (List.mem_of_mem_take hz)))
      hfsl
  have hI₂ : List.Forall₂ (fun a x => Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse a σ ρ x)
      (bvars (recNB d + c.fields.length) 0)
      ((xs₀ ++ [x]).take (recNB d) ++ ys.drop dH.params.length) := by
    rw [← show bvars (recNB d) c.fields.length ++ bvars c.fields.length 0 =
        bvars (recNB d + c.fields.length) 0 by simpa using VExpr.bvars_append (recNB d) c.fields.length 0,
      htx]
    refine Forall₂.append' ?_ ?_
    · have := Forall₂.take' (recNB d) hxs₀I
      rwa [List.take_append_of_le_length (by simp [bvars]),
        List.take_of_length_le (by simp [bvars])] at this
    · have := Forall₂.drop dH.params.length hysI
      rwa [hHdrop] at this
  have hval : (iotaVal d c.fields.length (fieldSrc d ls c) (xs₀ ++ [x])).LE Δ
      ((iotaCtx d c).map (·.instL ls)).reverse ρ := by
    intro i _ hlk
    simp only [iotaVal, iotaList, hsrc, fieldVals, List.getLast?_append, List.getLast?_singleton,
      Option.some_or, Option.getD_some]
    exact (Valuation.ofList_le hle₂ i).trans hΔ (ofList_le_bvars hI₂ (hctxlen ▸ hlk.lt))
  exact (hI'.mono_val hΔ hval).mono hΔ hle₀

/-! ## The recursor's telescope before the major premise, for every type -/

section
variable {d : VInductDecl} {j : Nat} {Tj : VInductiveType} {c : VConstructor} {ls : List VLevel}

theorem recArgTys_eq' :
    recArgTys d j Tj ls = (d.recBinders d.recLevels d.motiveLevel).map (·.instL ls) ++
      liftTele (d.allTypes.length + d.allCtors.length) (idxTys d Tj ls) ++
      [(Tj.typeApp d.recLevels (bvars d.params.length (d.allTypes.length + d.allCtors.length +
          Tj.indices.length)) (bvars Tj.indices.length 0)).instL ls] := by
  rw [recArgTys_eq]
  simp [idxTys, instL_liftTele, List.map_map, Function.comp_def, instL_instL]

theorem recArgTys_teleCtxG {i : Nat} (hi : i ≤ Tj.indices.length) :
    teleCtx (recArgTys d j Tj ls) (recNB d + i) =
      ((liftTele (d.allTypes.length + d.allCtors.length) (idxTys d Tj ls)).take i).reverse ++
      ((d.recBinders d.recLevels d.motiveLevel).map (·.instL ls)).reverse := by
  have hB := length_recBinders (d := d) (ls := d.recLevels) (v := d.motiveLevel)
  unfold teleCtx
  rw [recArgTys_eq', List.append_assoc, List.take_append (i := recNB d + i)]
  simp only [List.length_map, hB, Nat.add_sub_cancel_left, List.take_of_length_le
    (show ((d.recBinders d.recLevels d.motiveLevel).map (·.instL ls)).length ≤ recNB d + i by
      simp [hB])]
  rw [List.take_append_of_le_length (by simp; omega), List.reverse_append]

theorem recArgTys_teleEntryG {i : Nat} (hi : i < Tj.indices.length) :
    teleEntry (recArgTys d j Tj ls) (recNB d + i) =
      ((idxTys d Tj ls)[i]'(by simpa using hi)).lift'
        (Lift.consN (Lift.skipN .refl (d.allTypes.length + d.allCtors.length)) i) := by
  have hB := length_recBinders (d := d) (ls := d.recLevels) (v := d.motiveLevel)
  unfold teleEntry
  rw [recArgTys_eq', List.append_assoc, List.getElem?_append_right (by simp [hB]),
    List.getElem?_append_left (by simp [hB]; omega)]
  simp only [List.length_map, hB, Nat.add_sub_cancel_left]
  rw [List.getElem?_eq_getElem (by simpa using hi), Option.getD_some]
  exact getElem_liftTele_lift' (Is := idxTys d Tj ls) (by simpa using hi)

theorem recArgTys_teleEntry_majorG :
    teleEntry (recArgTys d j Tj ls) (recNB d + Tj.indices.length) =
      (Tj.typeApp d.recLevels (bvars d.params.length (d.allTypes.length + d.allCtors.length +
          Tj.indices.length)) (bvars Tj.indices.length 0)).instL ls := by
  have hB := length_recBinders (d := d) (ls := d.recLevels) (v := d.motiveLevel)
  unfold teleEntry
  rw [recArgTys_eq', List.getElem?_append_right (by simp [hB])]
  simp [hB]

theorem length_recArgTys : (recArgTys d j Tj ls).length = recNB d + Tj.indices.length + 1 := by
  rw [recArgTys_eq']; simp [length_recBinders]; omega

end

namespace RecSpecG
variable {rn : Name} {d : VInductDecl} {j : Nat} {Tj : VInductiveType} (hr : RecSpecG rn d j Tj)
include hr

theorem indLen {q : Nat} {c : VConstructor} (hq : d.allCtors[q]? = some (j, c)) :
    c.indices.length = Tj.indices.length :=
  hr.elim (fun h => (h.1.ctors hq).1.indLen) (fun h => h.1.indLen hq)

theorem argTele {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF LModel.U) :
    ⊢ (indArgTys d Tj (d.recLevels.map (·.inst ls))).reverse := by
  have hlsR : ∀ l ∈ d.recLevels.map (·.inst ls), l.WF LModel.U := by
    intro l hl; obtain ⟨l₀, -, rfl⟩ := List.mem_map.1 hl; exact VLevel.WF.inst hls
  rcases hr with h | h
  · exact h.1.ind.argTele hlsR
  · have := h.1.idxTele.instL hlsR
    simpa [indArgTys, List.map_reverse] using this

end RecSpecG

section
variable {d : VInductDecl} {c : VConstructor} {ls : List VLevel} {Δ : List VExpr} {σ : Subst}
  {ρ : Valuation} (hAdm : Adm Δ ((iotaCtx d c).map (·.instL ls)).reverse σ ρ)
  (hBty : ∀ {i A}, Lookup ((iotaCtx d c).map (·.instL ls)).reverse i A →
    TypedAt ((iotaCtx d c).map (·.instL ls)).reverse A .type)
include hAdm hBty

theorem iota_rec_domG {g : VExpr → TShape} (hg : ∀ v, g (.bvar v) = ρ v) {j : Nat} {Tj : VInductiveType}
    (hTs : ⊢ (recArgTys d j Tj ls).reverse) {args : List VExpr}
    (hpre : args.take (recNB d) = bvars (recNB d) c.fields.length)
    (hL : args.length = (recArgTys d j Tj ls).length)
    (r : Nat) (hr : r < recNB d) (hr' : r < args.length) :
    ∃ a, Interp Δ (teleCtx (recArgTys d j Tj ls) r) (teleEntry (recArgTys d j Tj ls) r)
        (Subst.dflt.consList ((args.take r).map (·.subst σ)))
        (Valuation.ofList ((args.take r).map (g))) a ∧
      a.HasType Δ .type ∧
      a.Slot Δ ((teleEntry (recArgTys d j Tj ls) r).subst
        (Subst.dflt.consList ((args.take r).map (·.subst σ))))
        (args[r].subst σ) (g args[r]) := by
  have hB := length_recBinders (d := d) (ls := d.recLevels) (v := d.motiveLevel)
  have hrT : r < (recArgTys d j Tj ls).length := Nat.lt_trans hr recNB_le
  have WΨ := iotaCtx_lift_prefix (d := d) (c := c) (ls := ls) (r := r) hr
  have e : teleCtx (recArgTys d j Tj ls) (r + 1) =
      (((d.recBinders d.recLevels d.motiveLevel).map (·.instL ls)).take (r + 1)).reverse := by
    unfold teleCtx
    rw [recArgTys_eq', List.append_assoc, List.take_append_of_le_length (by simp [length_recBinders]; omega)]
  rw [← e] at WΨ
  refine dom_of_lift hAdm hTs hL hrT WΨ (fun i hi => ?_) hBty hg
  have h2 := congrArg (·[r - i]?) hpre
  simp only [List.getElem?_take, show r - i < recNB d by omega, if_true] at h2
  rw [h2, bvars_getElem? (by omega), Lift.liftVar_skipN]
  simp only [Lift.liftVar, Option.some.injEq, VExpr.bvar.injEq]; omega


end

section
variable {d : VInductDecl} {j : Nat} {Tj : VInductiveType} {c : VConstructor} {ls : List VLevel}

/-- An index type over the type former's telescope before it. -/
theorem idxTy_typedG {rn} (hr : RecSpecG rn d j Tj) (hls : ∀ l ∈ ls, l.WF LModel.U) {i : Nat}
    (hiT : i < Tj.indices.length) :
    ⊢ (((idxTys d Tj ls).take i).reverse ++
      (d.params.map (·.instL (d.recLevels.map (·.inst ls)))).reverse) ∧
    ∃ u, ((idxTys d Tj ls).take i).reverse ++
      (d.params.map (·.instL (d.recLevels.map (·.inst ls)))).reverse ⊢
      (idxTys d Tj ls)[i]'(by simpa using hiT) : .sort u := by
  have hlsR : ∀ l ∈ d.recLevels.map (·.inst ls), l.WF LModel.U := by
    intro l hl; obtain ⟨l₀, -, rfl⟩ := List.mem_map.1 hl; exact VLevel.WF.inst hls
  have hArg : indArgTys d Tj (d.recLevels.map (·.inst ls)) =
      (d.params.map (·.instL (d.recLevels.map (·.inst ls))) ++ (idxTys d Tj ls).take i) ++
        (idxTys d Tj ls)[i]'(by simpa using hiT) :: (idxTys d Tj ls).drop (i + 1) := by
    simp only [indArgTys, List.map_append, List.append_assoc]
    congr 1
    show idxTys d Tj ls = _
    have h2 := List.take_append_drop i (idxTys d Tj ls)
    rw [List.drop_eq_getElem_cons (by simpa using hiT)] at h2
    exact h2.symm
  have htele := hr.argTele hls
  rw [hArg] at htele
  obtain ⟨u, hIs⟩ := tele_entry htele
  simp only [List.reverse_append, List.reverse_cons, List.append_assoc,
    List.singleton_append] at htele
  refine ⟨(onCtx_append_right htele).1, u, ?_⟩
  rwa [List.reverse_append] at hIs

theorem iota_idx_domG {rn} (hr : RecSpecG rn d j Tj) (hls : ∀ l ∈ ls, l.WF LModel.U) {q : Nat}
    (hq : d.allCtors[q]? = some (j, c)) {Δ : List VExpr} (hΔ : ⊢ Δ) {σ : Subst} {ρ : Valuation}
    {xs : List TShape} (hxs : xs.length = c.indices.length) {X : TShape} {i : Nat}
    (hi : i < c.indices.length)
    (hS : SubstEq Δ (σ.consList (((idxArgs d c ls).take i).map (·.subst σ)))
      (σ.consList (((idxArgs d c ls).take i).map (·.subst σ)))
      (((liftTele (d.allTypes.length + d.allCtors.length + c.fields.length)
        (idxTys d Tj ls)).take i).reverse ++ ((iotaCtx d c).map (·.instL ls)).reverse))
    (hwv : (ρ.pushList (xs.take i)).WF Δ
      (((liftTele (d.allTypes.length + d.allCtors.length + c.fields.length)
        (idxTys d Tj ls)).take i).reverse ++ ((iotaCtx d c).map (·.instL ls)).reverse))
    (hD : i < (liftTele (d.allTypes.length + d.allCtors.length + c.fields.length)
      (idxTys d Tj ls)).length) {a : TShape}
    (hI : Interp Δ (((liftTele (d.allTypes.length + d.allCtors.length + c.fields.length)
        (idxTys d Tj ls)).take i).reverse ++ ((iotaCtx d c).map (·.instL ls)).reverse)
      (liftTele (d.allTypes.length + d.allCtors.length + c.fields.length) (idxTys d Tj ls))[i]
      (σ.consList (((idxArgs d c ls).take i).map (·.subst σ))) (ρ.pushList (xs.take i)) a)
    (hty : a.HasType Δ .type)
    (hsl : a.Slot Δ (((liftTele (d.allTypes.length + d.allCtors.length + c.fields.length)
        (idxTys d Tj ls))[i]).subst (σ.consList (((idxArgs d c ls).take i).map (·.subst σ))))
      (((idxArgs d c ls)[i]'(by simpa using hi)).subst σ) (xs[i]'(by omega)))
    (he : recNB d + i < (iotaEs d c ls ρ xs X).length) :
    ∃ a, Interp Δ (teleCtx (recArgTys d j Tj ls) (recNB d + i))
        (teleEntry (recArgTys d j Tj ls) (recNB d + i))
        (Subst.dflt.consList (((iotaEs d c ls ρ xs X).take (recNB d + i)).map (·.1.subst σ)))
        (Valuation.ofList (((iotaEs d c ls ρ xs X).take (recNB d + i)).map (·.2))) a ∧
      a.HasType Δ .type ∧
      a.Slot Δ ((teleEntry (recArgTys d j Tj ls) (recNB d + i)).subst
        (Subst.dflt.consList (((iotaEs d c ls ρ xs X).take (recNB d + i)).map (·.1.subst σ))))
        ((iotaEs d c ls ρ xs X)[recNB d + i].1.subst σ) (iotaEs d c ls ρ xs X)[recNB d + i].2 := by
  have hlenI : c.indices.length = Tj.indices.length := hr.indLen hq
  have hlsR : ∀ l ∈ d.recLevels.map (·.inst ls), l.WF LModel.U := by
    intro l hl; obtain ⟨l₀, -, rfl⟩ := List.mem_map.1 hl; exact VLevel.WF.inst hls
  have hiT : i < Tj.indices.length := hlenI ▸ hi
  obtain ⟨hΨ, u, hIs⟩ := idxTy_typedG hr hls hiT
  have hlΨ : (((idxTys d Tj ls).take i).reverse ++
      (d.params.map (·.instL (d.recLevels.map (·.inst ls)))).reverse).length = d.params.length + i := by
    simp [length_idxTys]; omega
  have W₁ := lift_tele_prefix (Is := idxTys d Tj ls) (iotaCtx_lift_params (d := d) (c := c) (ls := ls))
    (i := i) (by simp; omega)
  have W₂ := lift_tele_prefix (Is := idxTys d Tj ls) (recBinders_lift_params (d := d) (ls := ls))
    (i := i) (by simp; omega)
  rw [← recArgTys_teleCtxG (by omega)] at W₂
  have hσ := stage_agree (d := d) (c := c) (ls := ls) (σ := σ) (Nat.le_of_lt hi)
  have hρ := val_agree (d := d) (c := c) (ls := ls) (ρ := ρ) (X := X) hxs (Nat.le_of_lt hi)
  rw [getElem_liftTele_lift' (by simpa using hiT)] at hI hsl
  have hI' := Interp.relift hΔ hΨ hIs W₁ W₂ hS
    (σ₂ := Subst.dflt.consList (((iotaEs d c ls ρ xs X).take (recNB d + i)).map (·.1.subst σ)))
    (ρ₂ := Valuation.ofList (((iotaEs d c ls ρ xs X).take (recNB d + i)).map (·.2)))
    (fun v hv => by rw [hlΨ] at hv; rw [iotaEs_take_fst hxs]; exact hσ v hv)
    (fun v hv => by
      rw [hlΨ] at hv; rw [← hρ v hv]
      obtain ⟨_, hlk⟩ := exists_lookup (Γ := ((idxTys d Tj ls).take i).reverse ++
        (d.params.map (·.instL (d.recLevels.map (·.inst ls)))).reverse) (i := v) (by rw [hlΨ]; exact hv)
      exact .refl (hwv (hlk.weak' W₁)))
    hI
  refine ⟨a, ?_, hty, ?_⟩
  · rw [recArgTys_teleEntryG hiT]; exact hI'
  · have hEq := subst_relift hΨ hIs (l₁ := Lift.consN (Lift.skipN .refl
        (d.allTypes.length + d.allCtors.length + c.fields.length)) i)
      (l₂ := Lift.consN (Lift.skipN .refl (d.allTypes.length + d.allCtors.length)) i)
      (σ₁ := σ.consList (((idxArgs d c ls).take i).map (·.subst σ)))
      (σ₂ := Subst.dflt.consList (((iotaEs d c ls ρ xs X).take (recNB d + i)).map (·.1.subst σ)))
      (fun v hv => by rw [hlΨ] at hv; rw [iotaEs_take_fst hxs]; exact hσ v hv)
    rw [iotaEs_getElem_idx hxs hi he, recArgTys_teleEntryG hiT, ← hEq]
    exact hsl

/-- **The indices read as arguments of the motive's telescope** form a typed stage, their types
being the recursor's index entries'. -/
theorem motive_stageG {rn} (hr : RecSpecG rn d j Tj) (hls : ∀ l ∈ ls, l.WF LModel.U)
    {q : Nat} (hq : d.allCtors[q]? = some (j, c)) {A : List VExpr}
    (hargs0 : ArgsEq ((iotaCtx d c).map (·.instL ls)).reverse (recArgTys d j Tj ls) A A)
    (hApre : ∀ i ≤ c.indices.length,
      A.take (recNB d + i) = ((iotaArgs d c).map (·.instL ls)).take (recNB d + i))
    {Δ : List VExpr} (hΔ : ⊢ Δ) {σ : Subst}
    (W : SubstEq Δ σ σ ((iotaCtx d c).map (·.instL ls)).reverse)
    (hctx : ⊢ ((liftTele (d.allTypes.length + d.allCtors.length + c.fields.length)
      (idxTys d Tj ls)).reverse ++ ((iotaCtx d c).map (·.instL ls)).reverse)) :
    ∀ i ≤ c.indices.length,
      SubstEq Δ (σ.consList (((idxArgs d c ls).take i).map (·.subst σ)))
        (σ.consList (((idxArgs d c ls).take i).map (·.subst σ)))
        (((liftTele (d.allTypes.length + d.allCtors.length + c.fields.length)
          (idxTys d Tj ls)).take i).reverse ++ ((iotaCtx d c).map (·.instL ls)).reverse)
  | 0, _ => by simpa using W
  | i + 1, hi => by
    have hlenI : c.indices.length = Tj.indices.length := hr.indLen hq
    have hlsR : ∀ l ∈ d.recLevels.map (·.inst ls), l.WF LModel.U := by
      intro l hl; obtain ⟨l₀, -, rfl⟩ := List.mem_map.1 hl; exact VLevel.WF.inst hls
    have IH := motive_stageG hr hls hq hargs0 hApre hΔ W hctx i (by omega)
    have hiI : i < (idxArgs d c ls).length := by simp; omega
    have hiD : i < (liftTele (d.allTypes.length + d.allCtors.length + c.fields.length)
        (idxTys d Tj ls)).length := by simp; omega
    rw [List.take_add_one, List.getElem?_eq_getElem hiI, Option.toList_some, List.map_append,
      List.map_singleton, Subst.consList_concat, List.take_add_one, List.getElem?_eq_getElem hiD,
      Option.toList_some, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.cons_append]
    -- the entry's typing in its context
    have hsplit : (liftTele (d.allTypes.length + d.allCtors.length + c.fields.length)
          (idxTys d Tj ls)).reverse ++ ((iotaCtx d c).map (·.instL ls)).reverse =
        ((liftTele (d.allTypes.length + d.allCtors.length + c.fields.length)
          (idxTys d Tj ls)).drop (i + 1)).reverse ++
        (((liftTele (d.allTypes.length + d.allCtors.length + c.fields.length)
          (idxTys d Tj ls))[i]) :: (((liftTele (d.allTypes.length + d.allCtors.length +
            c.fields.length) (idxTys d Tj ls)).take i).reverse ++
            ((iotaCtx d c).map (·.instL ls)).reverse)) := by
      have e := List.take_append_drop (i + 1) (liftTele (d.allTypes.length + d.allCtors.length +
        c.fields.length) (idxTys d Tj ls))
      calc _ = ((liftTele (d.allTypes.length + d.allCtors.length + c.fields.length)
              (idxTys d Tj ls)).take (i + 1) ++ (liftTele (d.allTypes.length + d.allCtors.length +
                c.fields.length) (idxTys d Tj ls)).drop (i + 1)).reverse ++
              ((iotaCtx d c).map (·.instL ls)).reverse := by rw [e]
        _ = _ := by rw [List.reverse_append, take_succ_reverse hiD]; simp
    rw [hsplit] at hctx
    have ⟨_, u, hDt⟩ : ⊢ (((liftTele (d.allTypes.length + d.allCtors.length + c.fields.length)
          (idxTys d Tj ls))[i]) :: (((liftTele (d.allTypes.length + d.allCtors.length +
            c.fields.length) (idxTys d Tj ls)).take i).reverse ++
            ((iotaCtx d c).map (·.instL ls)).reverse)) := onCtx_append_right hctx
    refine .cons IH hDt ?_
    show Δ ⊢ ((idxArgs d c ls)[i]).subst σ ≡ ((idxArgs d c ls)[i]).subst σ :
      ((liftTele (d.allTypes.length + d.allCtors.length + c.fields.length) (idxTys d Tj ls))[i]).subst
        (σ.consList (((idxArgs d c ls).take i).map (·.subst σ)))
    -- the recursor's argument typing
    have hargs := hargs0.subst hΔ W
    have hRl : (recArgTys d j Tj ls).length = recNB d + c.indices.length + 1 := by
      rw [length_recArgTys, hlenI]
    have hl0 : A.length = recNB d + c.indices.length + 1 := hargs0.1.trans hRl
    have hge := SubstEq.getElemDF' (Γ := Δ) (Δ := []) (τ := Subst.dflt) (τ' := Subst.dflt) _ rfl
      (As := recArgTys d j Tj ls) (by rw [List.append_nil]; exact hargs.2.2) (by simpa using hargs.1)
      (by simpa using hargs.1) (recNB d + i) (by simp; omega) (by simp; omega) (by omega)
    simp only [List.getElem_map, ← List.map_take] at hge
    rw [hApre i (by omega)] at hge
    have e1 : A[recNB d + i]'(by omega) = (idxArgs d c ls)[i] := by
      have h1 := args_getElem?_idx (d := d) (c := c) (ls := ls) (r := i) (by omega)
      have h2 := congrArg (·[recNB d + i]?) (hApre (i + 1) (by omega))
      simp only [List.getElem?_take, show recNB d + i < recNB d + (i + 1) by omega, if_true] at h2
      rw [h1, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hiI] at h2
      exact Option.some.inj h2
    rw [e1, ← teleEntry_eq (Ts := recArgTys d j Tj ls) (r := recNB d + i) (by omega),
      recArgTys_teleEntryG (by omega)] at hge
    obtain ⟨hΨ, u', hIs⟩ := idxTy_typedG hr hls (i := i) (by omega)
    rw [getElem_liftTele_lift' (by simp; omega), subst_relift hΨ hIs
      (l₂ := Lift.consN (Lift.skipN .refl (d.allTypes.length + d.allCtors.length)) i)
      (σ₂ := Subst.dflt.consList ((((iotaArgs d c).map (·.instL ls)).take (recNB d + i)).map
        (·.subst σ)))
      (fun v hv => stage_agree (d := d) (c := c) (ls := ls) (by omega) v (by simp at hv; omega))]
    simp only [List.map_take] at hge ⊢
    exact hge

end

/-! ## An auxiliary recursor's arguments with their inputs -/

section
variable {d : VInductDecl} {Tj : VInductiveType} {c : VConstructor} {ls : List VLevel}

/-- `iotaEs`, at an auxiliary recursor's major premise. -/
def iotaEsA (d : VInductDecl) (Tj : VInductiveType) (c : VConstructor) (ls : List VLevel)
    (ρ : Valuation) (xs : List TShape) (X : TShape) : List (VExpr × TShape) :=
  (bvars (recNB d) c.fields.length).map (fun a => (a, vslot ρ a)) ++ (idxArgs d c ls).zip xs ++
    [(iotaMajorA d Tj c ls, X)]

theorem iotaArgsA_eq :
    iotaArgsA d Tj c ls = bvars (recNB d) c.fields.length ++ idxArgs d c ls ++
      [iotaMajorA d Tj c ls] := rfl

theorem length_iotaArgsA : (iotaArgsA d Tj c ls).length = recNB d + c.indices.length + 1 := by
  rw [iotaArgsA_eq]; simp; omega

theorem iotaArgsA_take {r : Nat} (hr : r ≤ recNB d + c.indices.length) :
    (iotaArgsA d Tj c ls).take r = ((iotaArgs d c).map (·.instL ls)).take r := by
  rw [iotaArgsA_eq, iotaArgs_eq, List.take_append_of_le_length (by simp; omega),
    List.take_append_of_le_length (l₁ := bvars (recNB d) c.fields.length ++ idxArgs d c ls)
      (by simp; omega)]

theorem iotaArgsA_getElem? {r : Nat} (hr : r < recNB d + c.indices.length) :
    (iotaArgsA d Tj c ls)[r]? = ((iotaArgs d c).map (·.instL ls))[r]? := by
  have := congrArg (·[r]?) (iotaArgsA_take (d := d) (Tj := Tj) (c := c) (ls := ls)
    (r := recNB d + c.indices.length) (Nat.le_refl _))
  simpa [List.getElem?_take, hr] using this

theorem iotaArgsA_take_bv : (iotaArgsA d Tj c ls).take (recNB d) = bvars (recNB d) c.fields.length := by
  rw [iotaArgsA_take (by omega), iotaArgs_take]

variable {ρ : Valuation} {xs : List TShape} {X : TShape} (hxs : xs.length = c.indices.length)
include hxs

theorem iotaEsA_fst : (iotaEsA d Tj c ls ρ xs X).map (·.1) = iotaArgsA d Tj c ls := by
  rw [iotaArgsA_eq]
  simp [iotaEsA, List.map_fst_zip, hxs, Function.comp_def]

theorem iotaEsA_snd : (iotaEsA d Tj c ls ρ xs X).map (·.2) =
    (bvars (recNB d) c.fields.length).map (vslot ρ) ++ xs ++ [X] := by
  simp [iotaEsA, List.map_snd_zip, hxs, Function.comp_def]

theorem length_iotaEsA : (iotaEsA d Tj c ls ρ xs X).length = recNB d + c.indices.length + 1 := by
  simp [iotaEsA, hxs]; omega

theorem iotaEsA_take {X' : TShape} {r : Nat} (hr : r ≤ recNB d + c.indices.length) :
    (iotaEsA d Tj c ls ρ xs X).take r = (iotaEs d c ls ρ xs X').take r := by
  unfold iotaEsA iotaEs
  rw [List.take_append_of_le_length (by simp [hxs]; omega),
    List.take_append_of_le_length (l₁ := (bvars (recNB d) c.fields.length).map
      (fun a => (a, vslot ρ a)) ++ (idxArgs d c ls).zip xs) (by simp [hxs]; omega)]

theorem iotaEsA_getElem {X' : TShape} {r : Nat} (hr : r < recNB d + c.indices.length)
    (he : r < (iotaEsA d Tj c ls ρ xs X).length) (he' : r < (iotaEs d c ls ρ xs X').length) :
    (iotaEsA d Tj c ls ρ xs X)[r] = (iotaEs d c ls ρ xs X')[r] := by
  have := congrArg (·[r]?) (iotaEsA_take (d := d) (Tj := Tj) (c := c) (ls := ls) (ρ := ρ)
    (X := X) (X' := X') hxs (r := recNB d + c.indices.length) (Nat.le_refl _))
  simp only [List.getElem?_take, hr, if_true] at this
  rw [List.getElem?_eq_getElem he, List.getElem?_eq_getElem he'] at this
  exact Option.some.inj this

theorem iotaEsA_getElem_major (he : recNB d + c.indices.length < (iotaEsA d Tj c ls ρ xs X).length) :
    (iotaEsA d Tj c ls ρ xs X)[recNB d + c.indices.length] = (iotaMajorA d Tj c ls, X) := by
  rw [List.getElem_eq_iff]
  simp only [iotaEsA]
  rw [List.getElem?_append_right (by simp [hxs])]
  simp [hxs]

theorem iotaEsA_take_fst {σ : Subst} (r : Nat) :
    ((iotaEsA d Tj c ls ρ xs X).take r).map (·.1.subst σ) =
      ((iotaArgsA d Tj c ls).take r).map (·.subst σ) := by
  rw [← iotaEsA_fst (Tj := Tj) (ls := ls) (ρ := ρ) (X := X) hxs]
  simp [List.map_take, List.map_map, Function.comp_def]

end

section
variable {d : VInductDecl} {j : Nat} {Tj : VInductiveType} {c : VConstructor} {ls : List VLevel}

theorem typeApp_liftN (T : VInductiveType) (L : List VLevel) (ps idx : List VExpr) (n k : Nat) :
    (T.typeApp L ps idx).liftN n k = T.typeApp L (ps.map (·.liftN n k)) (idx.map (·.liftN n k)) := by
  rw [liftN_eq_subst, VInductiveType.typeApp_subst]
  simp only [← liftN_eq_subst]

/-- The motive's variable in an iota rule's binders, for every type. -/
theorem motive_lookupG (hTj : d.allTypes[j]? = some Tj) :
    Lookup ((iotaCtx d c).map (·.instL ls)).reverse
      (c.fields.length + d.allCtors.length + (d.allTypes.length - 1 - j))
      (.foralls (liftTele (d.allTypes.length + d.allCtors.length + c.fields.length)
          (Tj.indices.map (·.instL (d.recLevels.map (·.inst ls)))))
        (.forallE (Tj.typeApp (d.recLevels.map (·.inst ls))
          (bvars d.params.length (d.allTypes.length + d.allCtors.length + c.fields.length +
            Tj.indices.length)) (bvars Tj.indices.length 0)) (.sort (d.motiveLevel.inst ls)))) := by
  have hj : j < d.allTypes.length := (List.getElem?_eq_some_iff.1 hTj).1
  have hB := length_recBinders (d := d) (ls := d.recLevels) (v := d.motiveLevel)
  have hAl : ((iotaCtx d c).map (·.instL ls)).length = recNB d + c.fields.length := by
    simp [iotaCtx, hB]
  have hi : d.params.length + j < ((iotaCtx d c).map (·.instL ls)).length := by
    rw [hAl]; simp [recNB]; omega
  have hlk := Lookup.reverse_append ((iotaCtx d c).map (·.instL ls)) (Γ := []) _ hi
  rw [List.append_nil] at hlk
  obtain ⟨hm, hmot⟩ := VInductDecl.getElem_motiveTypes (d := d) (ls := d.recLevels)
    (v := d.motiveLevel) hTj
  have e1 : ((iotaCtx d c).map (·.instL ls))[d.params.length + j]'hi =
      (d.motiveType d.recLevels d.motiveLevel j Tj).instL ls := by
    rw [List.getElem_map]
    unfold iotaCtx VInductDecl.recBinders
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by simp), ← hmot]
    simp
  rw [e1, hAl, show recNB d + c.fields.length - 1 - (d.params.length + j) =
      c.fields.length + d.allCtors.length + (d.allTypes.length - 1 - j) by simp [recNB]; omega,
    show recNB d + c.fields.length - (d.params.length + j) =
      d.allTypes.length + d.allCtors.length + c.fields.length - j by simp [recNB]; omega] at hlk
  refine (congrArg _ ?_).mp hlk
  have eL : j + (d.allTypes.length + d.allCtors.length + c.fields.length - j) =
      d.allTypes.length + d.allCtors.length + c.fields.length := by omega
  simp only [VInductDecl.motiveType, instL_foralls', instL_liftTele, List.map_map,
    Function.comp_def, instL_instL, liftN_foralls, liftTele_liftTele, VExpr.instL,
    VExpr.length_liftTele, List.length_map, eL, Nat.zero_add, liftN,
    VInductiveType.typeApp_instL, typeApp_liftN, instL_bvars]
  rw [bvars_liftN_hi _ _ _ _ (Nat.le_add_left _ _), bvars_liftN_lo _ _ _ (Nat.le_refl _)]
  congr 4
  omega


end

section
variable {d : VInductDecl} {j : Nat} {Tj : VInductiveType} {c : VConstructor} {ls : List VLevel}

theorem headPs_liftN (Tj : VInductiveType) (L : List VLevel) (ps : List VExpr) (n k : Nat) :
    (headPs Tj L ps).map (·.liftN n k) = headPs Tj L (ps.map (·.liftN n k)) := by
  simp only [liftN_eq_subst]; exact headPs_subst ..

/-- An auxiliary type at the recursor's levels and parameters is the earlier type former at the
occurrence's levels and parameters. -/
theorem typeApp_of_some {n : VNested} {TH : VInductiveType} (hn : Tj.nested = some n)
    (hname : n.ind = TH.name) (L : List VLevel) (ps idx : List VExpr) :
    Tj.typeApp L ps idx = .appN (.const TH.name (headLvls Tj L)) (headPs Tj L ps ++ idx) := by
  simp [VInductiveType.typeApp, headLvls, headPs, hn, hname]

/-- An auxiliary type's major premise over its own telescope: the earlier type former at the
occurrence's levels and parameters, at the indices. -/
def majTA (d : VInductDecl) (Tj : VInductiveType) (ls : List VLevel) (TH : VInductiveType) :
    VExpr :=
  .appN (.const TH.name (headLvls Tj (d.recLevels.map (·.inst ls))))
    (headPs Tj (d.recLevels.map (·.inst ls)) (bvars d.params.length Tj.indices.length) ++
      bvars Tj.indices.length 0)

theorem majTA_lift {n : VNested} {TH : VInductiveType} (hn : Tj.nested = some n)
    (hname : n.ind = TH.name) (N : Nat) :
    (majTA d Tj ls TH).lift' (Lift.consN (Lift.skipN .refl N) Tj.indices.length) =
      Tj.typeApp (d.recLevels.map (·.inst ls)) (bvars d.params.length (N + Tj.indices.length))
        (bvars Tj.indices.length 0) := by
  rw [typeApp_of_some hn hname, majTA, lift'_consN_skipN, liftN_appN, List.map_append,
    headPs_liftN, bvars_liftN_hi _ _ _ _ (Nat.le_refl _), bvars_liftN_lo _ _ _ (Nat.le_refl _)]
  simp [VExpr.liftN, Nat.add_comm]

theorem closedN_subst {e : VExpr} : ∀ {n m : Nat} {σ : Subst}, e.ClosedN n →
    (∀ i < n, (σ i).ClosedN m) → (e.subst σ).ClosedN m := by
  induction e with
  | bvar i => intro n m σ h hσ; exact hσ _ h
  | sort | const => intros; trivial
  | app _ _ ih1 ih2 => intro n m σ h hσ; exact ⟨ih1 h.1 hσ, ih2 h.2 hσ⟩
  | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
    intro n m σ h hσ
    refine ⟨ih1 h.1 hσ, ih2 h.2 fun i hi => ?_⟩
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i => exact (hσ i (by omega)).liftN (n := 1) (j := 0)
  | proj _ _ _ ih => intro n m σ h hσ; exact ih h hσ

theorem majTA_closed {n : VNested} {TH' : VInductiveType} (hn : Tj.nested = some n)
    (hcl : ∀ a ∈ n.args, a.ClosedN d.params.length) :
    (majTA d Tj ls TH').ClosedN (d.params.length + Tj.indices.length) := by
  refine closedN_appN' trivial fun a ha => ?_
  rcases List.mem_append.1 ha with ha | ha
  · simp only [headPs, hn, List.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    refine closedN_subst (hcl b hb).instL fun i hi => ?_
    rw [Subst.consList_lt _ _ _ (by simpa using hi)]
    have hm := List.mem_reverse.1 (List.getElem_mem (l := (bvars d.params.length
      Tj.indices.length).reverse) (n := i) (by simpa using hi))
    obtain ⟨i', hi', he⟩ := mem_bvars hm
    rw [he]; show _ < _; omega
  · obtain ⟨i, hi, rfl⟩ := mem_bvars ha
    show _ < _; omega

/-- The recursor's major entry, for an auxiliary type: the earlier type former's application over
the type's own telescope, lifted past the motives and minor premises. -/
theorem recArgTys_teleEntry_majorA {n : VNested} {TH : VInductiveType} (hn : Tj.nested = some n)
    (hname : n.ind = TH.name) :
    teleEntry (recArgTys d j Tj ls) (recNB d + Tj.indices.length) =
      (majTA d Tj ls TH).lift'
        (Lift.consN (Lift.skipN .refl (d.allTypes.length + d.allCtors.length)) Tj.indices.length) := by
  rw [recArgTys_teleEntry_majorG, VInductiveType.typeApp_instL, typeApp_of_some hn hname, majTA,
    lift'_consN_skipN, liftN_appN, List.map_append, headPs_liftN, instL_bvars, instL_bvars,
    bvars_liftN_hi _ _ _ _ (Nat.le_refl _), bvars_liftN_lo _ _ _ (Nat.le_refl _)]
  simp [VExpr.liftN, Nat.add_comm]

end

section
variable {d : VInductDecl} {j : Nat} {Tj : VInductiveType} {c : VConstructor} {ls : List VLevel}

set_option maxHeartbeats 400000 in
/-- **The major premise's input is typed at an auxiliary recursor's major entry**. When the
earlier type is a structure, at the code its constructor's result gives the constructor shape,
moved from the constructor's telescope through the iota rule's context (`Interp.of_substTerm`) to
the recursor's; otherwise at the earlier type former's label-only shape at the occurrence's
parameters, read over the type's own telescope and moved to the recursor's. -/
theorem iota_major_domA {rn} (hr : RecSpecA rn d j Tj) (hls : ∀ l ∈ ls, l.WF LModel.U) {q : Nat}
    (hq : d.allCtors[q]? = some (j, c)) {dH tH TH cH} (hc : CtorSpec c.name dH tH TH cH)
    {n : VNested} (hn : Tj.nested = some n) (hname : n.ind = TH.name)
    (hlsH : ∀ l ∈ headLvls Tj (d.recLevels.map (·.inst ls)), l.WF LModel.U)
    (hlenH : (headLvls Tj (d.recLevels.map (·.inst ls))).length = dH.uvars)
    (hpH : (headPs Tj (d.recLevels.map (·.inst ls))
      (bvars d.params.length (d.allTypes.length + d.allCtors.length + c.fields.length))).length =
        dH.params.length)
    (hcargs : ArgsEq ((iotaCtx d c).map (·.instL ls)).reverse
      (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls))))
      (iotaHeadArgs d Tj c ls) (iotaHeadArgs d Tj c ls))
    (hmaj : ArgsEq (teleCtx (recArgTys d j Tj ls) (recNB d + Tj.indices.length))
      (indArgTys dH TH (headLvls Tj (d.recLevels.map (·.inst ls))))
      (headPs Tj (d.recLevels.map (·.inst ls)) (bvars d.params.length
          (d.allTypes.length + d.allCtors.length + Tj.indices.length)) ++
        bvars Tj.indices.length 0)
      (headPs Tj (d.recLevels.map (·.inst ls)) (bvars d.params.length
          (d.allTypes.length + d.allCtors.length + Tj.indices.length)) ++
        bvars Tj.indices.length 0))
    {Δ : List VExpr} (hΔ : ⊢ Δ) {σ : Subst} {ρ : Valuation}
    (W : SubstEq Δ σ σ ((iotaCtx d c).map (·.instL ls)).reverse)
    (hwρ : ρ.WF Δ ((iotaCtx d c).map (·.instL ls)).reverse)
    {xs : List TShape} (hxs : xs.length = c.indices.length) {X : TShape}
    (hpsT : ∀ a ∈ headPs Tj (d.recLevels.map (·.inst ls)) (bvars d.params.length 0),
      ∃ A, (d.params.map (·.instL (d.recLevels.map (·.inst ls)))).reverse ⊢ a : A)
    (hXty : (¬∃ c', TH.ctors = [c']) → ∀ {k as},
      Shape.WF (n := k+1) Δ (.ind TH.name (headLvls Tj (d.recLevels.map (·.inst ls))) as .bot) →
      X.HasType Δ (Shape.T (n := k+1) (.ind TH.name (headLvls Tj (d.recLevels.map (·.inst ls))) as
        .bot)))
    (hXw : ∀ o, TShape.WF Δ X o)
    (hDc : (∃ c', TH.ctors = [c']) → ∃ xsH : List TShape,
      (∀ r < (iotaHeadArgs d Tj c ls).length, Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse
        ((iotaHeadArgs d Tj c ls).getD r default) σ ρ (xsH.getD r TShape.bot)) ∧
      ∀ {Γ₂ : List VExpr} {σ₂ ρ₂}, SubstEq Δ σ₂ σ₂ Γ₂ → ∀ {args₂ : List VExpr},
        ArgsEq Γ₂ (indArgTys dH TH (headLvls Tj (d.recLevels.map (·.inst ls)))) args₂ args₂ →
        (args₂.take dH.params.length).map (·.subst σ₂) =
          ((iotaHeadArgs d Tj c ls).take dH.params.length).map (·.subst σ) →
        (∀ r < dH.params.length, Interp Δ Γ₂ (args₂.getD r default) σ₂ ρ₂ (xsH.getD r TShape.bot)) →
        ∃ Dc, Interp Δ Γ₂ (.appN (.const TH.name (headLvls Tj (d.recLevels.map (·.inst ls)))) args₂)
            σ₂ ρ₂ Dc ∧ Dc.HasType Δ .type ∧
          Dc.Slot Δ ((VExpr.appN (.const TH.name (headLvls Tj (d.recLevels.map (·.inst ls))))
            args₂).subst σ₂) ((iotaMajorA d Tj c ls).subst σ) X)
    (hS : SubstEq Δ (Subst.dflt.consList (((iotaEsA d Tj c ls ρ xs X).take
        (recNB d + c.indices.length)).map (·.1.subst σ)))
      (Subst.dflt.consList (((iotaEsA d Tj c ls ρ xs X).take
        (recNB d + c.indices.length)).map (·.1.subst σ)))
      (teleCtx (recArgTys d j Tj ls) (recNB d + c.indices.length)))
    (he : recNB d + c.indices.length < (iotaEsA d Tj c ls ρ xs X).length) :
    ∃ a, Interp Δ (teleCtx (recArgTys d j Tj ls) (recNB d + c.indices.length))
        (teleEntry (recArgTys d j Tj ls) (recNB d + c.indices.length))
        (Subst.dflt.consList (((iotaEsA d Tj c ls ρ xs X).take
          (recNB d + c.indices.length)).map (·.1.subst σ)))
        (Valuation.ofList (((iotaEsA d Tj c ls ρ xs X).take
          (recNB d + c.indices.length)).map (·.2))) a ∧
      a.HasType Δ .type ∧
      a.Slot Δ ((teleEntry (recArgTys d j Tj ls) (recNB d + c.indices.length)).subst
        (Subst.dflt.consList (((iotaEsA d Tj c ls ρ xs X).take
          (recNB d + c.indices.length)).map (·.1.subst σ))))
        ((iotaEsA d Tj c ls ρ xs X)[recNB d + c.indices.length].1.subst σ)
        (iotaEsA d Tj c ls ρ xs X)[recNB d + c.indices.length].2 := by
  have hlenI : c.indices.length = Tj.indices.length := hr.1.indLen hq
  rw [iotaEsA_getElem_major hxs he]
  have hB := length_recBinders (d := d) (ls := d.recLevels) (v := d.motiveLevel)
  have hNB : recNB d = d.params.length + (d.allTypes.length + d.allCtors.length) := by
    simp [recNB]; omega
  rw [hlenI] at hS ⊢ he
  have hE := recArgTys_teleEntry_majorA (d := d) (j := j) (ls := ls) hn hname
  rw [majTA, lift'_consN_skipN, liftN_appN, List.map_append, headPs_liftN,
    bvars_liftN_hi _ _ _ _ (Nat.le_refl _), bvars_liftN_lo _ _ _ (Nat.le_refl _)] at hE
  simp only [VExpr.liftN] at hE
  rw [show Tj.indices.length + (d.allTypes.length + d.allCtors.length) =
    d.allTypes.length + d.allCtors.length + Tj.indices.length by omega] at hE
  rcases single_or_not TH.ctors with hst | hst
  · obtain ⟨xsH, hxI, hcodeF⟩ := hDc hst
    have hEl : ((iotaEsA d Tj c ls ρ xs X).take (recNB d + Tj.indices.length)).length =
        recNB d + Tj.indices.length := by rw [List.length_take]; omega
    -- the stage's and valuation's parameter slots
    have hEget : ∀ r (hr : r < d.params.length) i
        (hi : i < ((iotaEsA d Tj c ls ρ xs X).take (recNB d + Tj.indices.length)).length), i = r →
        ((iotaEsA d Tj c ls ρ xs X).take (recNB d + Tj.indices.length))[i] =
          (.bvar (recNB d - 1 - r + c.fields.length),
            vslot ρ (.bvar (recNB d - 1 - r + c.fields.length))) := by
      intro r hr i hi e; subst e
      simp only [List.getElem_take, iotaEsA]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
      simp [bvars, List.getElem_reverse]
    have hSv : ∀ i < d.params.length,
        Subst.dflt.consList (((iotaEsA d Tj c ls ρ xs X).take
          (recNB d + Tj.indices.length)).map (·.1.subst σ))
          (i + (d.allTypes.length + d.allCtors.length) + Tj.indices.length) =
        σ (i + (d.allTypes.length + d.allCtors.length) + c.fields.length) := by
      intro i hi
      rw [Subst.consList_lt _ _ _ (by rw [List.length_map, hEl]; omega)]
      simp only [List.getElem_reverse, List.getElem_map, List.length_map]
      rw [hEget (d.params.length - 1 - i) (by omega) _ _ (by rw [hEl]; omega)]
      simp only [VExpr.subst]; congr 1; omega
    have hρv : ∀ i < d.params.length,
        Valuation.ofList (((iotaEsA d Tj c ls ρ xs X).take
          (recNB d + Tj.indices.length)).map (·.2))
          (i + (d.allTypes.length + d.allCtors.length) + Tj.indices.length) =
        ρ (i + (d.allTypes.length + d.allCtors.length) + c.fields.length) := by
      intro i hi
      simp only [Valuation.ofList]
      have hi' : i + (d.allTypes.length + d.allCtors.length) + Tj.indices.length <
          (((iotaEsA d Tj c ls ρ xs X).take (recNB d + Tj.indices.length)).map (·.2)).reverse.length := by
        simp only [List.length_reverse, List.length_map, hEl]; omega
      rw [List.getElem?_eq_getElem hi', Option.getD_some]
      simp only [List.getElem_reverse, List.getElem_map, List.length_map]
      rw [hEget (d.params.length - 1 - i) (by omega) _ _ (by rw [hEl]; omega)]
      simp only [vslot]; congr 1; omega
    -- the head's parameters, as lifts of the occurrence's over the block's parameters
    have hPl := headPs_length_some hn (d.recLevels.map (·.inst ls))
    have hlift : ∀ k, (headPs Tj (d.recLevels.map (·.inst ls)) (bvars d.params.length 0)).map
        (·.lift' ((Lift.skipN .refl (d.allTypes.length + d.allCtors.length)).skipN k)) =
        headPs Tj (d.recLevels.map (·.inst ls))
          (bvars d.params.length (d.allTypes.length + d.allCtors.length + k)) := by
      intro k
      simp only [lift'_eq_subst]
      rw [headPs_subst]; congr 1
      apply List.ext_getElem (by simp [bvars])
      intro r h₁ h₂
      simp [bvars, Subst.ofLift, Lift.liftVar_skipN, Lift.liftVar]; omega
    have hPs : ⊢ (d.params.map (·.instL (d.recLevels.map (·.inst ls)))).reverse := by
      have := hr.1.idxTele.instL (ls := d.recLevels.map (·.inst ls)) (by
        intro l hl; obtain ⟨l₀, -, rfl⟩ := List.mem_map.1 hl; exact VLevel.WF.inst hls)
      rw [List.reverse_append, List.map_append] at this
      simpa [List.map_reverse] using onCtx_append_right this
    have W₁ := Ctx.Lift'.skipN_append (recBinders_lift_params (d := d) (ls := ls))
      (liftTele (d.allTypes.length + d.allCtors.length)
        (c.fields.map (·.type.instL (d.recLevels.map (·.inst ls))))).reverse
    rw [← iotaCtx_rev] at W₁
    have W₂ := Ctx.Lift'.skipN_append (recBinders_lift_params (d := d) (ls := ls))
      ((liftTele (d.allTypes.length + d.allCtors.length) (idxTys d Tj ls)).take
        Tj.indices.length).reverse
    rw [← recArgTys_teleCtxG (Nat.le_refl _)] at W₂
    have hfl : (liftTele (d.allTypes.length + d.allCtors.length)
        (c.fields.map (·.type.instL (d.recLevels.map (·.inst ls))))).reverse.length =
        c.fields.length := by simp
    have hil : ((liftTele (d.allTypes.length + d.allCtors.length) (idxTys d Tj ls)).take
        Tj.indices.length).reverse.length = Tj.indices.length := by simp [idxTys]
    rw [hfl] at W₁; rw [hil] at W₂
    obtain ⟨Dc, hDI, hDT, hDS⟩ := hcodeF (ρ₂ := Valuation.ofList (((iotaEsA d Tj c ls ρ xs X).take
        (recNB d + Tj.indices.length)).map (·.2))) hS hmaj (by
        rw [List.take_left' (by rw [hPl, ← hpH, headPs_length_some hn]), iotaHeadArgs,
          List.take_left' (by rw [← hpH]), headPs_subst, headPs_subst]
        congr 1
        apply List.ext_getElem (by simp [bvars])
        intro r h₁ h₂
        have hr : r < d.params.length := by simpa [bvars] using h₁
        simp only [List.getElem_map, bvars, List.getElem_reverse, List.getElem_range,
          List.length_range, VExpr.subst]
        have := hSv (d.params.length - 1 - r) (by omega)
        rw [show d.params.length - 1 - r + (d.allTypes.length + d.allCtors.length +
          Tj.indices.length) = d.params.length - 1 - r + (d.allTypes.length + d.allCtors.length) +
            Tj.indices.length by omega, this]
        congr 1; omega)
      (fun r hr => by
        have hrH : r < (headPs Tj (d.recLevels.map (·.inst ls)) (bvars d.params.length 0)).length := by
          rw [headPs_length_some hn]; rw [headPs_length_some hn] at hpH; omega
        have e2 : (headPs Tj (d.recLevels.map (·.inst ls)) (bvars d.params.length
            (d.allTypes.length + d.allCtors.length + Tj.indices.length)) ++
            bvars Tj.indices.length 0).getD r default =
            ((headPs Tj (d.recLevels.map (·.inst ls)) (bvars d.params.length 0))[r]).lift'
              ((Lift.skipN .refl (d.allTypes.length + d.allCtors.length)).skipN Tj.indices.length) := by
          rw [← hlift, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
            List.getElem?_map, List.getElem?_eq_getElem hrH]; rfl
        have e1 : (iotaHeadArgs d Tj c ls).getD r default =
            ((headPs Tj (d.recLevels.map (·.inst ls)) (bvars d.params.length 0))[r]).lift'
              ((Lift.skipN .refl (d.allTypes.length + d.allCtors.length)).skipN c.fields.length) := by
          rw [iotaHeadArgs, ← hlift, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
            List.getElem?_map, List.getElem?_eq_getElem hrH]; rfl
        have H := hxI r (by simp [iotaHeadArgs]; rw [headPs_length_some hn] at hpH ⊢; omega)
        rw [e1] at H
        rw [e2]
        obtain ⟨A, hA⟩ := hpsT _ (List.getElem_mem hrH)
        refine Interp.relift hΔ hPs hA W₁ W₂ W (fun i hi => ?_) (fun i hi => ?_) H
        · simp only [Lift.liftVar_skipN, Lift.liftVar]
          rw [(hSv i (by simpa using hi)).symm]
        · simp only [Lift.liftVar_skipN, Lift.liftVar]
          rw [hρv i (by simpa using hi)]
          obtain ⟨_, hlk⟩ := Lookup.exists_of_lt (Γ := ((iotaCtx d c).map (·.instL ls)).reverse)
            (i := i + (d.allTypes.length + d.allCtors.length) + c.fields.length)
            (by simp at hi; simp [iotaCtx, hB]; omega)
          exact .refl (hwρ hlk))
    exact ⟨Dc, by rw [hE]; exact hDI, hDT, by rw [hE]; exact hDS⟩
  · generalize hσ₂ : Subst.dflt.consList (((iotaEsA d Tj c ls ρ xs X).take
      (recNB d + Tj.indices.length)).map (·.1.subst σ)) = σ₂ at hS ⊢
    generalize Valuation.ofList (((iotaEsA d Tj c ls ρ xs X).take
      (recNB d + Tj.indices.length)).map (·.2)) = ρ₂
    have hI := indAtom_interp_at (s := TH.name) hc.1.ind hlsH hlenH hΔ hS (ρ := ρ₂)
      (by rw [hmaj.1]) hmaj
    have hwi := hI.wf
    refine ⟨_, ?_, .ind hwi (fun _ _ _ => Bool.le_true _) (.bot (.sort rfl)), ?_, ?_⟩
    · rw [hE]; exact hI
    · exact TShape.Named.of_not_struct (hXty hst hwi) hc.1.ind hst (hXw _)
    · rw [hE, subst_appN]
      exact ⟨hwi.1, ⟨_, _, hwi.1, .inl rfl⟩, trivial⟩
end

section
variable {d : VInductDecl} {j : Nat} {Tj : VInductiveType} {c : VConstructor}

/-- An auxiliary recursor's iota rule at levels `ls`, spelled through `iotaArgsA` and `iotaTyA`. -/
theorem iotaRuleA_instL (hTj : d.allTypes[j]? = some Tj) {n : VNested} (hn : Tj.nested = some n)
    {q : Nat} {ls : List VLevel} (hlen : ls.length = d.recUVars) :
    (d.iotaRule d.recLevels d.motiveLevel (VLevel.params d.recUVars) q j c).lhs.instL ls =
      .lams ((iotaCtx d c).map (·.instL ls)) (.appN (.const (d.recName j) ls) (iotaArgsA d Tj c ls)) ∧
    (d.iotaRule d.recLevels d.motiveLevel (VLevel.params d.recUVars) q j c).type.instL ls =
      .foralls ((iotaCtx d c).map (·.instL ls)) (iotaTyA d j Tj c ls) ∧
    (d.iotaRule d.recLevels d.motiveLevel (VLevel.params d.recUVars) q j c).rhs.instL ls =
      .lams ((iotaCtx d c).map (·.instL ls)) ((iotaBody d q c).instL ls) := by
  have hd : (fun i => (Subst.dflt i).instL ls) = Subst.dflt := funext fun _ => rfl
  have e1 : ∀ R : List VExpr, bvars d.params.length (d.allTypes.length + d.allCtors.length +
      c.fields.length) ++ (bvars d.allTypes.length (d.allCtors.length + c.fields.length) ++
      (bvars d.allCtors.length c.fields.length ++ R)) =
      bvars (d.params.length + d.allTypes.length + d.allCtors.length) c.fields.length ++ R := by
    intro R
    rw [← List.append_assoc (bvars d.allTypes.length _), VExpr.bvars_append,
      ← List.append_assoc, VExpr.bvars_append, ← Nat.add_assoc]
  refine ⟨?_, ?_, ?_⟩ <;>
  simp [hd, e1, VInductDecl.iotaRule, VInductDecl.ctorAppAt, List.getOpt_eq_getElem?, hTj, VInductiveType.ctorApp, hn, iotaCtx,
    instL_lams, instL_foralls, instL_appN, VExpr.instL, VLevel.inst_map_id hlen, iotaArgsA,
    iotaTyA, iotaMajorA, iotaHeadArgs, headLvls, headPs, instL_bvars, instL_subst,
    VExpr.Subst.consList_instL, instL_instL, VLevel.inst_inst, Function.comp_def,
    VInductDecl.recConst, List.map_append, List.append_assoc, recNB, iotaBody]

end

section
variable {d : VInductDecl} {j : Nat} {Tj : VInductiveType} {c : VConstructor} {ls : List VLevel}

theorem recCod_subst_argsA (hlen : c.indices.length = Tj.indices.length)
    (hj : j < d.allTypes.length) {σ : Subst} :
    (recCod d j Tj).subst
      (Subst.dflt.consList ((iotaArgsA d Tj c ls).map (·.subst σ))) =
      (iotaTyA d j Tj c ls).subst σ := by
  rw [iotaArgsA_eq, iotaTyA, ← idxArgs, List.map_append, List.map_append, List.map_singleton,
    Subst.consList_concat]
  simp only [recCod, VExpr.subst, subst_appN]
  congr 2
  · rw [show 1 + Tj.indices.length + d.allCtors.length + (d.allTypes.length - 1 - j) =
      (Tj.indices.length + d.allCtors.length + (d.allTypes.length - 1 - j)) + 1 by omega]
    show Subst.dflt.consList _ (Tj.indices.length + d.allCtors.length + (d.allTypes.length - 1 - j)) = _
    rw [Subst.consList_append, show Tj.indices.length + d.allCtors.length +
        (d.allTypes.length - 1 - j) = (d.allCtors.length + (d.allTypes.length - 1 - j)) +
          ((idxArgs d c ls).map (·.subst σ)).length by simp [hlen]; omega,
      VExpr.Subst.consList_ge, consList_bvars_map' (by simp [recNB]; omega)]
    congr 1; omega
  · rw [subst_bvars_cons, Subst.consList_append, show Tj.indices.length =
        ((idxArgs d c ls).map (·.subst σ)).length by simp [hlen], subst_bvars_consList]

end

theorem RecSpecA.iota_defeq_at {rn d j Tj} (hr : RecSpecA rn d j Tj) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.recUVars) {q : Nat}
    {c : VConstructor} (hq : d.allCtors[q]? = some (j, c)) (hlenI : c.indices.length = Tj.indices.length)
    (hj : j < d.allTypes.length) {Δ : List VExpr} {σ : Subst}
    (hΔ : ⊢ Δ) (W : SubstEq Δ σ σ ((iotaCtx d c).map (·.instL ls)).reverse) :
    Δ ⊢ ((iotaBody d q c).instL ls).subst σ ≡
      (VExpr.appN (.const rn ls) (iotaArgsA d Tj c ls)).subst σ :
      (iotaTyA d j Tj c ls).subst σ := by
  obtain ⟨dH, tH, TH, cH, -, hH⟩ := hr.1.head hq
  obtain ⟨-, -, -, -, -, ⟨n, hn, -, -⟩, -⟩ := hH hls hlen
  have hTj := RecSpecG.ty (.inr hr)
  obtain ⟨eL, eT, eR⟩ := iotaRuleA_instL (c := c) (q := q) hTj hn hlen
  have hdf := hr.1.iota hq
  have hext0 : [] ⊢ _ ≡ _ : _ := VEnv.IsDefEq.extra hdf hls
    (by simp [VInductDecl.iotaRule, hlen])
  rw [eL, eT, eR, hr.1.name] at hext0
  generalize hBs : (iotaCtx d c).map (·.instL ls) = Bs at hext0 W
  have hcl := VEnv.IsDefEq.closedN henv hext0 trivial
  have hcl' := VEnv.IsDefEq.closedN henv hext0.symm trivial
  obtain ⟨_, hTy0⟩ := VEnv.IsDefEq.isType henv (Γ := []) trivial hext0
  have hclT := VEnv.IsDefEq.closedN henv hTy0 trivial
  have hNm : Bs.length = recNB d + c.fields.length := by
    rw [← hBs]; simp [iotaCtx, length_recBinders]
  let as := (bvars Bs.length 0).map (·.subst σ)
  let τ0 : Subst := fun i => σ (i + Bs.length)
  have hτ : τ0.consList as = σ := by
    funext i
    by_cases hi : i < Bs.length
    · rw [Subst.consList_lt _ _ _ (by simp [as]; exact hi)]
      simp [as, bvars, List.getElem_map, List.getElem_range, ← List.map_reverse, VExpr.subst]
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + Bs.length := ⟨i - Bs.length, by omega⟩
      have := VExpr.Subst.consList_ge τ0 as k
      simp only [as, List.length_map, length_bvars] at this
      rw [this]
  have hlen' : as.length = Bs.length := by simp [as]
  have hTele : LModel.env.IsTele LModel.U [] Bs := by
    rw [← hBs]; simpa using (isTele_of_onCtx (hr.1.ctx hq)).instL hls
  have W' : SubstEq Δ (τ0.consList as) (τ0.consList as) (Bs.reverse ++ []) := by
    rw [hτ, List.append_nil]; exact W
  have hbody : (Bs.reverse ++ []) ⊢ (iotaBody d q c).instL ls : iotaTyA d j Tj c ls := by
    rw [List.append_nil, ← hBs]
    exact hr.1.bodyTy hq hls hlen
  have hargs := hr.1.args hq hls hlen
  rw [hBs] at hargs
  have hlhs : (Bs.reverse ++ []) ⊢ .appN (.const rn ls) (iotaArgsA d Tj c ls) :
      iotaTyA d j Tj c ls := by
    rw [List.append_nil]
    have := RecSpecG.app_typed (.inr hr) hls hlen hargs
    have e := recCod_subst_argsA (d := d) (j := j) (Tj := Tj) (c := c) (ls := ls) hlenI hj
      (σ := Subst.id)
    simp only [subst_id, List.map_id'] at e
    rwa [e] at this
  have hR := VEnv.IsDefEq.lams_beta henv hΔ (Δ := []) (τ := τ0) .nil hTele hbody hlen' W'
  have hL := VEnv.IsDefEq.lams_beta henv hΔ (Δ := []) (τ := τ0) .nil hTele hlhs hlen' W'
  rw [hcl.subst_eq Subst.Fixes.zero, hτ] at hL
  rw [hcl'.subst_eq Subst.Fixes.zero, hτ] at hR
  have hX : Δ ⊢ VExpr.lams Bs (.appN (.const rn ls) (iotaArgsA d Tj c ls)) ≡
      .lams Bs ((iotaBody d q c).instL ls) :
      (VExpr.foralls Bs (iotaTyA d j Tj c ls)).subst τ0 := by
    rw [hclT.subst_eq Subst.Fixes.zero]; exact hext0.weak0 henv
  have hA := VEnv.IsDefEq.appN_substT (Δ := []) hX hlen' W'
  rw [hτ] at hA
  exact hR.symm.trans (hA.symm.trans hL)

/-- `ctorApp_le`, bounding only the field arguments' approximants. -/
theorem ctorApp_le' {Γ Δ : List VExpr} {σ ρ} (hΔ : ⊢ Δ) (W : SubstEq Δ σ σ Γ)
    {cn d t T c} {ls : List VLevel} (hc : CtorSpec cn d t T c) (hδ : LModel.δ cn = none)
    (hi : LModel.env.inducts cn = none) (hls : ∀ l ∈ ls, l.WF LModel.U)
    (hlen : ls.length = d.uvars) {args : List VExpr}
    (hargs : ArgsEq Γ (ctorArgTys d c ls) args args) {g : VExpr → TShape}
    (hgb : ∀ a ∈ args.drop d.params.length, ∀ y, Interp Δ Γ a σ ρ y → y.LE Δ (g a)) {K : Nat}
    {fv : List (Shape K)}
    (hfv : List.Forall₂ (fun a x => (g a).LE Δ x.T) (args.drop d.params.length) fv)
    {y : TShape} (hy : Interp Δ Γ (.appN (.const cn ls) args) σ ρ y) :
    y.LE Δ (Shape.T (n := K+1) (.ctor cn ls ((args.take d.params.length).map (·.subst σ))
      ((args.drop d.params.length).map (·.subst σ)) fv)) := by
  obtain ⟨c₁, ys, -, -, hysI, hc₁, hle₁⟩ := spine_invI (hc.curriedOut hls hlen _)
    (hc.curriedOut_compat hls hlen _) (hc.tele' hls) hΔ W (ctorConst_base hc hδ hi) _
    (Nat.le_of_eq hargs.1)
    (by rw [hargs.1, List.take_of_length_le (Nat.le_refl _)]; exact hargs) hy
  rw [hargs.1, List.drop_length] at hc₁
  rcases hc₁ with hb | ⟨-, k₀, ls₀, ps₀, fl₀, fv₀, rfl, hK₀, -, hfv₀⟩
  · exact TShape.bot_le' (TShape.le_bot hΔ hb hle₁)
  rcases TShape.le_ctor hΔ hle₁ with hb | ⟨j', ls', ps', fl', fv', rfl, hKlab, hfvle⟩
  · exact TShape.bot_le' hb
  have hlab := hKlab.trans hΔ hK₀
  rw [← List.map_take, ← List.map_drop] at hlab
  have h1 := Forall₂.comp hfvle hfv₀ fun _ _ _ a b => a.trans hΔ b
  have h2 : List.Forall₂ (fun a y => y.LE Δ (g a)) (args.drop d.params.length)
      (ys.drop d.params.length) :=
    Forall₂.imp (Forall₂.drop _ hysI) fun a ha y _ h => hgb a ha y h
  have h3 := Forall₂.trans_flip h1 h2 (T := fun x a => TShape.LE Δ x.T (g a))
    fun _ _ _ h h' => h.trans hΔ h'
  have h4 := Forall₂.comp h3 hfv fun _ _ _ a b => a.trans hΔ b
  exact TShape.ctor_le_ctor hΔ hlab h4 hy.wf

end Lean4Lean.Labelled
