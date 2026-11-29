import Lean4Lean.Theory.Typing.Labelled.RecIotaAux

/-!
# An auxiliary type's iota rule, from right to left

Below the minor premise's application is the recursor at the earlier constructor (`iota_fromA`),
as for a block's own type (`iota_from`), except that the major premise's constructor shape is the
earlier constructor's at the occurrence's parameters, which are terms: its field approximants are
the fields' slots by `ctorApp_tele`, given the semantic typings of the head's arguments.
-/

namespace Lean4Lean.Labelled
set_option linter.unusedSectionVars false
open VExpr
variable [LModel]

/-- The head's semantic facts `ctorApp_tele` asks, at an auxiliary recursor's iota rule. -/
def HeadSem (d : VInductDecl) (Tj : VInductiveType) (c : VConstructor) (ls : List VLevel)
    (dH : VInductDecl) (cH : VConstructor) : Prop :=
  (∀ r < (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls)))).length,
    SoundTy ((iotaCtx d c).map (·.instL ls)).reverse ((iotaHeadArgs d Tj c ls).getD r default)
      ((teleEntry (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls)))) r).subst
        (Subst.dflt.consList ((iotaHeadArgs d Tj c ls).take r)))) ∧
  (∀ r < (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls)))).length,
    TypedAt ((iotaCtx d c).map (·.instL ls)).reverse
      ((teleEntry (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls)))) r).subst
        (Subst.dflt.consList ((iotaHeadArgs d Tj c ls).take r))) .type) ∧
  (∀ r < (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls)))).length,
    (teleEntry (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls)))) r).Pinned
      (teleCtx (ctorArgTys dH cH (headLvls Tj (d.recLevels.map (·.inst ls)))) r))

theorem getD_replicate_bot : ∀ n r, (List.replicate n TShape.bot).getD r TShape.bot = TShape.bot
  | 0, _ => rfl
  | _+1, 0 => rfl
  | n+1, r+1 => getD_replicate_bot n r

set_option maxHeartbeats 2000000 in
theorem iota_fromAG {rn d j Tj} (hr : RecSpecA rn d j Tj) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.recUVars)
    (hδ : LModel.δ rn = none) (hi : LModel.env.inducts rn = none) {q : Nat} {c : VConstructor}
    (hq : d.allCtors[q]? = some (j, c)) (hcδ : LModel.δ c.name = none)
    (hci : LModel.env.inducts c.name = none)
    (hcase : ¬IsEtaCtor c.name ∨ IsEtaCtor c.name ∧ HeadProjAllowed d Tj ls c)
    (hsem : ∀ {dH tH TH cH}, CtorSpec c.name dH tH TH cH → HeadSem d Tj c ls dH cH)
    (hty : SoundTy ((iotaCtx d c).map (·.instL ls)).reverse ((iotaBody d q c).instL ls)
      (iotaTyA d j Tj c ls))
    (hBty : ∀ {i A}, Lookup ((iotaCtx d c).map (·.instL ls)).reverse i A →
      TypedAt ((iotaCtx d c).map (·.instL ls)).reverse A .type)
    {Δ σ ρ} (hAdm : Adm Δ ((iotaCtx d c).map (·.instL ls)).reverse σ ρ) {m : TShape}
    (h : Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse ((iotaBody d q c).instL ls) σ ρ m) :
    Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse
      (.appN (.const rn ls) (iotaArgsA d Tj c ls)) σ ρ m := by
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have hwρ := hAdm.wf
  have hrG : RecSpecG rn d j Tj := .inr hr
  have hΓ := hrG.ctx' hls hq
  obtain ⟨dH, tH, TH, cH, hc, hH⟩ := hr.1.head hq
  obtain ⟨hlsH, hlenH, hlevH, hpH, hcargs, ⟨n, hn, hname, hargsC⟩, hmaj, hpsT⟩ := hH hls hlen
  have hrelH : (Univ.mk (dH.level.inst (headLvls Tj (d.recLevels.map (·.inst ls))))).rel = true := by
    rw [Univ.sound hlevH]; exact hr.1.rel hls
  obtain ⟨hsoundH, htypedH, hpinH⟩ := hsem hc
  have hlenI : c.indices.length = Tj.indices.length := hr.1.indLen hq
  have hΨA : ⊢ ((Tj.indices.map (·.instL (d.recLevels.map (·.inst ls)))).reverse ++
      (d.params.map (·.instL (d.recLevels.map (·.inst ls)))).reverse) := by
    have h := hrG.argTele hls
    simpa [indArgTys, List.map_append, List.reverse_append] using h
  have hTj : d.allTypes[j]? = some Tj := hrG.ty
  have hj : j < d.allTypes.length := (List.getElem?_eq_some_iff.1 hTj).1
  have hB := length_recBinders (d := d) (ls := d.recLevels) (v := d.motiveLevel)
  have hΓl : ((iotaCtx d c).map (·.instL ls)).reverse.length = recNB d + c.fields.length := by
    simp [iotaCtx, hB]; omega
  have hlkv : ∀ v, v < recNB d + c.fields.length →
      ∃ A, Lookup ((iotaCtx d c).map (·.instL ls)).reverse v A :=
    fun v hv => exists_lookup (by rw [hΓl]; exact hv)
  have hIv : ∀ v, v < recNB d + c.fields.length →
      Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse (.bvar v) σ ρ (ρ v) := by
    intro v hv; obtain ⟨_, hlk⟩ := hlkv v hv; exact .bvar hlk (.refl (hwρ hlk))
  -- saturate the right side's approximant
  obtain ⟨m', a, hm', hle, ha, hsl⟩ := hty hAdm h
  by_cases hb : m'.2.IsBot
  · exact Interp.of_bot (TShape.le_bot hΔ (Shape.WF.eq_bot_of_isBot hm'.wf hb) hle)
  -- the earlier constructor's shape at the fields' slots
  have hHl : (iotaHeadArgs d Tj c ls).length = dH.params.length + c.fields.length := by
    unfold iotaHeadArgs; simp [hpH]
  have hHdrop : (iotaHeadArgs d Tj c ls).drop dH.params.length = bvars c.fields.length 0 := by
    unfold iotaHeadArgs
    rw [List.drop_append_of_le_length (by rw [hpH]; exact Nat.le_refl _),
      List.drop_of_length_le (by rw [hpH]; exact Nat.le_refl _)]
    simp [hpH]
  have hHtake : (iotaHeadArgs d Tj c ls).take dH.params.length =
      headPs Tj (d.recLevels.map (·.inst ls))
        (bvars d.params.length (d.allTypes.length + d.allCtors.length + c.fields.length)) := by
    unfold iotaHeadArgs
    rw [List.take_append_of_le_length (by rw [hpH]; exact Nat.le_refl _),
      List.take_of_length_le (by rw [hpH]; exact Nat.le_refl _)]
  have hAtakeP : (iotaArgsA d Tj c ls).take d.params.length =
      bvars d.params.length (d.allTypes.length + d.allCtors.length + c.fields.length) := by
    have hn : d.params.length ≤ recNB d := by simp [recNB]; omega
    rw [show (iotaArgsA d Tj c ls).take d.params.length =
        ((iotaArgsA d Tj c ls).take (recNB d)).take d.params.length by
          rw [List.take_take, Nat.min_eq_left hn], iotaArgsA_take_bv,
      show recNB d = d.params.length + (d.allTypes.length + d.allCtors.length) by simp [recNB]; omega,
      ← VExpr.bvars_append, List.take_append_of_le_length (by simp [bvars])]
    rw [List.take_of_length_le (by simp [bvars])]
  have htk : ((iotaHeadArgs d Tj c ls).take dH.params.length).map (·.subst σ) =
      headPs Tj (d.recLevels.map (·.inst ls))
        (((iotaArgsA d Tj c ls).map (·.subst σ)).take d.params.length) := by
    rw [hHtake, headPs_subst, ← List.map_take, hAtakeP]
  let ys : List TShape := List.replicate dH.params.length TShape.bot ++
    (bvars c.fields.length 0).map (vslot ρ)
  have hys : ys.length = (iotaHeadArgs d Tj c ls).length := by simp [ys, hHl]
  have hargs := hr.1.args hq hls hlen
  have hgb : ∀ a ∈ (iotaHeadArgs d Tj c ls).drop dH.params.length, ∀ y,
      Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse a σ ρ y → y.LE Δ (vslot ρ a) := by
    intro a ha y hy
    rw [hHdrop] at ha
    obtain ⟨i, hi, rfl⟩ := mem_bvars ha; exact hy.le_bvar
  have hysd : ys.drop dH.params.length =
      ((iotaHeadArgs d Tj c ls).drop dH.params.length).map (vslot ρ) := by
    rw [hHdrop]; simp [ys]
  have hy : ∀ r < (iotaHeadArgs d Tj c ls).length, Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse
      ((iotaHeadArgs d Tj c ls).getD r default) σ ρ (ys.getD r TShape.bot) := fun r hr' => by
    rcases Nat.lt_or_ge r dH.params.length with h1 | h1
    · have h2 : ys[r]? = some TShape.bot := by
        show (List.replicate dH.params.length TShape.bot ++
          (bvars c.fields.length 0).map (vslot ρ))[r]? = _
        rw [List.getElem?_append_left (by simpa using h1)]; simp [h1]
      have : ys.getD r TShape.bot = TShape.bot := by simp [List.getD, h2]
      rw [this]; exact .bot
    · obtain ⟨k, rfl⟩ : ∃ k, r = dH.params.length + k := ⟨r - dH.params.length, by omega⟩
      have hk : k < c.fields.length := by omega
      have e1 : (iotaHeadArgs d Tj c ls).getD (dH.params.length + k) default =
          .bvar (c.fields.length - 1 - k) := by
        have := congrArg (·[k]?) hHdrop
        simp only [List.getElem?_drop, bvars_getElem? hk, Nat.add_zero] at this
        simp [List.getD, this]
      have e2 : ys.getD (dH.params.length + k) TShape.bot = ρ (c.fields.length - 1 - k) := by
        simp [ys, List.getD, List.getElem?_append_right, bvars_getElem? hk, vslot]
      rw [e1, e2]; exact hIv _ (by omega)
  -- the major premise's input: the earlier constructor's shape at the fields' slots, or `⊥` at a
  -- structure with η whose fields' slots are all `⊥`
  obtain ⟨K, X, hXl, hXI, hXty, hXo, hDc, hyXb, hwit, hleafX⟩ : ∃ (K : Nat) (X : TShape),
      X.1 = K + 1 ∧
      Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse
        (.appN (.const c.name (headLvls Tj (d.recLevels.map (·.inst ls))))
          (iotaHeadArgs d Tj c ls)) σ ρ X ∧
      ((¬∃ c', TH.ctors = [c']) → ∀ {k as},
        Shape.WF (n := k+1) Δ (.ind TH.name (headLvls Tj (d.recLevels.map (·.inst ls))) as .bot) →
        X.HasType Δ (Shape.T (n := k+1) (.ind TH.name (headLvls Tj (d.recLevels.map (·.inst ls)))
          as .bot))) ∧
      (∀ o, TShape.WF Δ X o) ∧
      ((∃ c', TH.ctors = [c']) → ∃ xsH : List TShape,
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
              args₂).subst σ₂) ((iotaMajorA d Tj c ls).subst σ) X) ∧
      (∀ y, Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse
        (.appN (.const c.name (headLvls Tj (d.recLevels.map (·.inst ls))))
          (iotaHeadArgs d Tj c ls)) σ ρ y → y.LE Δ X) ∧
      (∀ (xs₀ : List TShape) k, K + 1 ≤ k →
        RecWitness Δ d j Tj ls ((iotaArgsA d Tj c ls).map (·.subst σ))
          (xs₀ ++ [Shape.T (X.2.lift k)]) q c
          (((iotaHeadArgs d Tj c ls).drop dH.params.length).map (·.subst σ))) ∧
      (∀ k, K + 1 ≤ k → List.Forall₂ (TShape.LE Δ) ((bvars c.fields.length 0).map (vslot ρ))
        (padSlots c.fields.length (fieldSlots (Shape.T (X.2.lift k))))) := by
    -- with η the witness reads the major premise's projections, which are the fields
    have hwE : IsEtaCtor c.name → HeadProjAllowed d Tj ls c → ∀ xs,
        RecWitness Δ d j Tj ls ((iotaArgsA d Tj c ls).map (·.subst σ))
          xs q c (((iotaHeadArgs d Tj c ls).drop dH.params.length).map (·.subst σ)) := by
      intro heta hpa xs
      obtain ⟨dH', tH', TH', cH', hcH', h1, hTI, hIS, hTjI, hflH, -, -, hP⟩ :=
        hrG.eta_head hls hq heta
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hc.unique hcH'
      have hpA := hargs.subst hΔ W
      obtain ⟨hPl, -, WP⟩ := hP hΔ hpA
      obtain ⟨e₀, e₀', he₀, he₀', u₀, hS₀, hX⟩ := hrG.major_defeq hls hTjI hΔ hpA
      have hlastT : ((iotaArgsA d Tj c ls).map (·.subst σ)).getLast? =
          some (.appN (.const c.name (headLvls Tj (d.recLevels.map (·.inst ls))))
            ((iotaHeadArgs d Tj c ls).map (·.subst σ))) := by
        unfold iotaArgsA; simp [subst_appN, VExpr.subst]
      cases he₀.symm.trans hlastT; cases he₀'.symm.trans hlastT
      have hsplitC : (iotaHeadArgs d Tj c ls).map (·.subst σ) =
          ((iotaHeadArgs d Tj c ls).take dH.params.length).map (·.subst σ) ++
            ((iotaHeadArgs d Tj c ls).drop dH.params.length).map (·.subst σ) := by
        rw [← List.map_append, List.take_append_drop]
      have Wf := (hcargs.subst hΔ W).2.2
      rw [hsplitC, htk] at Wf
      rw [hsplitC, htk] at hX
      have hFl : (((iotaHeadArgs d Tj c ls).drop dH.params.length).map (·.subst σ)).length =
          cH.fields.length := by rw [List.length_map, hHdrop]; simp [bvars, hflH]
      have hpm := hIS.projs_mk h1 hlsH hlenH hTI hc hΔ hPl hFl WP Wf hX (hpa hc)
      rw [hflH, ← htk, ← hsplitC] at hpm
      refine ⟨hq, .inr (.inr ⟨hr.1.rel hls, heta, hpa, _, hlastT, ?_⟩)⟩
      rw [← htk]; exact hpm
    have hsplit : (¬IsEtaCtor c.name ∨ ∃ y ∈ ys.drop dH.params.length, ¬y.2.IsBot) ∨
        (IsEtaCtor c.name ∧ HeadProjAllowed d Tj ls c ∧
          ∀ a ∈ (iotaHeadArgs d Tj c ls).drop dH.params.length, (vslot ρ a).2 = .bot) := by
      rcases hcase with heta | ⟨heta, hpa⟩
      · exact .inl (.inl heta)
      by_cases hnb : ∃ y ∈ ys.drop dH.params.length, ¬y.2.IsBot
      · exact .inl (.inr hnb)
      refine .inr ⟨heta, hpa, fun a ha => ?_⟩
      have hw : (vslot ρ a).WF Δ := by
        have ha' := ha
        rw [hHdrop] at ha'
        obtain ⟨i, hi, rfl⟩ := mem_bvars ha'; exact (hIv _ (by omega)).wf
      by_cases h : (vslot ρ a).2.IsBot
      · exact Shape.WF.eq_bot_of_isBot hw h
      · exact absurd ⟨_, hysd ▸ List.mem_map.2 ⟨a, ha, rfl⟩, h⟩ hnb
    rcases hsplit with hnd | ⟨heta, hpa, hbot⟩
    · -- the constructor shape
      obtain ⟨K, fv, hXI, hfvw, hfvle, xsH, Dc, hxsH, hxIH, hDcI, hDcT, hDcS, hcode⟩ :=
        ctorApp_tele hAdm hc hcδ hci hlsH hlenH hrelH hnd hcargs
        hsoundH htypedH hpinH (ys := ys) hys hy
      have hXw := hXI.wf
      have hfvle' : List.Forall₂ (fun a x => (vslot ρ a).LE Δ x.T)
          ((iotaHeadArgs d Tj c ls).drop dH.params.length) fv := by
        rw [hysd] at hfvle
        exact Forall₂.map_left_iff.1 hfvle
      refine ⟨K, _, rfl, hXI,
        fun hns _ _ hwi => .ctor hXw hwi (.bot (.sort rfl)) hc rfl
          (fun h1 _ => absurd ⟨_, h1⟩ hns) hrelH, fun _ => hXw,
        fun ⟨c', h1⟩ => ⟨xsH, hxIH, fun W₂ _ hargs₂ hpar hin₂ => by
          have hcc : cH = c' := by have := hc.1.mem; rw [h1] at this; exact List.mem_singleton.1 this
          subst hcc
          obtain ⟨Dc', h1', h2', h3'⟩ := hcode h1 W₂ hargs₂ (by rw [hpar, List.map_take]) hin₂
          exact ⟨Dc', h1', h2', by simpa [iotaMajorA, VExpr.subst_appN, VExpr.subst] using h3'⟩⟩,
        fun y hy => ctorApp_le' hΔ W hc hcδ hci hlsH hlenH hcargs hgb hfvle' hy,
        fun xs₀ k hk => ?_, fun k hk => ?_⟩
      · rcases hcase with heta | ⟨heta, hpa⟩
        · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          have hlab := hc.argsEq hlsH hlenH (hcargs.subst hΔ W)
          rw [← List.map_take, ← List.map_drop] at hlab
          refine ⟨hq, .inl ⟨hr.1.rel hls, heta, k', headLvls Tj (d.recLevels.map (·.inst ls)),
            ((iotaHeadArgs d Tj c ls).take dH.params.length).map (·.subst σ),
            ((iotaHeadArgs d Tj c ls).drop dH.params.length).map (·.subst σ),
            fv.map (Shape.lift k'), ?_, ?_⟩⟩
          · simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
              Option.getD_some]
            rfl
          · rw [← htk]; exact hlab
        · exact hwE heta hpa _
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have hk'' : K ≤ k' := by omega
        have hfvl : fv.length = c.fields.length := by
          have := Lean4Lean.List.Forall₂.length_eq hfvle'
          rw [hHdrop] at this; simp [bvars] at this; omega
        show List.Forall₂ _ _ (padSlots _ ((fv.map (Shape.lift k')).map (·.T)))
        rw [padSlots_of_length (by simp [hfvl])]
        have hfvle'' := hfvle'
        rw [hHdrop] at hfvle''
        rw [List.map_map]
        exact Forall₂.map_iff.2 (Forall₂.imp hfvle'' fun a ha y hy h =>
          h.trans hΔ (TShape.self_le_lift hΔ hk'' (hfvw y hy)))
    -- every field's slot is `⊥`: so is the major premise's input
    refine ⟨0, Shape.T (n := 1) .bot, rfl, .bot,
      fun _ {_ _} hwi => .bot (.ind hwi (fun _ _ _ => Bool.le_true' _) (.bot (.sort rfl))),
      fun _ => Shape.WF.bot_mem,
      fun _ => ⟨List.replicate (iotaHeadArgs d Tj c ls).length TShape.bot,
        fun r _ => by rw [getD_replicate_bot]; exact .bot,
        fun _ _ _ _ _ => ⟨TShape.bot, .bot, .bot (.sort rfl),
          TShape.Named.bot (.bot (.bot (.sort rfl))), Shape.WF.bot_mem⟩⟩,
      fun y hy => TShape.bot_le' (ctorApp_le_bot_eta hΔ W hc hcδ hci hlsH hlenH heta hcargs hgb
        hbot hy),
      fun xs₀ k _ => hwE heta hpa _, fun k _ => ?_⟩
    have e0 : fieldSlots (Shape.T ((Shape.bot (n := 1)).lift k)) = [] := by
      rw [Shape.lift_bot]; cases k <;> rfl
    rw [e0]
    simp only [padSlots, List.nil_append, List.take_replicate, Nat.min_self]
    rw [hHdrop] at hbot
    have := forall₂_replicate_right' (R := TShape.LE Δ) (b := TShape.bot)
      ((bvars c.fields.length 0).map (vslot ρ)) fun x hx => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact TShape.bot_le' (hbot a ha)
    simpa using this
  -- the motive's spine
  have hlkM := motive_lookupG (d := d) (j := j) (c := c) (ls := ls) hTj
  obtain ⟨P0, hP0, hsl0⟩ := hAdm.lookupCanon hlkM
  obtain ⟨_, hLt⟩ := Lookup.Ltype hΓ hlkM
  obtain ⟨hctxM, _, hBM⟩ := foralls_tele hΓ hLt
  have ha' := ha
  unfold iotaTyA at ha'
  cases ha' with
  | bot => exact absurd (by rw [hsl.1.hasType.bot_r hΔ rfl]; exact Shape.isBot_bot) hb
  | @app _ _ _ _ _ _ nk gk y a0 Ak hFk hy hev hle' hst =>
  have hApre : ∀ i ≤ c.indices.length,
      (iotaArgsA d Tj c ls).take (recNB d + i) = ((iotaArgs d c).map (·.instL ls)).take (recNB d + i) :=
    fun i hi => iotaArgsA_take (by omega)
  have hWk := motive_stageG hrG hls hq hargs hApre hΔ W hctxM c.indices.length (Nat.le_refl _)
  rw [List.take_of_length_le (by simp)] at hWk
  obtain ⟨xs, Gk, Pk, hxl, hxw, hFG, hGkw, hPkG, hPkI, hdom, hrep⟩ :=
    spine_lower hΔ hctxM hBM hwρ hP0 hsl0.1.forget (fun h => h.le_bvar) (hAdm.wf hlkM)
      (idxArgs d c ls) (by simp [hlenI]) (by rw [length_idxArgs]; exact hWk) hFk
  rw [length_idxArgs] at hxl hPkI
  rw [List.drop_eq_nil_of_le (by simp [hlenI]), VExpr.foralls_nil] at hPkI
  obtain ⟨nG, AG, gG, rfl⟩ := named_pi_lam hΔ hPkI hPkG hFG
  have hAG := named_lam_label hΔ hPkI hPkG
  have hwGk : Shape.WF (n := nG+1) Δ (.lam AG gG) := hGkw
  -- the major premise's approximant is below its input
  have hyX : y.LE Δ X := hyXb y hy
  have hevG : TEvaluates Δ gG AG ((iotaMajorA d Tj c ls).subst σ) X a0 :=
    ((hev.trans hΔ (hFG.lam_decomp hΔ hwGk (.refl hwGk.2.2.1))).retype
      (TShape.LE.lam_dom hFG)).mono_inp hΔ hyX
  have hdty : a.HasType Δ .type := (lookup_sort_typed hΔ hPkI hPkG hevG).mono_l hΔ hle'
  -- the recursor's arguments and their inputs
  have hxs : xs.length = c.indices.length := hxl
  have hesf := iotaEsA_fst (d := d) (Tj := Tj) (c := c) (ls := ls) (ρ := ρ) (X := X) hxs
  have hesl : (iotaEsA d Tj c ls ρ xs X).length = recNB d + c.indices.length + 1 :=
    length_iotaEsA hxs
  have hesσ : (iotaEsA d Tj c ls ρ xs X).map (·.1.subst σ) =
      (iotaArgsA d Tj c ls).map (·.subst σ) := by
    rw [← hesf, List.map_map]; rfl
  let K' := max m'.1 (max (K + 1) (((iotaEsA d Tj c ls ρ xs X).map fun p => p.2.1).foldr max 0))
  have hK1 : m'.1 ≤ K' := Nat.le_max_left ..
  have hK2 : K + 1 ≤ K' := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  have hK3 : ∀ p ∈ iotaEsA d Tj c ls ρ xs X, p.2.1 ≤ K' := fun p hp =>
    Nat.le_trans (le_foldr_max (fun p : VExpr × TShape => p.2.1) hp)
      (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))
  have hlw : (m'.lift K').WF Δ := (Shape.lift_wf hK1).2 hm'.wf
  have hlnb : ¬ (m'.lift K').2.IsBot := fun h => hb ((Shape.lift_isBot hK1).1 h)
  have hmem : ∀ p ∈ iotaEsA d Tj c ls ρ xs X,
      Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse p.1 σ ρ p.2 := by
    intro p hp
    simp only [iotaEsA, List.mem_append, List.mem_map, List.mem_singleton] at hp
    rcases hp with (⟨a, ha, rfl⟩ | hp) | rfl
    · obtain ⟨i, hi, rfl⟩ := mem_bvars ha; exact hIv _ (by omega)
    · obtain ⟨r, hr', rfl⟩ := List.mem_iff_getElem.1 hp
      simp only [List.length_zip, length_idxArgs, hxs, Nat.min_self] at hr'
      rw [List.getElem_zip]
      obtain ⟨_, _, _, _, h⟩ := hdom r (by simp; omega) (by omega) (by simp; omega)
      exact h
    · exact hXI
  rw [← hesf]
  refine (recApp_interp hΔ W hrG hδ hi hls hlen (es := iotaEsA d Tj c ls ρ xs X)
    (by rw [hesf]; exact hargs) hlw hlnb (fun p hp => ⟨hmem p hp, hK3 p hp⟩) ?_ ?_ ?_ ?_ ?_
    (q := q) (c := c) (fs := ((iotaHeadArgs d Tj c ls).drop dH.params.length).map (·.subst σ))
    (dc := a)).mono hΔ (hle.trans hΔ (TShape.LE.le_lift hΔ hK1 hm'.wf))
  · -- the inputs' codes
    intro r hr'
    have hlE : (iotaEs d c ls ρ xs X).length = recNB d + c.indices.length + 1 := by
      have := congrArg List.length (iotaEs_fst (d := d) (c := c) (ls := ls) (ρ := ρ) (X := X) hxs)
      rw [List.length_map, length_iotaArgs'] at this; exact this
    rcases Nat.lt_or_ge r (recNB d + c.indices.length) with hrK | hrK
    · rw [iotaEsA_take hxs (X' := X) (Nat.le_of_lt hrK),
        iotaEsA_getElem hxs (X' := X) hrK hr' (by omega)]
      rcases Nat.lt_or_ge r (recNB d) with hrN | hrN
      · have := iota_rec_domG hAdm hBty (g := vslot ρ) (fun _ => rfl) (hrG.tele' hls)
          (args := (iotaArgs d c).map (·.instL ls)) iotaArgs_take
          (by rw [length_iotaArgs', length_recArgTys, hlenI]) r hrN
          (by rw [length_iotaArgs']; omega)
        rw [iotaEs_take_fst hxs, iotaEs_take_snd_bv hxs (Nat.le_of_lt hrN),
          iotaEs_getElem_bv hxs hrN (by omega)]
        exact this
      · obtain ⟨i, rfl⟩ : ∃ i, r = recNB d + i := ⟨r - recNB d, by omega⟩
        have hiK : i < c.indices.length := by omega
        obtain ⟨d0, hd0, hd0ty, hd0sl, -⟩ := hdom i (by simp; omega) (by omega) (by simp; omega)
        exact iota_idx_domG hrG hls hq hΔ hxs hiK
          (motive_stageG hrG hls hq hargs hApre hΔ W hctxM i (Nat.le_of_lt hiK))
          (Valuation.WF.pushList _ (xs.take i) hwρ (by simp; omega)
            (fun x hx => hxw x (List.mem_of_mem_take hx))) (by simp; omega) hd0 hd0ty hd0sl
          (by omega)
    · obtain rfl : r = recNB d + c.indices.length := by omega
      have hS := argsEq_prefix (hargs.subst hΔ W) (r := recNB d + c.indices.length)
        (by rw [length_recArgTys, hlenI]; omega)
      rw [← List.map_take, ← iotaEsA_take_fst (Tj := Tj) (ρ := ρ) (X := X) hxs] at hS
      exact iota_major_domA hr hls hq hc hn hname hlsH hlenH hpH hcargs hmaj hΔ W hwρ hxs
        hpsT hXty hXo hDc hS hr'
  · -- the witness
    intro xs' hxs'
    unfold iotaEsA at hxs'
    obtain ⟨xs₀, x, rfl, -, hx⟩ := Forall₂.append_single_inv hxs'
    obtain ⟨k, hk, rfl⟩ := hx
    rw [hesσ]
    exact hwit xs₀ k (by have : K' ≤ k := hk; omega)
  · -- the leaf
    intro xs' hxs'
    have hxs'' := hxs'
    unfold iotaEsA at hxs''
    obtain ⟨xs₀, x, rfl, hxs₀, hx⟩ := Forall₂.append_single_inv hxs''
    obtain ⟨k, hk, rfl⟩ := hx
    have hagree : ∀ i < ((iotaCtx d c).map (·.instL ls)).reverse.length,
        iotaStage d ((iotaArgsA d Tj c ls).map (·.subst σ))
          (((iotaHeadArgs d Tj c ls).drop dH.params.length).map (·.subst σ)) i = σ i := by
      intro i hi
      simp only [iotaStage]
      rw [← List.map_take, iotaArgsA_take_bv, hHdrop, ← List.map_append,
        show bvars (recNB d) c.fields.length ++ bvars c.fields.length 0 =
          bvars (recNB d + c.fields.length) 0 by
            simpa using VExpr.bvars_append (recNB d) c.fields.length 0]
      exact consList_bvars_map (by omega)
    have hst' := SubstEq.congr_right W fun i hi => (hagree i hi).symm
    obtain ⟨B, hBt⟩ := hrG.body' hls hq
    have hI2 := (hm'.lift hΔ hK1).stage hΔ hΓ hBt hst'
    rw [hesσ]
    have hl₀ : xs₀.length = recNB d + c.indices.length := by
      have := Lean4Lean.List.Forall₂.length_eq hxs₀
      simp only [List.length_append, List.length_map, length_bvars, List.length_zip,
        length_idxArgs, hxs, Nat.min_self] at this; omega
    have hbt := Forall₂.take' (recNB d) hxs₀
    rw [List.take_append_of_le_length (by simp),
      List.take_of_length_le (l := (bvars (recNB d) c.fields.length).map fun a => (a, vslot ρ a))
        (by simp)] at hbt
    have hF1 := forall₂_liftOf_le (g := Prod.snd) hΔ hbt (fun p hp => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
      obtain ⟨i, hi, rfl⟩ := mem_bvars ha
      exact ⟨(hIv _ (by omega)).wf, hK3 _ (by simp only [iotaEsA, List.mem_append, List.mem_map]; exact .inl (.inl ⟨_, ha, rfl⟩))⟩)
    rw [List.map_map] at hF1
    have hF2 := hleafX k (by have : K' ≤ k := hk; omega)
    have hF := Forall₂.append' hF1 hF2
    rw [show ((bvars (recNB d) c.fields.length).map ((fun p : VExpr × TShape => p.2) ∘
        fun a => (a, vslot ρ a))) = (bvars (recNB d) c.fields.length).map (vslot ρ) from rfl,
      ← List.map_append, show bvars (recNB d) c.fields.length ++ bvars c.fields.length 0 =
      bvars (recNB d + c.fields.length) 0 by
        simpa using VExpr.bvars_append (recNB d) c.fields.length 0] at hF
    refine hI2.mono_val hΔ fun i _ hlk => ?_
    have hi := hlk.lt
    rw [hΓl] at hi
    have e1 : (xs₀ ++ [(Shape.T (X.2.lift k))]).take (recNB d) = xs₀.take (recNB d) := by
      rw [List.take_append_of_le_length (by omega)]
    have e2 : (xs₀ ++ [(Shape.T (X.2.lift k))]).getLast?.getD TShape.bot =
        Shape.T (X.2.lift k) := by
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.getD_some]
    have hsrc : fieldSrc d ls c = none := by simp [fieldSrc, hr.1.rel hls]
    simp only [iotaVal, iotaList, hsrc, fieldVals, e1, e2]
    have := Valuation.ofList_le hF i
    rwa [ofList_bvars_map hi] at this
  · -- the code, replayed along the recursor's telescope
    intro xs' hxs'
    have hxl' : xs'.length = recNB d + c.indices.length + 1 :=
      (Lean4Lean.List.Forall₂.length_eq hxs').trans hesl
    have hpos : ∀ r (h1 : r < (iotaEsA d Tj c ls ρ xs X).length) (h2 : r < xs'.length),
        ((iotaEsA d Tj c ls ρ xs X)[r]).2.LE Δ xs'[r] := fun r h1 h2 =>
      (Forall₂.getElem' hxs' r h2 h1).le hΔ (hmem _ (List.getElem_mem _)).wf
        (hK3 _ (List.getElem_mem _))
    have hval : ∀ v (hv : v < xs'.length), Valuation.ofList xs' v = xs'[xs'.length - 1 - v] :=
      fun v hv => Valuation.ofList_lt xs' hv
    have hval' : ∀ v r (hv : v < xs'.length) (hr : r < xs'.length), r = xs'.length - 1 - v →
        Valuation.ofList xs' v = xs'[r] := by
      intro v r hv hr e; subst e; exact Valuation.ofList_lt xs' hv
    have hRl : (recArgTys d j Tj ls).length = recNB d + c.indices.length + 1 := by
      rw [length_recArgTys, hlenI]
    have hlE : (iotaEs d c ls ρ xs X).length = recNB d + c.indices.length + 1 := by
      have := congrArg List.length (iotaEs_fst (d := d) (c := c) (ls := ls) (ρ := ρ) (X := X) hxs)
      rw [List.length_map, length_iotaArgs'] at this; exact this
    rw [hesσ]
    have hargsΔ := hargs.subst hΔ W
    -- the motive's variable
    have hMv : 1 + Tj.indices.length + d.allCtors.length + (d.allTypes.length - 1 - j) <
        (recArgTys d j Tj ls).reverse.length := by simp [hRl, recNB]; omega
    obtain ⟨_, hlkM'⟩ := exists_lookup hMv
    have hf2 : Interp Δ (recArgTys d j Tj ls).reverse
        (.bvar (1 + Tj.indices.length + d.allCtors.length + (d.allTypes.length - 1 - j)))
        (Subst.dflt.consList ((iotaArgsA d Tj c ls).map (·.subst σ)))
        (Valuation.ofList xs') (ρ (c.fields.length + d.allCtors.length + (d.allTypes.length - 1 - j))) := by
      refine .bvar hlkM' ?_
      rw [hval _ (by rw [hxl']; simp [recNB] at hMv ⊢; omega)]
      have hpj : d.params.length + j < recNB d := by simp [recNB]; omega
      have := hpos (d.params.length + j) (by rw [hesl]; omega) (by rw [hxl']; omega)
      rw [iotaEsA_getElem hxs (X' := X) (by omega) (by omega) (by omega),
        iotaEs_getElem_bv hxs hpj] at this
      have e1 : ((iotaArgs d c).map (·.instL ls))[d.params.length + j]'(by
          rw [length_iotaArgs']; omega) = .bvar (recNB d - 1 - (d.params.length + j) +
            c.fields.length) := by
        rw [List.getElem_eq_iff]; exact args_getElem?_bv hpj
      simp only [e1, vslot] at this
      rw [show recNB d - 1 - (d.params.length + j) + c.fields.length =
        c.fields.length + d.allCtors.length + (d.allTypes.length - 1 - j) by simp [recNB]; omega]
        at this
      have e2 : xs'.length - 1 - (1 + Tj.indices.length + d.allCtors.length +
          (d.allTypes.length - 1 - j)) = d.params.length + j := by
        rw [hxl']; simp [recNB]; omega
      simp only [e2]; exact this
    -- the indices' variables
    have hbv : ∀ i (hi : i < Tj.indices.length),
        (bvars Tj.indices.length 1)[i]'(by simpa using hi) = .bvar (Tj.indices.length - i) := by
      intro i hi
      rw [List.getElem_eq_iff, bvars_getElem? hi]; congr 2; omega
    have hσ₂ : ∀ v (hv : v < recNB d + c.indices.length + 1) {e : VExpr},
        (iotaArgsA d Tj c ls)[recNB d + c.indices.length - v]? = some e →
        Subst.dflt.consList ((iotaArgsA d Tj c ls).map (·.subst σ)) v = e.subst σ := by
      intro v hv e he
      have hA0 := length_iotaArgsA (d := d) (Tj := Tj) (c := c) (ls := ls)
      rw [consList_lt' _ (by simp only [List.length_map, hA0]; omega), List.getElem_eq_iff,
        List.getElem?_map, List.length_map, length_iotaArgsA,
        show recNB d + c.indices.length + 1 - 1 - v = recNB d + c.indices.length - v by omega, he]
      rfl
    have hrep' := hrep (Γ₂ := (recArgTys d j Tj ls).reverse) (bvars Tj.indices.length 1)
      (by simp [hlenI]) hf2
      (fun i h₂ h => by
        have hi : i < Tj.indices.length := by simpa using h₂
        rw [hbv i hi]
        show Subst.dflt.consList _ _ = _
        refine hσ₂ _ (by omega) ?_
        rw [show recNB d + c.indices.length - (Tj.indices.length - i) = recNB d + i by omega,
          iotaArgsA_getElem? (by omega), args_getElem?_idx (by omega), List.getElem?_eq_getElem])
      (fun i h₂ h => by
        have hi : i < Tj.indices.length := by simpa using h₂
        rw [hbv i hi]
        obtain ⟨_, hlk⟩ := exists_lookup (Γ := (recArgTys d j Tj ls).reverse)
          (i := Tj.indices.length - i) (by simp [hRl]; omega)
        refine .bvar hlk ?_
        rw [hval' _ (recNB d + i) (by rw [hxl']; omega) (by rw [hxl']; omega) (by rw [hxl']; omega)]
        have := hpos (recNB d + i) (by rw [hesl]; omega) (by rw [hxl']; omega)
        rw [iotaEsA_getElem hxs (X' := X) (by omega) (by omega) (by omega),
          iotaEs_getElem_idx hxs (by omega)] at this
        exact this)
      (fun i h₂ hD => by
        have hi : i < Tj.indices.length := by simpa using h₂
        rw [hbv i hi]
        have hr' : recNB d + i < (recArgTys d j Tj ls).length := by rw [hRl]; omega
        have hlk := lookup_tele hr'
        rw [show (recArgTys d j Tj ls).length - 1 - (recNB d + i) = Tj.indices.length - i by
          rw [hRl]; omega] at hlk
        refine ⟨_, VEnv.IsDefEq.bvar hlk, ?_⟩
        have e := subst_liftN_take (L := (iotaArgsA d Tj c ls).map (·.subst σ))
          (e := (recArgTys d j Tj ls)[recNB d + i]) (r := recNB d + i)
        rw [show ((iotaArgsA d Tj c ls).map (·.subst σ)).length =
          (recArgTys d j Tj ls).length by rw [hRl, List.length_map, length_iotaArgsA]] at e
        rw [e, ← teleEntry_eq hr', recArgTys_teleEntryG hi]
        obtain ⟨hΨ, u', hIs⟩ := idxTy_typedG hrG hls hi
        rw [← List.map_take, iotaArgsA_take (by omega), subst_relift hΨ hIs
          (l₂ := Lift.consN (Lift.skipN .refl (d.allTypes.length + d.allCtors.length +
            c.fields.length)) i)
          (σ₂ := σ.consList (((idxArgs d c ls).take i).map (·.subst σ)))
          (fun v hv => (stage_agree (d := d) (c := c) (ls := ls) (σ := σ) (by omega) v
            (by simp at hv; omega)).symm),
          ← getElem_liftTele_lift' (by simp; omega)]
        obtain ⟨_, hDt⟩ := tele_entry_ctx hctxM (i := i) (by simp; omega)
        exact .refl (hDt.Lsubst hΔ (motive_stageG hrG hls hq hargs hApre hΔ W hctxM i (by omega))))
    -- the major premise
    have hrK : recNB d + c.indices.length < (recArgTys d j Tj ls).length := by rw [hRl]; omega
    have hlk0 := lookup_tele hrK
    rw [show (recArgTys d j Tj ls).length - 1 - (recNB d + c.indices.length) = 0 by rw [hRl]; omega,
      show (recArgTys d j Tj ls).length - (recNB d + c.indices.length) = 1 by rw [hRl]; omega] at hlk0
    have hX0 : X.LE Δ (Valuation.ofList xs' 0) := by
      rw [hval' 0 (recNB d + c.indices.length) (by rw [hxl']; omega) (by rw [hxl']; omega)
        (by rw [hxl']; omega)]
      have := hpos (recNB d + c.indices.length) (by rw [hesl]; omega) (by rw [hxl']; omega)
      rw [iotaEsA_getElem_major hxs] at this; exact this
    have hlab0 : (VExpr.bvar 0).subst
        (Subst.dflt.consList ((iotaArgsA d Tj c ls).map (·.subst σ))) =
        (iotaMajorA d Tj c ls).subst σ := by
      show Subst.dflt.consList _ 0 = _
      refine hσ₂ 0 (by omega) ?_
      rw [Nat.sub_zero, iotaArgsA_eq, List.getElem?_append_right (by simp)]; simp
    have hTy0 : TyEq Δ AG ((((recArgTys d j Tj ls)[recNB d + c.indices.length]).liftN 1).subst
        (Subst.dflt.consList ((iotaArgsA d Tj c ls).map (·.subst σ)))) := by
      have e := subst_liftN_take (L := (iotaArgsA d Tj c ls).map (·.subst σ))
        (e := (recArgTys d j Tj ls)[recNB d + c.indices.length]) (r := recNB d + c.indices.length)
      rw [show ((iotaArgsA d Tj c ls).map (·.subst σ)).length -
          (recNB d + c.indices.length) = 1 by rw [List.length_map, length_iotaArgsA]; omega] at e
      have hag := stage_agree (d := d) (c := c) (ls := ls) (σ := σ) (Nat.le_refl _)
      rw [e, ← teleEntry_eq hrK]
      rw [hlenI] at hag ⊢
      rw [recArgTys_teleEntry_majorA hn hname, ← List.map_take, iotaArgsA_take (by omega),
        ← subst_relift' (t := majTA d Tj ls TH) (majTA_closed hn hargsC)
          (l₁ := Lift.consN (Lift.skipN .refl (d.allTypes.length + d.allCtors.length +
            c.fields.length)) Tj.indices.length)
          (σ₁ := σ.consList (((idxArgs d c ls).take Tj.indices.length).map (·.subst σ)))
          (fun v hv => hag v hv),
        majTA_lift hn hname, List.take_of_length_le (by simp [hlenI])]
      exact hAG
    unfold recCod
    exact .app hrep' (.bvar hlk0 hX0) (by rw [hlab0]; exact hevG) hle'
      (.of_typed (VEnv.IsDefEq.bvar hlk0) hTy0)
  · rw [hesσ]
    refine ⟨hdty, ?_⟩
    rw [recCod_subst_argsA hlenI hj]
    have hdf := hr.iota_defeq_at hls hlen hq hlenI hj hΔ W
    rw [subst_appN] at hdf
    exact TShape.Slot.defeq hΔ ⟨hsl.1.lift_subject hΔ hK1, hsl.2⟩ hdf

theorem iota_fromA {rn d j Tj} (hr : RecSpecA rn d j Tj) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.recUVars)
    (hδ : LModel.δ rn = none) (hi : LModel.env.inducts rn = none) {q : Nat} {c : VConstructor}
    (hq : d.allCtors[q]? = some (j, c)) (hcδ : LModel.δ c.name = none)
    (hci : LModel.env.inducts c.name = none) (heta : ¬IsEtaCtor c.name)
    (hsem : ∀ {dH tH TH cH}, CtorSpec c.name dH tH TH cH → HeadSem d Tj c ls dH cH)
    (hty : SoundTy ((iotaCtx d c).map (·.instL ls)).reverse ((iotaBody d q c).instL ls)
      (iotaTyA d j Tj c ls))
    (hBty : ∀ {i A}, Lookup ((iotaCtx d c).map (·.instL ls)).reverse i A →
      TypedAt ((iotaCtx d c).map (·.instL ls)).reverse A .type)
    {Δ σ ρ} (hAdm : Adm Δ ((iotaCtx d c).map (·.instL ls)).reverse σ ρ) {m : TShape}
    (h : Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse ((iotaBody d q c).instL ls) σ ρ m) :
    Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse
      (.appN (.const rn ls) (iotaArgsA d Tj c ls)) σ ρ m :=
  iota_fromAG hr hls hlen hδ hi hq hcδ hci (.inl heta) hsem hty hBty hAdm h

/-- **An auxiliary type's iota rule is sound**: both directions under the binders, lifted over
them, given the right side's semantic typing, the clause conditions of both sides and the head's
semantic facts. -/
theorem iota_soundEqA {rn d j Tj} (hr : RecSpecA rn d j Tj) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.recUVars)
    (hδ : LModel.δ rn = none) (hi : LModel.env.inducts rn = none) {q : Nat} {c : VConstructor}
    (hq : d.allCtors[q]? = some (j, c)) (hcδ : LModel.δ c.name = none)
    (hci : LModel.env.inducts c.name = none)
    (hcase : ¬IsEtaCtor c.name ∨ IsEtaCtor c.name ∧ HeadProjAllowed d Tj ls c)
    (hsem : ∀ {dH tH TH cH}, CtorSpec c.name dH tH TH cH → HeadSem d Tj c ls dH cH)
    (hpL : (VExpr.lams ((iotaCtx d c).map (·.instL ls))
      (.appN (.const rn ls) (iotaArgsA d Tj c ls))).Pinned [])
    (hpR : (VExpr.lams ((iotaCtx d c).map (·.instL ls)) ((iotaBody d q c).instL ls)).Pinned [])
    (htyR : SoundTy [] (.lams ((iotaCtx d c).map (·.instL ls)) ((iotaBody d q c).instL ls))
      (.foralls ((iotaCtx d c).map (·.instL ls)) (iotaTyA d j Tj c ls))) :
    SoundEq [] (.lams ((iotaCtx d c).map (·.instL ls))
        (.appN (.const rn ls) (iotaArgsA d Tj c ls)))
      (.lams ((iotaCtx d c).map (·.instL ls)) ((iotaBody d q c).instL ls)) := by
  have hrG : RecSpecG rn d j Tj := .inr hr
  have hctx := hrG.ctx' hls hq
  have hctx' : ⊢ (((iotaCtx d c).map (·.instL ls)).reverse ++ []) := by simpa using hctx
  have hbody := hr.1.bodyTy hq hls hlen
  obtain ⟨_, hT⟩ := hbody.LisType hctx
  have hty := SoundTy.lams_inv _ hctx' (by simpa using hbody) (by simpa using hT) hpR htyR
  rw [List.append_nil] at hty
  have hBty := CtxTypedAt.lams _ hctx' (fun _ _ h => nomatch h) hpR
  rw [List.append_nil] at hBty
  refine sound_lams_eq _ hctx' hpL fun Δ σ ρ hAdm m => ?_
  rw [List.append_nil] at hAdm ⊢
  exact ⟨iota_toA hr hls hlen hδ hi hq hcδ hci hAdm,
    iota_fromAG hr hls hlen hδ hi hq hcδ hci hcase hsem hty (hBty _ _) hAdm⟩

/-- The iota rules of auxiliary types the model proves: at an auxiliary type's recursor, at a
constructor whose head is not a structure's with η, given the head's semantic facts. -/
def IsAuxIota (df : VDefEq) (ls : List VLevel) : Prop :=
  ∃ rn d j Tj q c, RecSpecA rn d j Tj ∧ d.allCtors[q]? = some (j, c) ∧
    df = d.iotaRule d.recLevels d.motiveLevel (VLevel.params d.recUVars) q j c ∧
    LModel.δ rn = none ∧ LModel.env.inducts rn = none ∧ LModel.δ c.name = none ∧
    LModel.env.inducts c.name = none ∧ ¬IsEtaCtor c.name ∧
    (ls.length = d.recUVars → ∀ {dH tH TH cH}, CtorSpec c.name dH tH TH cH →
      HeadSem d Tj c ls dH cH)

theorem IsAuxIota.soundEq {df : VDefEq} {ls : List VLevel} (h : IsAuxIota df ls)
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = df.uvars)
    (hpL : (df.lhs.instL ls).Pinned []) (hpR : (df.rhs.instL ls).Pinned [])
    (htyR : SoundTy [] (df.rhs.instL ls) (df.type.instL ls)) :
    SoundEq [] (df.lhs.instL ls) (df.rhs.instL ls) := by
  obtain ⟨rn, d, j, Tj, q, c, hr, hq, rfl, hδ, hi, hcδ, hci, heta, hsem⟩ := h
  have hlen' : ls.length = d.recUVars := by simpa [VInductDecl.iotaRule] using hlen
  obtain ⟨dH, tH, TH, cH, -, hH⟩ := hr.1.head hq
  obtain ⟨-, -, -, -, -, ⟨n, hn, -, -⟩, -⟩ := hH hls hlen'
  obtain ⟨eL, eT, eR⟩ := iotaRuleA_instL (c := c) (q := q) (RecSpecG.ty (.inr hr)) hn hlen'
  rw [eL, hr.1.name] at hpL ⊢
  rw [eR] at hpR htyR ⊢
  rw [eT] at htyR
  exact iota_soundEqA hr hls hlen' hδ hi hq hcδ hci (.inl heta) (hsem hlen') hpL hpR htyR

/-- **The iota rules of structures with η the model proves**: of a recursor that eliminates into
every sort, of a block's own type or an auxiliary one, at a constructor with η of an informative
instance whose projections are allowed, given the head's semantic facts for an auxiliary type. -/
def IsEtaIota (df : VDefEq) (ls : List VLevel) : Prop :=
  ∃ rn d j Tj q c, RecSpecG rn d j Tj ∧ d.allCtors[q]? = some (j, c) ∧
    df = d.iotaRule d.recLevels d.motiveLevel (VLevel.params d.recUVars) q j c ∧
    LModel.δ rn = none ∧ LModel.env.inducts rn = none ∧ LModel.δ c.name = none ∧
    LModel.env.inducts c.name = none ∧
    (Univ.mk (d.level.inst (d.recLevels.map (·.inst ls)))).rel = true ∧ IsEtaCtor c.name ∧
    HeadProjAllowed d Tj ls c ∧
    (RecSpecA rn d j Tj → ls.length = d.recUVars → ∀ {dH tH TH cH},
      CtorSpec c.name dH tH TH cH → HeadSem d Tj c ls dH cH)

theorem IsEtaIota.soundEq {df : VDefEq} {ls : List VLevel} (h : IsEtaIota df ls)
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = df.uvars)
    (hpL : (df.lhs.instL ls).Pinned []) (hpR : (df.rhs.instL ls).Pinned [])
    (htyR : SoundTy [] (df.rhs.instL ls) (df.type.instL ls)) :
    SoundEq [] (df.lhs.instL ls) (df.rhs.instL ls) := by
  obtain ⟨rn, d, j, Tj, q, c, hr, hq, rfl, hδ, hi, hcδ, hci, hrel, heta, hpa, hsem⟩ := h
  rcases hr with hr | hr
  · rw [hr.iotaRule_eq] at hlen hpL hpR htyR ⊢
    simp only [instL_lams, instL_foralls', instL_appN, VExpr.instL] at hpL hpR htyR ⊢
    rw [VLevel.inst_map_id hlen] at hpL ⊢
    exact iota_soundEq hr hls hlen hδ hi hq hcδ hci (.inl ⟨hrel, .inr ⟨heta, hpa⟩⟩) hpL hpR htyR
  · have hlen' : ls.length = d.recUVars := by simpa [VInductDecl.iotaRule] using hlen
    obtain ⟨dH, tH, TH, cH, -, hH⟩ := hr.1.head hq
    obtain ⟨-, -, -, -, -, ⟨n, hn, -, -⟩, -⟩ := hH hls hlen'
    obtain ⟨eL, eT, eR⟩ := iotaRuleA_instL (c := c) (q := q) (RecSpecG.ty (.inr hr)) hn hlen'
    rw [eL, hr.1.name] at hpL ⊢
    rw [eR] at hpR htyR ⊢
    rw [eT] at htyR
    exact iota_soundEqA hr hls hlen' hδ hi hq hcδ hci (.inr ⟨heta, hpa⟩) (hsem hr hlen') hpL hpR
      htyR

end Lean4Lean.Labelled
