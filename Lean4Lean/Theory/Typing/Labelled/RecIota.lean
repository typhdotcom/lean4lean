import Lean4Lean.Theory.Typing.Labelled.RecConst

/-! # The iota rules of a recursor

A recursor's curried shape is a curried graph whose saturated applications are approximants of the
iota rule's right side, for the constructor the major premise's input is a shape of (`recOut`):
that family is closed under what curried graphs need (`recOut_curriedOut`,
`recOut_compat`), so a lookup through the recursor's shape at arguments lands below an
approximant of the right side at those arguments' labels and approximants (`recSpine_inv`). -/

namespace Lean4Lean.Labelled
set_option linter.unusedSectionVars false
open VExpr
variable [LModel]

/-- What a saturated recursor application offers at arguments `p` and inputs `xs`: `⊥`, or an
approximant of the iota rule's right side for the constructor the major premise's input is a shape
of, at the arguments' and that shape's field labels. -/
def recOut (d : VInductDecl) (j : Nat) (Tj : VInductiveType) (ls : List VLevel)
    (Δ p : List VExpr) (xs : List TShape) (m : TShape) : Prop :=
  m.2 = .bot ∨ ArgsEq Δ (recArgTys d j Tj ls) p p ∧ ∃ q c fs,
    RecWitness Δ d j Tj ls p xs q c fs ∧
    Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse ((iotaBody d q c).instL ls)
      (iotaStage d p fs) (iotaVal d c.fields.length (fieldSrc d ls c) xs) m

/-- A constructor shape's labels. -/
def TShape.ctorLabels : TShape → Option (Name × List VLevel × List VExpr × List VExpr)
  | ⟨_+1, .ctor cn ls ps fl _⟩ => some (cn, ls, ps, fl)
  | _ => none

section
variable {rn : Name} {d : VInductDecl} {j : Nat} {Tj : VInductiveType} {ls : List VLevel}
  (hr : RecSpecG rn d j Tj) (hls : ∀ l ∈ ls, l.WF LModel.U)
include hr hls

/-- The valuation of the iota rule's right side, at well-formed inputs. -/
theorem iotaVal_wf {Δ Γ : List VExpr} {m : Nat} {src} {xs : List TShape}
    (hxs : ∀ x ∈ xs, x.WF Δ) : (iotaVal d m src xs).WF Δ Γ :=
  Valuation.ofList_wf (iotaList_wf hxs)

/-- The iota stage at related arguments and related field labels. -/
theorem iotaStage_congr {Δ : List VExpr} (hΔ : ⊢ Δ) {p p' : List VExpr} {xs : List TShape}
    {q c fs} (hp : ArgsEq Δ (recArgTys d j Tj ls) p p')
    (h : RecWitness Δ d j Tj ls p xs q c fs) :
    SubstEq Δ (Subst.dflt.consList (p.take d.params.length ++ fs))
      (Subst.dflt.consList (p'.take d.params.length ++ fs))
      (ctorTele d c (d.recLevels.map (·.inst ls))) ∧
    CtorLabelEq Δ c.name (headLvls Tj (d.recLevels.map (·.inst ls)))
      (headPs Tj (d.recLevels.map (·.inst ls)) (p.take d.params.length)) fs c.name
      (headLvls Tj (d.recLevels.map (·.inst ls)))
      (headPs Tj (d.recLevels.map (·.inst ls)) (p'.take d.params.length)) fs := by
  obtain ⟨hq, hW⟩ := h
  have hn : d.params.length ≤ recNB d := by simp [recNB]; omega
  have hlt := recNB_le (d := d) (j := j) (Tj := Tj) (ls := ls)
  have hpre := params_substEq hp
  have hp1 := hp.1; have hp2 := hp.2.1
  have hlp : (p.take d.params.length).length = d.params.length := by
    simp only [List.length_take]; omega
  have hlp' : (p'.take d.params.length).length = d.params.length := by
    simp only [List.length_take]; omega
  have ⟨hfl, W0⟩ : fs.length = c.fields.length ∧ SubstEq Δ
      (Subst.dflt.consList (p.take d.params.length ++ fs))
      (Subst.dflt.consList (p.take d.params.length ++ fs))
      (ctorTele d c (d.recLevels.map (·.inst ls))) := by
    rcases hW with ⟨-, -, k, lsc, psc, fl, fv, hx, hcl⟩ | ⟨-, -, -, hfl, W0, -⟩ |
        ⟨-, -, -, e, -, hcl⟩
    · obtain ⟨hfl, -, W0⟩ := hr.lab_pair hls hq hΔ hlp hlp hpre.left (hcl.symm hΔ).refl_l
      exact ⟨hfl, W0⟩
    · exact ⟨hfl, W0⟩
    · obtain ⟨hfl, -, W0⟩ := hr.lab_pair hls hq hΔ hlp hlp hpre.left (hcl.symm hΔ).refl_l
      exact ⟨hfl, W0⟩
  have htele : LModel.env.IsTele LModel.U [] (ctorArgTys d c (d.recLevels.map (·.inst ls))) :=
    isTele_of_onCtx W0.wf
  have W : SubstEq Δ (Subst.dflt.consList (p.take d.params.length ++ fs))
      (Subst.dflt.consList (p'.take d.params.length ++ fs))
      (ctorTele d c (d.recLevels.map (·.inst ls))) := by
    suffices H : SubstEq Δ (Subst.dflt.consList (p.take d.params.length ++ fs))
        (Subst.dflt.consList (p'.take d.params.length ++ fs))
        ((ctorArgTys d c (d.recLevels.map (·.inst ls))).reverse ++ []) by simpa [ctorTele] using H
    refine SubstEq.ofGetElemDF' (Δ := []) (σ := Subst.dflt) (σ' := Subst.dflt) .nil _ rfl htele
      (by simp [hlp, hfl]) (by simp [hlp', hfl]) fun r h h' h'' => ?_
    simp only [List.length_append, hlp, hlp'] at h h' h''
    rcases Nat.lt_or_ge r d.params.length with hr' | hr'
    · have := SubstEq.getElemDF' (Δ := []) _ rfl (by rw [List.append_nil]; exact hpre)
        (by simp [hlp]) (by simp [hlp']) r (by omega) (by omega) (by simp; omega)
      rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
        List.take_append_of_le_length (by omega)]
      simp only [ctorArgTys, List.map_append, List.getElem_append_left (by simp; omega :
        r < (d.params.map (·.instL (d.recLevels.map (·.inst ls)))).length)]
      simpa using this
    · have := SubstEq.getElemDF' (Δ := []) _ rfl (by rw [List.append_nil]; exact W0)
        (by simp [hlp, hfl, ctorArgTys]) (by simp [hlp, hfl, ctorArgTys]) r (by simp [hlp]; omega)
        (by simp [hlp]; omega) (by simp [ctorArgTys]; omega)
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      rw [List.getElem_append_right (by omega)] at this
      simp only [hlp, hlp'] at this ⊢
      exact this
  exact ⟨W, hr.lab_mk hls hq hΔ hlp hlp' hpre hfl hfl W⟩

/-- **The recursor's saturated applications form a family of curried graphs.** -/
theorem recOut_curriedOut : CurriedIOut (recOut d j Tj ls) (recArgTys d j Tj ls) where
  bot := .inl (by cases ‹Nat› <;> rfl)
  mono {Δ p xs m m'} hΔ hle h := by
    rcases h with hb | ⟨hp, q, c, fs, hW, hI⟩
    · exact .inl (TShape.le_bot hΔ hb hle)
    · exact .inr ⟨hp, q, c, fs, hW, hI.mono hΔ hle⟩
  lift {Δ p xs m K} hΔ hK _ h := by
    rcases h with hb | ⟨hp, q, c, fs, hW, hI⟩
    · exact .inl (show Shape.lift K m.2 = .bot by rw [hb]; exact Shape.lift_bot)
    · exact .inr ⟨hp, q, c, fs, hW, Interp.lift hΔ hK hI⟩
  join {Δ p xs n x y} hΔ hxs _ _ _ hx hy := by
    rcases hx with hb | ⟨hp, q, c, fs, hW, hI⟩
    · have : x = .bot := hb; subst this; rwa [Shape.bot_join]
    rcases hy with hb | ⟨-, q', c', fs', hW', hI'⟩
    · have : y = .bot := hb; subst this; rw [Shape.join_bot]
      exact .inr ⟨hp, q, c, fs, hW, hI⟩
    obtain ⟨rfl, rfl, hst, -⟩ := RecWitness.pair hr hls hΔ hp (forall₂_compat_refl hΔ hxs) hW hW'
    have hq := hW.1
    obtain ⟨B, hB⟩ := hr.body' hls hq
    have hctx := hr.ctx' hls hq
    have hI'' := hI'.stage hΔ hctx hB (hst.symm hΔ)
    have hj := ((VEnv.IsDefEq.dir hctx hB).1.join hΔ hst.left (iotaVal_wf hr hls hxs) hI hI'').2
    exact .inr ⟨hp, _, _, fs, hW, TShape.join_T ▸ hj⟩
  subst {Δ Θ τ p xs m} hΘ V h := by
    rcases h with hb | ⟨hp, q, c, fs, hW, hI⟩
    · exact .inl (show Shape.subst m.2 τ = .bot by rw [hb]; exact Shape.subst_bot)
    refine .inr ⟨hp.subst hΘ V, q, c, fs.map (·.subst τ), hW.subst hΘ V, ?_⟩
    have := hI.subst hΘ V
    rwa [← iotaStage_map, ← iotaVal_map] at this
  congr {Δ p p' xs m} hΔ hp' h := by
    rcases h with hb | ⟨hp, q, c, fs, hW, hI⟩
    · exact .inl hb
    obtain ⟨hfs, hcl⟩ := iotaStage_congr hr hls hΔ hp' hW
    obtain ⟨hq, hW₀⟩ := hW
    have hpl := recNB_le (d := d) (j := j) (Tj := Tj) (ls := ls)
    have hf : fs.length = c.fields.length := by
      have hlp : (p.take d.params.length).length = d.params.length := by
        rw [List.length_take, hp'.1]; simp [recNB] at hpl ⊢; omega
      have hlp' : (p'.take d.params.length).length = d.params.length := by
        rw [List.length_take, hp'.2.1]; simp [recNB] at hpl ⊢; omega
      exact (hr.lab_pair hls hq hΔ hlp hlp' (params_substEq hp') hcl).1
    have hst := hr.iotaStage_substEq hls hq hp' hfs hf hf
    obtain ⟨B, hB⟩ := hr.body' hls hq
    refine .inr ⟨⟨hp'.2.1, hp'.2.1, (hp'.2.2.symm hΔ).left⟩, q, c, fs, ⟨hq, ?_⟩,
      hI.stage hΔ (hr.ctx' hls hq) hB hst⟩
    rcases hW₀ with ⟨hrel, hne, k, lsc, psc, fl, fv, hx, hcl₀⟩ | hP | ⟨e1, e2, e3, e, he, hclE⟩
    · exact .inl ⟨hrel, hne, k, lsc, psc, fl, fv, hx, hcl₀.trans hΔ hcl⟩
    rotate_left
    · have hne' : p' ≠ [] := by
        rintro rfl; have := hp'.2.1; simp at this; omega
      obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 (List.getLast?_isSome.2 hne')
      have hmid := hr.etaProj_congr hls hq e2 e3 hΔ hp' he he'
      exact .inr (.inr ⟨e1, e2, e3, e', he', ((hmid.symm hΔ).trans hΔ hclE).trans hΔ hcl⟩)
    · refine .inr (.inl ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, (hfs.symm hΔ).left,
        fun i a b' ha hb' => ?_⟩)
      have hRl : recNB d + i < (recArgTys d j Tj ls).length := by
        have := (List.getElem?_eq_some_iff.1 hb').1; rw [hp'.2.1] at this; exact this
      obtain ⟨b, hb⟩ : ∃ b, p[recNB d + i]? = some b :=
        ⟨_, List.getElem?_eq_getElem (by rw [hp'.1]; exact hRl)⟩
      have h1 := hP.2.2.2.2.2 i a b ha hb
      have hdf := SubstEq.getElemDF' (Δ := []) (As := recArgTys d j Tj ls) _ rfl
        (by rw [List.append_nil]; exact hp'.2.2) hp'.1 hp'.2.1 (recNB d + i) (by rw [hp'.1]; exact hRl)
        (by rw [hp'.2.1]; exact hRl) hRl
      rw [Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hb),
        Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hb')] at hdf
      have hte : teleEntry (recArgTys d j Tj ls) (recNB d + i) =
          (recArgTys d j Tj ls)[recNB d + i] := by
        simp [teleEntry, List.getElem?_eq_getElem hRl]
      -- the constructor's index at the two parameter lists
      have hr0 := hr.own_of_rel hls hP.1
      have hcI := hr0.1.ctors hq
      have hlsR : ∀ l ∈ d.recLevels.map (·.inst ls), l.WF LModel.U := by
        intro l hl; obtain ⟨l₀, -, rfl⟩ := List.mem_map.1 hl; exact VLevel.WF.inst hls
      have hlenL : (d.recLevels.map (·.inst ls)).length = d.uvars := by
        simp [VInductDecl.recLevels_length]
      have hiI : i < c.indices.length := (List.getElem?_eq_some_iff.1 ha).1
      have hiT : i < Tj.indices.length := by rw [← hcI.1.indLen]; exact hiI
      have hty := hcI.index_typed hlsR hlenL ha
      have hcong := hty.Lsubst' hΔ hfs
      obtain ⟨_, hconv⟩ := idxTy_conv hr0 hls hΔ ⟨hp'.1, hp'.1, hp'.2.2.left⟩ hP.2.2.2.1
        hP.2.2.2.2.2 hiI hiT
      rw [← hte] at hdf
      have h2 := ((hconv.defeqDF hcong).symm.trans (h1.trans hdf))
      rw [hte] at h2 ⊢
      have eT := List.take_append_drop (recNB d + i) (recArgTys d j Tj ls)
      rw [List.drop_eq_getElem_cons hRl] at eT
      have hTT := hr.tele' hls; rw [← eT] at hTT
      obtain ⟨u, hTu⟩ := tele_entry hTT
      have hpre := (show ArgsEq Δ ((recArgTys d j Tj ls).take (recNB d + i) ++
          (recArgTys d j Tj ls).drop (recNB d + i)) p p' by
        rw [List.take_append_drop]; exact hp').takeLen
      rw [List.length_take, Nat.min_eq_left (by omega)] at hpre
      exact (hTu.Lsubst' hΔ hpre.2.2).defeqDF h2
  inp {Δ p xs xs' m} hΔ hx h := by
    rcases h with hb | ⟨hp, q, c, fs, hW, hI⟩
    · exact .inl hb
    have hlast := Forall₂.getLast_getD (a := TShape.bot) (b := TShape.bot)
      (TShape.LE.refl (TShape.WF.bot (n := 0))) hx
    have hmono := hI.mono_val hΔ fun {i _} _ => Valuation.ofList_le (iotaList_le hΔ hx) i
    obtain ⟨hq, ⟨hrel, hne, k, lsc, psc, fl, fv, hxl, hcl⟩ | hP⟩ := hW
    · rw [hxl] at hlast
      obtain ⟨k', ls', ps', fl', fv', hxl', hcl', hfv⟩ := TShape.ctor_le hΔ hlast
      exact .inr ⟨hp, q, c, fs, ⟨hq, .inl ⟨hrel, hne, k', ls', ps', fl', fv', hxl',
        (hcl'.symm hΔ).trans hΔ hcl⟩⟩, hmono⟩
    · exact .inr ⟨hp, q, c, fs, ⟨hq, .inr hP⟩, hmono⟩

/-- **Saturated recursor applications at related arguments and compatible inputs are
compatible**: the constructor is the same, the stages are related, and the right side is
directed. -/
theorem recOut_compat : CurriedICompat (recOut d j Tj ls) (recArgTys d j Tj ls) := by
  intro Δ p p' xs xs' n x y hΔ hp hxs hw hw' hx hy
  rcases hx with hb | ⟨-, q, c, fs, hW, hI⟩
  · have : x = .bot := hb; subst this; exact .bot_left
  rcases hy with hb | ⟨-, q', c', fs', hW', hI'⟩
  · have : y = .bot := hb; subst this; exact .bot_right
  obtain ⟨rfl, rfl, hst, hV⟩ := RecWitness.pair hr hls hΔ hp hxs hW hW'
  have hq := hW.1
  obtain ⟨B, hB⟩ := hr.body' hls hq
  have hctx := hr.ctx' hls hq
  have hI'' := hI'.stage hΔ hctx hB (hst.symm hΔ)
  obtain ⟨hle₁, hle₂, hwJ⟩ := zipJoin_bounds hΔ hV (iotaList_wf hw) (iotaList_wf hw')
  obtain ⟨s, hws, _, hs₁, hs₂⟩ := (VEnv.IsDefEq.dir hctx hB).1 hΔ hst.left
    (Valuation.ofList_wf hwJ) (hI.mono_val hΔ fun {i _} _ => Valuation.ofList_le hle₁ i)
    (hI''.mono_val hΔ fun {i _} _ => Valuation.ofList_le hle₂ i)
  exact TShape.Compat.T.1 (.of_common_upper hΔ hws hs₁ hs₂)

end

/-! ## Spines -/

/-- **Below a constant applied to arguments**, given that every approximant of the constant is
below a curried shape for the family `out`: below a curried shape at the arguments read at the
stage and at approximants of the arguments. -/
theorem spine_invI {out : List VExpr → List VExpr → List TShape → TShape → Prop}
    {Ts : List VExpr} (O : CurriedIOut out Ts) (Oc : CurriedICompat out Ts) (hTs : ⊢ Ts.reverse)
    {Γ Δ : List VExpr} (hΔ : ⊢ Δ) {σ ρ} (W : SubstEq Δ σ σ Γ) {f : VExpr}
    (hbase : ∀ {m}, Interp Δ Γ f σ ρ m → ∃ c, c.WF Δ ∧ CurriedI out Δ [] [] Ts c ∧ m.LE Δ c) :
    ∀ (pre : List VExpr), pre.length ≤ Ts.length →
      ArgsEq Γ (Ts.take pre.length) pre pre →
      ∀ {m : TShape}, Interp Δ Γ (.appN f pre) σ ρ m →
        ∃ c xs, c.WF Δ ∧ (∀ x ∈ xs, x.WF Δ) ∧ List.Forall₂ (fun a x => Interp Δ Γ a σ ρ x) pre xs ∧
          CurriedI out Δ (pre.map (·.subst σ)) xs (Ts.drop pre.length) c ∧ m.LE Δ c := by
  intro pre
  induction pre using snoc_induction with
  | nil =>
    intro _ _ m hm
    obtain ⟨c, hw, hc, hle⟩ := hbase hm
    exact ⟨c, [], hw, by simp, .nil, by simpa using hc, hle⟩
  | snoc pre a ih =>
    intro hk hargs m hm
    simp only [List.length_append, List.length_singleton] at hk hargs ⊢
    rw [appN_append_singleton] at hm
    have hkl : pre.length < Ts.length := by omega
    have hsplit : Ts.take pre.length ++ Ts[pre.length] :: Ts.drop (pre.length + 1) = Ts := by
      rw [← List.drop_eq_getElem_cons hkl, List.take_append_drop]
    rw [List.take_succ_eq_append_getElem hkl] at hargs
    have hpre := hargs.init
    have ha := hargs.last
    cases hm with
    | bot =>
      obtain ⟨_, xs, _, hxs, hargs', _⟩ := ih (by omega) hpre (m := TShape.bot) (.bot (n := 0))
      refine ⟨TShape.bot, xs ++ [TShape.bot], TShape.WF.bot (n := 0), fun x hx => ?_,
        Forall₂.append_single hargs' (.bot (n := 0)), CurriedI.bot O (n := 0), TShape.bot_le' rfl⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact hxs x hx
      · cases List.mem_singleton.1 hx; exact TShape.WF.bot (n := 0)
    | app hFi hxa hev hle hty =>
      obtain ⟨c', xs, hwc', hxs, hargs', hc', hlec'⟩ := ih (by omega) hpre hFi
      rw [List.drop_eq_getElem_cons hkl] at hc'
      have hc0 := hc'
      rcases hc' with hb | ⟨n', A', g', rfl, hA', hg'⟩
      · cases TShape.le_bot hΔ hb hlec'
      have hdom := hlec'.lam_dom
      have hcov := hlec'.lam_decomp hΔ hwc' (TEvaluates.refl hwc'.2.2.1)
      have hev' := (TEvaluates.trans hΔ hcov hev).retype hdom
      have haσ : Δ ⊢ a.subst σ : Ts[pre.length].subst (Subst.dflt.consList (pre.map (·.subst σ))) := by
        have := ha.Lsubst hΔ W; rwa [subst_consList_map] at this
      obtain ⟨c'', hw'', hc'', hle''⟩ := CurriedI.eval O Oc hTs hsplit hΔ
        (by simpa using hpre.subst hΔ W) hxs hwc' hc0 hxa.wf haσ hev'
      refine ⟨c'', xs ++ [_], hw'', fun x hx => ?_, Forall₂.append_single hargs' hxa,
        by simpa using hc'', hle.trans hΔ hle''⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact hxs x hx
      · cases List.mem_singleton.1 hx; exact hxa.wf

/-! ## The iota rule, from left to right -/

theorem Forall₂.append_single_inv_left {α β : Type _} {R : α → β → Prop} :
    ∀ {l : List α} {a : α} {xs : List β}, List.Forall₂ R (l ++ [a]) xs →
      ∃ xs₀ x, xs = xs₀ ++ [x] ∧ List.Forall₂ R l xs₀ ∧ R a x
  | [], _, _, .cons h .nil => ⟨[], _, rfl, .nil, h⟩
  | _ :: _, _, _, .cons h t =>
    let ⟨xs₀, x, he, h1, h2⟩ := append_single_inv_left t
    ⟨_ :: xs₀, x, by rw [he]; rfl, .cons h h1, h2⟩

theorem SubstEq.congr_right {Δ Γ : List VExpr} {σ₁ σ₂ : Subst} (W : SubstEq Δ σ₁ σ₂ Γ) :
    ∀ {σ₃ : Subst}, (∀ i < Γ.length, σ₂ i = σ₃ i) → SubstEq Δ σ₁ σ₃ Γ := by
  induction W with
  | nil => intros; exact .nil
  | cons _ hA hh ih =>
    intro σ₃ h
    refine .cons (ih fun i hi => h (i + 1) (by simp; omega)) hA ?_
    have e : _ = σ₃.head := h 0 (by simp)
    rw [← e]; exact hh

theorem consList_bvars_map {σ : Subst} {N i : Nat} (hi : i < N) :
    Subst.dflt.consList ((bvars N 0).map (·.subst σ)) i = σ i := by
  rw [Subst.consList_lt _ _ _ (by simpa [bvars] using hi)]
  simp [bvars, List.getElem_map, List.getElem_range, ← List.map_reverse]

theorem Forall₂.reverse' {α β : Type _} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') : List.Forall₂ R l.reverse l'.reverse := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih => simpa using Forall₂.append_single ih hab

theorem Forall₂.getElem' {α β : Type _} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' →
      ∀ i (h : i < l.length) (h' : i < l'.length), R l[i] l'[i]
  | _, _, .cons hab _, 0, _, _ => hab
  | _, _, .cons _ t, i + 1, h, h' => getElem' t i (by simpa using h) (by simpa using h')

theorem ofList_le_bvars {Δ Γ : List VExpr} {σ ρ} {N : Nat} {L : List TShape}
    (h : List.Forall₂ (fun a x => Interp Δ Γ a σ ρ x) (bvars N 0) L) {i : Nat} (hi : i < N) :
    (Valuation.ofList L i).LE Δ (ρ i) := by
  have hr := Forall₂.reverse' h
  have hb : (bvars N 0).reverse = (List.range N).map fun i => .bvar i := by
    simp [bvars, List.map_reverse]
  rw [hb] at hr
  simp only [Valuation.ofList]
  generalize L.reverse = L' at hr
  have hl : L'.length = N := by simpa using (Lean4Lean.List.Forall₂.length_eq hr).symm
  have hiL : i < L'.length := hl ▸ hi
  rw [List.getElem?_eq_getElem hiL, Option.getD_some]
  have := Forall₂.getElem' hr i (by simpa using hi) hiL
  simp only [List.getElem_map, List.getElem_range] at this
  exact this.le_bvar

section
variable {rn : Name} {d : VInductDecl} {j : Nat} {Tj : VInductiveType} {ls : List VLevel}
  (hr : RecSpecG rn d j Tj) (hls : ∀ l ∈ ls, l.WF LModel.U)
include hr hls

/-- A recursor shape is a curried graph for `recOut`. -/
theorem RecData.curriedOut {Δ : List VExpr} (hΔ : ⊢ Δ) {cs : TShape}
    {dom dcod : List Nat → TShape} {wq wc wfs}
    (D : RecData Δ rn d j Tj ls cs dom dcod wq wc wfs) :
    CurriedI (recOut d j Tj ls) Δ [] [] (recArgTys d j Tj ls) cs := by
  refine CurriedI.of_paths D.curried fun path es hf hl => ?_
  have hne : es ≠ [] := by
    rintro rfl; have := recNB_le (d := d) (j := j) (Tj := Tj) (ls := ls); simp at hl; omega
  rw [TShape.leafOf_ne_nil _ hne]
  simp only [List.nil_append]
  have hA : ArgsEq Δ ([] ++ (recArgTys d j Tj ls).take es.length) ([] ++ es.map (·.tm))
      ([] ++ es.map (·.tm)) :=
    CurriedI.follow_argsEq' (hr.tele' hls) hΔ _ [] rfl ArgsEq.nil D.wf D.curried hf (Nat.le_of_eq hl)
  rw [List.nil_append, List.nil_append, hl, List.take_of_length_le (Nat.le_refl _)] at hA
  exact .inr ⟨hA, _, _, _, D.wit path es hf hl, D.leaf path es hf hl⟩

/-- Every approximant of the recursor's constant is below a curried graph for `recOut`. -/
theorem recConst_base {Δ Γ : List VExpr} (hΔ : ⊢ Δ) (hδ : LModel.δ rn = none)
    (hi : LModel.env.inducts rn = none) {σ ρ m} (H : Interp Δ Γ (.const rn ls) σ ρ m) :
    ∃ c, c.WF Δ ∧ CurriedI (recOut d j Tj ls) Δ [] [] (recArgTys d j Tj ls) c ∧ m.LE Δ c := by
  rcases Interp.recConst_data hr hδ hi H with hb | ⟨cs, dom, dcod, wq, wc, wfs, D, hle⟩
  · exact ⟨TShape.bot, TShape.WF.bot (n := 0), CurriedI.bot (recOut_curriedOut hr hls) (n := 0),
      TShape.bot_le' hb⟩
  · exact ⟨cs, D.wf, D.curriedOut hr hls hΔ, hle⟩

end

/-- Every approximant of a constructor's constant is below a curried constructor shape. -/
theorem ctorConst_base {Δ Γ : List VExpr} {cn : Name} {ls : List VLevel} {d t T c}
    (hc : CtorSpec cn d t T c) (hδ : LModel.δ cn = none) (hi : LModel.env.inducts cn = none)
    {σ ρ m} (H : Interp Δ Γ (.const cn ls) σ ρ m) :
    ∃ c', c'.WF Δ ∧
      CurriedI (ctorOut cn ls d.params.length (Univ.mk (d.level.inst ls)).rel) Δ [] []
        (ctorArgTys d c ls) c' ∧ m.LE Δ c' := by
  cases H with
  | bot =>
    refine ⟨TShape.bot, TShape.WF.bot (n := 0), ?_, TShape.bot_le' rfl⟩
    cases ctorArgTys d c ls <;> exact .inl rfl
  | const hδ' => cases hδ.symm.trans hδ'
  | indConst hT => cases hi.symm.trans hT.inducts
  | ctorConst hc' _ _ _ _ hcs hw _ _ _ _ hle =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hc.unique hc'
    exact ⟨_, hw, hcs, hle⟩
  | recConst hr => exact absurd hc.1 hr.notCtor
  | quotConst hq => exact (hq.not_ctor quot_mem hc).elim
  | mkConst hq => exact (hq.not_ctor quotMk_mem hc).elim
  | liftConst hq => exact (hq.not_ctor quotLift_mem hc).elim

theorem iotaArgs_split {d : VInductDecl} {c : VConstructor} {ls : List VLevel} :
    (iotaArgs d c).map (·.instL ls) =
      (bvars (recNB d) c.fields.length ++
        (c.indices.map (fun e => (e.instL d.recLevels).reseat
          (d.allTypes.length + d.allCtors.length) c.fields.length c.fields.length 0 0)).map
          (·.instL ls)) ++
      [.appN (.const c.name (d.recLevels.map (·.inst ls))) (iotaCtorArgs d c)] := by
  have e1 : bvars d.params.length (d.allTypes.length + d.allCtors.length + c.fields.length) ++
      bvars d.allTypes.length (d.allCtors.length + c.fields.length) ++
      bvars d.allCtors.length c.fields.length = bvars (recNB d) c.fields.length := by
    rw [List.append_assoc, VExpr.bvars_append,
      show d.allTypes.length + d.allCtors.length + c.fields.length =
        (d.allTypes.length + d.allCtors.length) + c.fields.length from rfl, VExpr.bvars_append]
    simp only [recNB, Nat.add_assoc]
  simp only [iotaArgs, List.map_append, List.map_cons, List.map_nil, instL_appN, VExpr.instL,
    instL_bvars, iotaCtorArgs, List.append_assoc] at e1 ⊢
  rw [← e1]; simp [List.append_assoc]

theorem iotaArgs_take {d : VInductDecl} {c : VConstructor} {ls : List VLevel} :
    ((iotaArgs d c).map (·.instL ls)).take (recNB d) = bvars (recNB d) c.fields.length := by
  rw [iotaArgs_split, List.append_assoc, List.take_append_of_le_length (by simp [bvars])]
  exact List.take_of_length_le (by simp [bvars])

theorem iotaCtorArgs_take {d : VInductDecl} {c : VConstructor} :
    (iotaCtorArgs d c).take d.params.length =
      bvars d.params.length (d.allTypes.length + d.allCtors.length + c.fields.length) := by
  rw [iotaCtorArgs, List.take_append_of_le_length (by simp [bvars])]
  exact List.take_of_length_le (by simp [bvars])

theorem iotaCtorArgs_drop {d : VInductDecl} {c : VConstructor} :
    (iotaCtorArgs d c).drop d.params.length = bvars c.fields.length 0 := by
  rw [iotaCtorArgs, List.drop_append_of_le_length (by simp [bvars])]
  simp [bvars]

theorem iotaArgs_take_params {d : VInductDecl} {c : VConstructor} {ls : List VLevel} :
    ((iotaArgs d c).map (·.instL ls)).take d.params.length =
      (iotaCtorArgs d c).take d.params.length := by
  have hn : d.params.length ≤ recNB d := by simp [recNB]; omega
  have e : ((iotaArgs d c).map (·.instL ls)).take d.params.length =
      (((iotaArgs d c).map (·.instL ls)).take (recNB d)).take d.params.length := by
    rw [List.take_take, Nat.min_eq_left hn]
  rw [e, iotaArgs_take, iotaCtorArgs_take,
    show recNB d = d.params.length + (d.allTypes.length + d.allCtors.length) by simp [recNB]; omega,
    ← VExpr.bvars_append, List.take_append_of_le_length (by simp [bvars])]
  exact List.take_of_length_le (by simp [bvars])

theorem bvars_getElem? {n k i : Nat} (h : i < n) :
    (bvars n k)[i]? = some (.bvar (n - 1 - i + k)) := by
  simp [bvars, h]

theorem Forall₂.of_getElem' {α β : Type _} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, l.length = l'.length →
      (∀ i (h1 : i < l.length) (h2 : i < l'.length), R l[i] l'[i]) → List.Forall₂ R l l'
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ | _ :: _, [], h, _ => nomatch h
  | a :: l, b :: l', h, H =>
    .cons (H 0 (by simp) (by simp)) (of_getElem' (by simpa using h)
      fun i h1 h2 => H (i + 1) (by simpa using h1) (by simpa using h2))

theorem iotaArgs_getElem_field {d : VInductDecl} {c : VConstructor} {ls : List VLevel} {k i : Nat}
    (hk : k < c.fields.length) (hi : fieldIdx c k = some i) :
    ((iotaArgs d c).map (·.instL ls))[recNB d + i]? = some (.bvar (c.fields.length - 1 - k)) := by
  have h := idxOfBVar_spec hi
  have hil : i < c.indices.length := (List.getElem?_eq_some_iff.1 h).1
  rw [iotaArgs_split, List.getElem?_append_left (by simp; omega),
    List.getElem?_append_right (by simp [bvars])]
  simp only [length_bvars, Nat.add_sub_cancel_left, List.getElem?_map, h, Option.map_some]
  simp only [VExpr.instL, VExpr.reseat, VExpr.liftN, liftVar, Nat.sub_self, Nat.zero_add,
    Nat.add_zero, Nat.not_lt_zero, ite_false]
  rw [ite_eq_left (by omega)]

/-- The iota rule's index arguments are its constructor's indices at its parameter and field
arguments. -/
theorem iotaArgs_getElem_idx {d : VInductDecl} {c : VConstructor} {ls : List VLevel} {i : Nat}
    {a : VExpr} (ha : c.indices[i]? = some a)
    (hcl : (a.instL (d.recLevels.map (·.inst ls))).ClosedN (d.params.length + c.fields.length)) :
    ((iotaArgs d c).map (·.instL ls))[recNB d + i]? =
      some ((a.instL (d.recLevels.map (·.inst ls))).subst (Subst.dflt.consList (iotaCtorArgs d c))) := by
  have hil : i < c.indices.length := (List.getElem?_eq_some_iff.1 ha).1
  rw [iotaArgs_split, List.getElem?_append_left (by simp; omega),
    List.getElem?_append_right (by simp [bvars])]
  simp only [length_bvars, Nat.add_sub_cancel_left, List.getElem?_map, ha, Option.map_some,
    Option.some.injEq]
  have e1 : ((a.instL d.recLevels).reseat (d.allTypes.length + d.allCtors.length)
      c.fields.length c.fields.length 0 0).instL ls =
      (a.instL (d.recLevels.map (·.inst ls))).reseat (d.allTypes.length + d.allCtors.length)
        c.fields.length c.fields.length 0 0 := by
    simp [VExpr.reseat, instL_liftN, instL_instL]
  rw [e1, VInductDecl.reseat_eq_subst _ _ _ _ _ _ (Nat.le_refl _)]
  refine hcl.subst_congr fun v hv => ?_
  rw [iotaCtorArgs, Subst.consList_append]
  simp only [Subst.ofLift, Lift.liftVar_consN, Lift.liftVar_skipN, Nat.sub_zero, Lift.liftVar]
  rcases Nat.lt_or_ge v c.fields.length with h | h
  · rw [ite_eq_right (Nat.not_lt_zero _), ite_eq_left h, Subst.consList_lt _ _ _ (by simpa using h)]
    simp [bvars]
  · obtain ⟨w, rfl⟩ : ∃ w, v = w + c.fields.length := ⟨v - c.fields.length, by omega⟩
    rw [ite_eq_right (Nat.not_lt_zero _), ite_eq_right (by omega)]
    have := Subst.consList_ge (Subst.dflt.consList (bvars d.params.length
      (d.allTypes.length + d.allCtors.length + c.fields.length))) (bvars c.fields.length 0) w
    rw [length_bvars] at this
    rw [this, Subst.consList_bvars]
    simp only [show w < d.params.length by omega, ite_true]
    congr 1; omega

/-- The iota rule's index arguments are its constructor's indices at its parameter and field
labels. -/
theorem iota_fieldLab {d : VInductDecl} {j : Nat} {Tj : VInductiveType} {c : VConstructor}
    {ls : List VLevel} {Δ : List VExpr} {σ : Subst}
    (hpA : ArgsEq Δ (recArgTys d j Tj ls) (((iotaArgs d c).map (·.instL ls)).map (·.subst σ))
      (((iotaArgs d c).map (·.instL ls)).map (·.subst σ)))
    (hcl : ∀ (i : Nat) (a : VExpr), c.indices[i]? = some a →
      (a.instL (d.recLevels.map (·.inst ls))).ClosedN (d.params.length + c.fields.length)) :
    ∀ (i : Nat) (a b : VExpr), c.indices[i]? = some a →
        (((iotaArgs d c).map (·.instL ls)).map (·.subst σ))[recNB d + i]? = some b →
        Δ ⊢ (a.instL (d.recLevels.map (·.inst ls))).subst
            (Subst.dflt.consList (((((iotaArgs d c).map (·.instL ls)).map (·.subst σ)).take
              d.params.length) ++ ((iotaCtorArgs d c).map (·.subst σ)).drop d.params.length)) ≡ b :
          (teleEntry (recArgTys d j Tj ls) (recNB d + i)).subst
            (Subst.dflt.consList ((((iotaArgs d c).map (·.instL ls)).map (·.subst σ)).take
              (recNB d + i))) := by
  intro i a b ha hb
  have e1 := iotaArgs_getElem_idx (ls := ls) ha (hcl i a ha)
  have hS := hpA
  have hRl : recNB d + i < (recArgTys d j Tj ls).length := by
    rw [← hpA.1, List.length_map]; exact (List.getElem?_eq_some_iff.1 e1).1
  have hdf := SubstEq.getElemDF' (Δ := []) (As := recArgTys d j Tj ls) _ rfl
    (by rw [List.append_nil]; exact hS.2.2) hS.1 hS.1 (recNB d + i) (by rw [hS.1]; exact hRl)
    (by rw [hS.1]; exact hRl) hRl
  have hb' : (((iotaArgs d c).map (·.instL ls)).map (·.subst σ))[recNB d + i]'(by
      rw [hS.1]; exact hRl) = ((a.instL (d.recLevels.map (·.inst ls))).subst
        (Subst.dflt.consList (iotaCtorArgs d c))).subst σ := by
    have := List.getElem?_eq_getElem (l := ((iotaArgs d c).map (·.instL ls)).map (·.subst σ))
      (i := recNB d + i) (by rw [hS.1]; exact hRl)
    rw [List.getElem?_map, e1] at this
    exact (Option.some.inj this).symm
  have hbb : b = ((a.instL (d.recLevels.map (·.inst ls))).subst
      (Subst.dflt.consList (iotaCtorArgs d c))).subst σ := by
    rw [← hb']; exact (Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hb)).symm
  have hargs : ((((iotaArgs d c).map (·.instL ls)).map (·.subst σ)).take d.params.length) ++
      ((iotaCtorArgs d c).map (·.subst σ)).drop d.params.length =
      (iotaCtorArgs d c).map (·.subst σ) := by
    rw [← List.map_take, iotaArgs_take_params, List.map_take, List.take_append_drop]
  rw [hargs, ← subst_consList_map, ← hbb]
  rw [hb'.trans hbb.symm] at hdf
  have hte : teleEntry (recArgTys d j Tj ls) (recNB d + i) =
      (recArgTys d j Tj ls)[recNB d + i] := by
    simp [teleEntry, List.getElem?_eq_getElem hRl]
  rw [hte]
  exact hdf

/-- **The fields' inputs read off an approximant below a constructor's curried shape** are below
the constructor's field inputs. -/
theorem padSlots_fieldSlots_le_ys {Δ : List VExpr} (hΔ : ⊢ Δ) {cn : Name} {ls : List VLevel}
    {np : Nat} {rel : Bool} {p : List VExpr} {ys : List TShape} {x c₁ : TShape} {m : Nat}
    (hlen : (ys.drop np).length = m) (hle : x.LE Δ c₁) (hc : ctorOut cn ls np rel Δ p ys c₁) :
    List.Forall₂ (TShape.LE Δ) (padSlots m (fieldSlots x)) (ys.drop np) := by
  have hnil : ∀ {z : TShape}, z.2 = .bot →
      List.Forall₂ (TShape.LE Δ) (padSlots m (fieldSlots z)) (ys.drop np) := by
    intro z hz
    have e0 : fieldSlots z = [] := by
      have hm : z = Shape.T (n := z.1) z.2 := rfl
      rw [hz] at hm; rw [hm]; generalize z.1 = k; cases k <;> rfl
    rw [e0, ← hlen]
    simp only [padSlots, List.nil_append, List.take_replicate, Nat.min_self]
    exact forall₂_replicate_left (fun _ => TShape.bot_le' rfl) _
  rcases hc with hb | ⟨-, k₀, ls₀, ps₀, fl₀, fv₀, rfl, -, -, hfv₀⟩
  · exact hnil (TShape.le_bot hΔ hb hle)
  rcases TShape.le_ctor hΔ hle with hb | ⟨k', ls', ps', fl', fv', hxe, -, hfvle⟩
  · exact hnil hb
  have hfsl : List.Forall₂ (TShape.LE Δ) (fieldSlots x) (ys.drop np) := by
    rw [hxe]
    show List.Forall₂ _ (fv'.map (·.T)) _
    exact Forall₂.map_left_iff.2 (Forall₂.comp hfvle hfv₀ fun _ _ _ a b => a.trans hΔ b)
  rw [padSlots_of_length ((Lean4Lean.List.Forall₂.length_eq hfsl).trans hlen)]
  exact hfsl

/-- **The iota rule, from left to right, under its binders**: every approximant of the
recursor at the constructor is one of the minor premise's application. The recursor's leaves
reached are approximants of the right side at the path's iota stage; the path's major input is
below the major argument's approximant, which is below a constructor shape at the fields'
labels, so that stage is the binders' and the valuation is below theirs. -/
theorem iota_to {rn d j Tj} (hr : RecSpec rn d j Tj) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.recUVars)
    (hδ : LModel.δ rn = none) (hi : LModel.env.inducts rn = none) {q : Nat} {c : VConstructor}
    (hq : d.allCtors[q]? = some (j, c)) (hcδ : LModel.δ c.name = none)
    (hci : LModel.env.inducts c.name = none) {Δ σ ρ}
    (hAdm : Adm Δ ((iotaCtx d c).map (·.instL ls)).reverse σ ρ) {m : TShape}
    (h : Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse
      (.appN (.const rn ls) ((iotaArgs d c).map (·.instL ls))) σ ρ m) :
    Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse ((iotaBody d q c).instL ls) σ ρ m := by
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have hargs := hr.1.args hq hls hlen
  have hlA := hargs.1
  have hrG : RecSpecG rn d j Tj := .inl hr
  obtain ⟨c₀, xs, -, hxsW, hxsI, hc₀, hle₀⟩ := spine_invI (recOut_curriedOut hrG hls)
    (recOut_compat hrG hls) (hr.tele' hls) hΔ W (recConst_base hrG hls hΔ hδ hi) _
    (Nat.le_of_eq hlA) (by rw [hlA, List.take_of_length_le (Nat.le_refl _)]; exact hargs) h
  rw [hlA, List.drop_length] at hc₀
  rcases hc₀ with hb | ⟨hpA, q', c', fs, hW, hI⟩
  · exact Interp.of_bot (TShape.le_bot hΔ hb hle₀)
  -- the major premise and its approximant
  have hsplit := iotaArgs_split (d := d) (c := c) (ls := ls)
  rw [hsplit] at hxsI
  obtain ⟨xs₀, x, rfl, hxs₀I, hxI⟩ := Forall₂.append_single_inv_left hxsI
  have hc := hr.1.ctors hq
  have hlsR : ∀ l ∈ d.recLevels.map (·.inst ls), l.WF LModel.U := by
    intro l hl; obtain ⟨l₀, -, rfl⟩ := List.mem_map.1 hl; exact VLevel.WF.inst hls
  have hlenR : (d.recLevels.map (·.inst ls)).length = d.uvars := by
    simp [VInductDecl.recLevels_length]
  have hcargs := hr.1.ctorArgs hq hls hlen
  have hlCA := hcargs.1
  obtain ⟨c₁, ys, -, -, hysI, hc₁, hle₁⟩ := spine_invI (hc.curriedOut hlsR hlenR _)
    (hc.curriedOut_compat hlsR hlenR _) (hc.tele' hlsR) hΔ W (ctorConst_base hc hcδ hci) _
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
  have htk : ((iotaCtorArgs d c).map (·.subst σ)).take d.params.length =
      (((iotaArgs d c).map (·.instL ls)).map (·.subst σ)).take d.params.length := by
    rw [← List.map_take, ← List.map_take, iotaArgs_take_params]
  have hagree : ∀ i < ((iotaCtx d c).map (·.instL ls)).reverse.length,
      iotaStage d (((iotaArgs d c).map (·.instL ls)).map (·.subst σ))
        (((iotaCtorArgs d c).map (·.subst σ)).drop d.params.length) i = σ i := by
    intro i hi
    simp only [iotaStage]
    rw [← List.map_take, ← List.map_drop, iotaArgs_take, iotaCtorArgs_drop, ← List.map_append,
      show bvars (recNB d) c.fields.length ++ bvars c.fields.length 0 =
        bvars (recNB d + c.fields.length) 0 by simpa using VExpr.bvars_append (recNB d) c.fields.length 0]
    exact consList_bvars_map (by omega)
  obtain hAE | ⟨hrel, hs, hprop, hfl, hWf, hlab⟩ : (_ ∨ _) ∨ _ :=
    hW.elim (fun h => .inl (.inl h)) (fun h => h.elim .inr (fun h => .inl (.inr h)))
  case inr =>
    -- the instance is a proposition: the fields are proofs or indices
    obtain ⟨rfl, rfl⟩ := allCtors_single hs hq
    obtain ⟨rfl, -⟩ := allCtors_single hs hq'
    have hflσ : (((iotaCtorArgs d c).map (·.subst σ)).drop d.params.length).length =
        c.fields.length := by
      simp [iotaCtorArgs, bvars]
    have Wσ : SubstEq Δ (Subst.dflt.consList
        ((((iotaArgs d c).map (·.instL ls)).map (·.subst σ)).take d.params.length ++
          ((iotaCtorArgs d c).map (·.subst σ)).drop d.params.length))
        (Subst.dflt.consList
        ((((iotaArgs d c).map (·.instL ls)).map (·.subst σ)).take d.params.length ++
          ((iotaCtorArgs d c).map (·.subst σ)).drop d.params.length))
        (ctorTele d c (d.recLevels.map (·.inst ls))) := by
      rw [← htk, List.take_append_drop]; exact (hcargs.subst hΔ W).2.2
    have hlsR : ∀ l ∈ d.recLevels.map (·.inst ls), l.WF LModel.U := by
      intro l hl; obtain ⟨l₀, -, rfl⟩ := List.mem_map.1 hl; exact VLevel.WF.inst hls
    have hlenL : (d.recLevels.map (·.inst ls)).length = d.uvars := by
      simp [VInductDecl.recLevels_length]
    have hcI := hr.1.ctors hq
    have hlabσ := iota_fieldLab hpA fun i a ha => by
      simpa using closedN_of_typed (hcI.tele' hlsR) (hcI.index_typed hlsR hlenL ha)
    have hrelS := ctorTele_fields hr hls hq hΔ hpA hprop hfl hflσ hWf Wσ hlab hlabσ
    have hst := hr.iotaStage_substEq hls hq hpA hrelS hfl hflσ
    obtain ⟨B, hB⟩ := hr.body' hls hq
    have hI' := hI.stage hΔ (hr.ctx' hls hq) hB (hst.congr_right hagree)
    -- the fields' inputs are the index inputs, below their slots
    have hsrc : fieldSrc d ls c = some ((List.range c.fields.length).map (fieldIdx c)) := by
      simp [fieldSrc, hrel]
    have hFv : List.Forall₂ (fun a x => Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse a σ ρ x)
        (bvars c.fields.length 0)
        (fieldVals d c.fields.length (fieldSrc d ls c) (xs₀ ++ [x])) := by
      rw [hsrc]
      simp only [fieldVals, List.map_map]
      refine Forall₂.of_getElem' (by simp [bvars]) fun k h1 h2 => ?_
      simp only [List.length_map, List.length_range] at h2
      simp only [List.getElem_map, List.getElem_range, Function.comp]
      have hbk : (bvars c.fields.length 0)[k]'h1 = .bvar (c.fields.length - 1 - k) :=
        Option.some.inj ((List.getElem?_eq_getElem _).symm.trans (bvars_getElem? h2))
      rw [hbk]
      cases hfi : fieldIdx c k with
      | none => exact .bot
      | some i =>
        simp only [Option.map_some, Option.getD_some]
        have e1 := iotaArgs_getElem_field (d := d) (ls := ls) h2 hfi
        have hil : recNB d + i < xs₀.length := by
          have := Lean4Lean.List.Forall₂.length_eq hxs₀I
          have h3 := (List.getElem?_eq_some_iff.1 (idxOfBVar_spec hfi)).1
          simp [bvars] at this ⊢; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hil, List.getElem?_eq_getElem hil,
          Option.getD_some]
        have h4 := Forall₂.getElem' hxs₀I (recNB d + i) (by
          have := Lean4Lean.List.Forall₂.length_eq hxs₀I; omega) hil
        have e2 := e1; rw [iotaArgs_split, List.getElem?_append_left (by
          have := Lean4Lean.List.Forall₂.length_eq hxs₀I; simp at this ⊢; omega)] at e2
        rw [Option.some.inj ((List.getElem?_eq_getElem _).symm.trans e2)] at h4
        exact h4
    have hI₂ : List.Forall₂ (fun a x => Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse a σ ρ x)
        (bvars (recNB d + c.fields.length) 0)
        (iotaList d c.fields.length (fieldSrc d ls c) (xs₀ ++ [x])) := by
      rw [← show bvars (recNB d) c.fields.length ++ bvars c.fields.length 0 =
          bvars (recNB d + c.fields.length) 0 by
            simpa using VExpr.bvars_append (recNB d) c.fields.length 0]
      exact Forall₂.append' hI₀ hFv
    have hval : (iotaVal d c.fields.length (fieldSrc d ls c) (xs₀ ++ [x])).LE Δ
        ((iotaCtx d c).map (·.instL ls)).reverse ρ := by
      intro i _ hlk
      exact ofList_le_bvars hI₂ (hctxlen ▸ hlk.lt)
    exact (hI'.mono_val hΔ hval).mono hΔ hle₀
  have hyl : (ys.drop d.params.length).length = c.fields.length := by
    have := Lean4Lean.List.Forall₂.length_eq (Forall₂.drop d.params.length hysI)
    rw [← this, iotaCtorArgs_drop]; simp [bvars]
  rw [hlast] at *
  obtain ⟨hrelT, rfl, rfl, hst', hfsl⟩ :
      (Univ.mk (d.level.inst (d.recLevels.map (·.inst ls)))).rel = true ∧ q = q' ∧ c = c' ∧
      SubstEq Δ (iotaStage d (((iotaArgs d c).map (·.instL ls)).map (·.subst σ)) fs) σ
        ((iotaCtx d c).map (·.instL ls)).reverse ∧
      List.Forall₂ (TShape.LE Δ) (padSlots c.fields.length (fieldSlots x))
        (ys.drop d.params.length) := by
    rcases hAE with hA | hE
    · obtain ⟨hrelT, -, kK, lsK, psK, flK, fvK, hxl, hcl⟩ := hA
      rw [headLvls_of_none hr.1.nested, headPs_of_none hr.1.nested] at hcl
      rcases hc₁ with hb | ⟨-, k₀, ls₀, ps₀, fl₀, fv₀, rfl, hK₀, -, hfv₀⟩
      · have := TShape.le_bot hΔ hb hle₁; rw [hxl] at this; cases this
      rcases TShape.le_ctor hΔ hle₁ with hb | ⟨k', ls', ps', fl', fv', hxe, hKlab, hfvle⟩
      · rw [hxl] at hb; cases hb
      have e := congrArg TShape.ctorLabels (hxl.symm.trans hxe)
      simp only [TShape.ctorLabels, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨hn, rfl, rfl, rfl⟩ := e
      have hc' := hr.1.ctors hq'
      rw [hn] at hc'
      obtain ⟨-, -, -, rfl⟩ := hc.unique hc'
      obtain rfl := hr.1.nodup hq hq'
      -- the field labels, and the stage
      have hchain := (hcl.symm hΔ).trans hΔ (hKlab.trans hΔ hK₀)
      rw [htk] at hchain
      obtain ⟨-, -, hf1, hf2⟩ := hchain.lengths_at hc
      have hst := hr.iotaStage_substEq hls hq hpA (hchain.substEq_at hc) hf1 hf2
      -- the fields' inputs are below their slots
      have hfsl : List.Forall₂ (TShape.LE Δ) (fieldSlots x) (ys.drop d.params.length) := by
        rw [hxe]
        show List.Forall₂ _ (fv'.map (·.T)) _
        exact Forall₂.map_left_iff.2 (Forall₂.comp hfvle hfv₀ fun _ _ _ a b => a.trans hΔ b)
      rw [padSlots_of_length ((Lean4Lean.List.Forall₂.length_eq hfsl).trans hyl)]
      exact ⟨hrelT, rfl, rfl, hst.congr_right hagree, hfsl⟩
    · obtain ⟨hrelE, heE, hpaE, eE, heE', hclE⟩ := hE
      obtain ⟨hqq, hcc⟩ := hrG.eta_unique hq' hq heE
      subst q' c'
      obtain ⟨dH, tH, TH, cH, hcH, h1, hTI, hIS, hTjI, -, -, -, -⟩ :=
        hrG.eta_head hls hq heE
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hc.unique hcH
      have hname : headName Tj = Tj.name := by simp [headName, hr.1.nested]
      rw [headLvls_of_none hr.1.nested, headPs_of_none hr.1.nested, hname] at hclE
      rw [hname] at hIS
      obtain ⟨e₀, e₀', he₀, he₀', u₀, hS₀, hX⟩ := hrG.major_defeq hls hTjI hΔ hpA
      rw [headLvls_of_none hr.1.nested, headPs_of_none hr.1.nested, hname] at hX
      have hlastT : (((iotaArgs d c).map (·.instL ls)).map (·.subst σ)).getLast? =
          some (.appN (.const c.name (d.recLevels.map (·.inst ls)))
            ((iotaCtorArgs d c).map (·.subst σ))) := by
        rw [iotaArgs_split]; simp [subst_appN, VExpr.subst]
      cases heE'.symm.trans hlastT; cases he₀.symm.trans hlastT; cases he₀'.symm.trans hlastT
      have hsplitC : (iotaCtorArgs d c).map (·.subst σ) =
          ((iotaCtorArgs d c).map (·.subst σ)).take d.params.length ++
            ((iotaCtorArgs d c).map (·.subst σ)).drop d.params.length :=
        (List.take_append_drop ..).symm
      have Wf : SubstEq Δ (Subst.dflt.consList
          ((((iotaArgs d c).map (·.instL ls)).map (·.subst σ)).take d.params.length ++
            ((iotaCtorArgs d c).map (·.subst σ)).drop d.params.length))
          (Subst.dflt.consList
          ((((iotaArgs d c).map (·.instL ls)).map (·.subst σ)).take d.params.length ++
            ((iotaCtorArgs d c).map (·.subst σ)).drop d.params.length))
          (ctorTele d c (d.recLevels.map (·.inst ls))) := by
        rw [← htk, ← hsplitC]; exact (hcargs.subst hΔ W).2.2
      rw [hsplitC, htk] at hX hclE
      have hpl := recNB_le (d := d) (j := j) (Tj := Tj) (ls := ls)
      have hlp : ((((iotaArgs d c).map (·.instL ls)).map (·.subst σ)).take
          d.params.length).length = d.params.length := by
        rw [List.length_take, hpA.1]; simp [recNB] at hpl ⊢; omega
      have hFl : (((iotaCtorArgs d c).map (·.subst σ)).drop d.params.length).length =
          c.fields.length := by simp [iotaCtorArgs, bvars]
      have hPA := hpaE hc
      rw [headLvls_of_none hr.1.nested] at hPA
      have hpm := hIS.projs_mk h1 hlsR hlenR hTI hc hΔ hlp hFl (params_substEq hpA) Wf hX hPA
      have hchain := (hclE.symm hΔ).trans hΔ hpm
      obtain ⟨-, -, hf1, hf2⟩ := hchain.lengths_at hc
      have hst := hr.iotaStage_substEq hls hq hpA (hchain.substEq_at hc) hf1 hf2
      refine ⟨hrelE, rfl, rfl, hst.congr_right hagree, ?_⟩
      exact padSlots_fieldSlots_le_ys hΔ hyl hle₁ hc₁
  have hsrc : fieldSrc d ls c = none := by simp [fieldSrc, hrelT]
  obtain ⟨B, hB⟩ := hr.body' hls hq
  have hI' := hI.stage hΔ (hr.ctx' hls hq) hB hst'
  have hle₂ : List.Forall₂ (TShape.LE Δ)
      ((xs₀ ++ [x]).take (recNB d) ++ padSlots c.fields.length (fieldSlots x))
      ((xs₀ ++ [x]).take (recNB d) ++ ys.drop d.params.length) := by
    exact Forall₂.append' (Forall₂.of_refl fun z hz => .refl (hxsW z (List.mem_of_mem_take hz)))
      hfsl
  have hI₂ : List.Forall₂ (fun a x => Interp Δ ((iotaCtx d c).map (·.instL ls)).reverse a σ ρ x)
      (bvars (recNB d + c.fields.length) 0)
      ((xs₀ ++ [x]).take (recNB d) ++ ys.drop d.params.length) := by
    rw [← show bvars (recNB d) c.fields.length ++ bvars c.fields.length 0 =
        bvars (recNB d + c.fields.length) 0 by simpa using VExpr.bvars_append (recNB d) c.fields.length 0,
      htx]
    refine Forall₂.append' ?_ ?_
    · have := Forall₂.take' (recNB d) hxs₀I
      rwa [List.take_append_of_le_length (by simp [bvars]),
        List.take_of_length_le (by simp [bvars])] at this
    · have := Forall₂.drop d.params.length hysI
      rwa [iotaCtorArgs_drop] at this
  have hval : (iotaVal d c.fields.length (fieldSrc d ls c) (xs₀ ++ [x])).LE Δ
      ((iotaCtx d c).map (·.instL ls)).reverse ρ := by
    intro i _ hlk
    simp only [iotaVal, iotaList, hsrc, fieldVals, List.getLast?_append, List.getLast?_singleton,
      Option.some_or, Option.getD_some]
    exact (Valuation.ofList_le hle₂ i).trans hΔ (ofList_le_bvars hI₂ (hctxlen ▸ hlk.lt))
  exact (hI'.mono_val hΔ hval).mono hΔ hle₀

end Lean4Lean.Labelled
