import Lean4Lean.Theory.Typing.Labelled

/-! # Equivalent levels, without a table hypothesis

`Interp.relevel` with its `body_levels` hypothesis discharged: a constant in the table is read as
its body, whose interpretation is a subderivation, so the induction hypothesis moves it to the
equivalent levels. Every table therefore satisfies `body_levels` (`body_levels_of`). -/

namespace Lean4Lean.Labelled
set_option linter.unusedSectionVars false
open VExpr
variable [LModel]

/-- The constructor case of `Interp.relevel`, its induction hypothesis at the per-node
witnesses taken as a hypothesis. -/
theorem relevel_ctorCase' {Δ Γ' : List VExpr} (hΔ : ⊢ Δ) {cn : Name} {ls : List VLevel}
    {d t T c} {σ ρ} {m : TShape} {cs : TShape} {dom dcod : List Nat → TShape}
    (hc : CtorSpec cn d t T c) (hδ : LModel.δ cn = none) (hi : LModel.env.inducts cn = none)
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.uvars)
    (hcs : CurriedI (ctorOut cn ls d.params.length (Univ.mk (d.level.inst ls)).rel) Δ [] []
      (ctorArgTys d c ls) cs) (hw : cs.WF Δ)
    (_hd : ∀ path pre e, cs.follow path = some (pre ++ [e]) →
      Interp Δ (teleCtx (ctorArgTys d c ls) pre.length) (teleEntry (ctorArgTys d c ls) pre.length)
        (pathStage pre) (pathVal pre) (dom path))
    (hs : ∀ path pre e, cs.follow path = some (pre ++ [e]) →
      (dom path).HasType Δ .type ∧
      (dom path).Slot Δ ((teleEntry (ctorArgTys d c ls) pre.length).subst (pathStage pre))
        e.tm e.inp)
    (hsc : ∀ path es, cs.follow path = some es → es.length = (ctorArgTys d c ls).length →
      (dcod path).HasType Δ .type ∧
      (dcod path).Slot Δ ((VExpr.appN (.const T.name ls) (ctorResArgs d c ls)).subst (pathStage es))
        (.appN (.const cn ls) (es.map (·.tm))) (cs.leafOf es))
    (hle : m.LE Δ cs)
    (ih : ∀ path pre e, cs.follow path = some (pre ++ [e]) →
      ∀ {Γ'' : List VExpr} {e'' T : VExpr}, ⊢ teleCtx (ctorArgTys d c ls) pre.length → ⊢ Γ'' →
        SubstEq Γ'' .id .id (teleCtx (ctorArgTys d c ls) pre.length) →
        (∀ {{i A}}, Lookup (teleCtx (ctorArgTys d c ls) pre.length) i A → ∃ A', Lookup Γ'' i A') →
        SubstEq Δ (pathStage pre) (pathStage pre) (teleCtx (ctorArgTys d c ls) pre.length) →
        teleCtx (ctorArgTys d c ls) pre.length ⊢ teleEntry (ctorArgTys d c ls) pre.length : T →
        VEnv.EqUpToLevels LModel.U (teleEntry (ctorArgTys d c ls) pre.length) e'' →
        Interp Δ Γ'' e'' (pathStage pre) (pathVal pre) (dom path))
    (ihc : ∀ path es, cs.follow path = some es → es.length = (ctorArgTys d c ls).length →
      ∀ {Γ'' : List VExpr} {e'' T' : VExpr}, ⊢ (ctorArgTys d c ls).reverse → ⊢ Γ'' →
        SubstEq Γ'' .id .id (ctorArgTys d c ls).reverse →
        (∀ {{i A}}, Lookup (ctorArgTys d c ls).reverse i A → ∃ A', Lookup Γ'' i A') →
        SubstEq Δ (pathStage es) (pathStage es) (ctorArgTys d c ls).reverse →
        (ctorArgTys d c ls).reverse ⊢ .appN (.const T.name ls) (ctorResArgs d c ls) : T' →
        VEnv.EqUpToLevels LModel.U (.appN (.const T.name ls) (ctorResArgs d c ls)) e'' →
        Interp Δ Γ'' e'' (pathStage es) (pathVal es) (dcod path))
    {e' : VExpr} (he : VEnv.EqUpToLevels LModel.U (.const cn ls) e') :
    Interp Δ Γ' e' σ ρ m := by
  cases he with | @const _ ls' _ _ h2 h3
  have hlen' : ls'.length = d.uvars := (Lean4Lean.List.Forall₂.length_eq h3).symm.trans hlen
  have hTs := hc.tele' hls
  have hrel := ind_rel_congr (d := d) h3
  have hcs' := CurriedI.relevel_ctor hc hls h2 hlen h3 _ _ [] rfl hΔ ArgsEq.nil hw hcs
  rw [← hrel] at hcs'
  have h0 := hc.1.tele
  -- the labels along a path, typed along the telescope, and the telescope at both levels
  have hargs {path pre e} (hf : cs.follow path = some (pre ++ [e])) :
      pre.length < (d.params ++ c.fields.map (·.type)).length ∧
      SubstEq Δ (pathStage pre) (pathStage pre) (teleCtx (ctorArgTys d c ls) pre.length) := by
    have hA : ArgsEq Δ ((ctorArgTys d c ls).take (pre.length + 1)) ((pre ++ [e]).map (·.tm))
        ((pre ++ [e]).map (·.tm)) := by
      have := CurriedI.follow_argsEq hTs ctorOut_entries hΔ _ [] rfl ArgsEq.nil hw hcs hf
      simp only [List.length_append, List.length_singleton] at this
      exact this
    have hlt : pre.length < (d.params ++ c.fields.map (·.type)).length := by
      have := hA.1; simp [ctorArgTys] at this ⊢; omega
    refine ⟨hlt, ?_⟩
    have hlt' : pre.length < (ctorArgTys d c ls).length := by simpa [ctorArgTys] using hlt
    rw [List.take_succ_eq_append_getElem hlt', List.map_append, List.map_singleton] at hA
    exact hA.init.2.2
  have hsplit {k} (hk : k < (d.params ++ c.fields.map (·.type)).length) :
      OnCtx ((d.params ++ c.fields.map (·.type)).take k).reverse (LModel.env.IsType d.uvars) ∧
      ∃ u, LModel.env.HasType d.uvars ((d.params ++ c.fields.map (·.type)).take k).reverse
        (d.params ++ c.fields.map (·.type))[k] (.sort u) := by
    have e : d.params ++ c.fields.map (·.type) =
        (d.params ++ c.fields.map (·.type)).take k ++
          (d.params ++ c.fields.map (·.type))[k] ::
            (d.params ++ c.fields.map (·.type)).drop (k+1) := by
      rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
    rw [e, List.reverse_append, List.reverse_cons, List.append_assoc,
      List.singleton_append] at h0
    exact ⟨(onCtx_append_right h0).1, (onCtx_append_right h0).2⟩
  have hgen (ls₀ : List VLevel) (h : ls₀.length = d.uvars) :
      (VExpr.appN (.const T.name (VLevel.params d.uvars))
        (VExpr.bvars d.params.length c.fields.length ++ c.indices)).instL ls₀ =
        .appN (.const T.name ls₀) (ctorResArgs d c ls₀) := by
    have hbv : (VExpr.bvars d.params.length c.fields.length).map (·.instL ls₀) =
        VExpr.bvars d.params.length c.fields.length := by simp [VExpr.bvars, VExpr.instL]
    rw [VExpr.instL_appN, List.map_append, hbv]
    simp only [VExpr.instL, ctorResArgs, VLevel.inst_map_id h]
  have hresE : VEnv.EqUpToLevels LModel.U (.appN (.const T.name ls) (ctorResArgs d c ls))
      (.appN (.const T.name ls') (ctorResArgs d c ls')) := by
    rw [← hgen ls hlen, ← hgen ls' hlen']; exact .instL_expr hls h2 h3 _
  have hfull {path es} (hf : cs.follow path = some es)
      (hl : es.length = (ctorArgTys d c ls).length) :
      ArgsEq Δ (ctorArgTys d c ls) (es.map (·.tm)) (es.map (·.tm)) := by
    have := CurriedI.follow_argsEq' hTs hΔ _ [] rfl ArgsEq.nil hw hcs hf (Nat.le_of_eq hl)
    rw [List.nil_append, List.nil_append, hl] at this
    rwa [List.take_of_length_le (by simp [ctorArgTys])] at this
  obtain ⟨u, hres⟩ := hc.1.resTy hls hlen
  rw [ctorTele] at hres
  refine .ctorConst (dom := dom) (dcod := dcod) hc hδ hi h2 hlen' hcs' hw (fun path pre e hf => ?_)
    (fun path pre e hf => ?_) (fun path es hf hl => ?_) (fun path es hf hl => ?_) hle
  rotate_left 2
  · have hl' : es.length = (ctorArgTys d c ls).length := by simpa [ctorArgTys] using hl
    exact ihc path es hf hl' hTs (hc.tele' h2)
      (by unfold ctorArgTys; rw [← List.map_reverse, ← List.map_reverse]
          exact SubstEq.id_relevel hls h2 h3 h0)
      (fun {i A} hl => Lookup.exists_of_lt (by simpa [ctorArgTys] using hl.lt))
      (hfull hf hl').2.2 hres hresE
  · have hl' : es.length = (ctorArgTys d c ls).length := by simpa [ctorArgTys] using hl
    obtain ⟨hty, hsl⟩ := hsc path es hf hl'
    have hx := CurriedI.leaf hcs hf hl'
    refine ⟨hty, hsl.1.rename ?_ ?_, hsl.2.conv ?_⟩
    · rcases hx with hb | ⟨-, k, ls₀, ps₀, fl₀, fv₀, hm, -⟩
      · exact .inl hb
      · exact .inr ⟨k, cn, ls₀, ps₀, fl₀, fv₀, hm⟩
    · rcases hx with hb | ⟨-, k, ls₀, ps₀, fl₀, fv₀, hm, hlab, -⟩
      · exact .of_bot hb
      · obtain ⟨-, -, d₁, t₁, T₁, c₁, hc₁, -, -, hlen₁, hp₁, -, hf₁, -, W₁⟩ :=
          hc.argsEq hls hlen (hfull hf hl')
        have hlab' := hlab.trans hΔ
          ⟨rfl, h3, d₁, t₁, T₁, c₁, hc₁, hls, h2, hlen₁, hp₁, hp₁, hf₁, hf₁, W₁⟩
        rw [hm, ← List.take_append_drop d.params.length (es.map (·.tm))]
        simpa using TShape.ProjNamed.of_label (fv := fv₀) hlab'
    · have W := (hfull hf hl').2.2
      have H₁ := hres.Lsubst hΔ W
      have heq := W.eqUpToLevels hΔ hresE (closedN_of_typed hTs hres)
      exact (TyEq.step (VEnv.IsDefEq.eqUpToLevels henv hΔ H₁ heq)).symm
  · obtain ⟨hlt, W'⟩ := hargs hf
    obtain ⟨hctx, u, hR⟩ := hsplit hlt
    have hlt' : pre.length < (ctorArgTys d c ls).length := by simpa [ctorArgTys] using hlt
    rw [teleCtx_ctor] at W' ⊢
    rw [teleEntry_ctor hlt]
    have := ih path pre e hf (Γ'' := ((d.params ++ c.fields.map (·.type)).take
        pre.length).reverse.map (·.instL ls')) (e'' := ((d.params ++ c.fields.map (·.type))[
          pre.length]).instL ls') (T := .sort (u.inst ls))
      (by rw [teleCtx_ctor]; exact hctx.instL hls) (hctx.instL h2)
      (by rw [teleCtx_ctor]; exact SubstEq.id_relevel hls h2 h3 hctx)
      (by
        rw [teleCtx_ctor]; intro i A hl
        exact Lookup.exists_of_lt (by simpa using hl.lt))
      (by rw [teleCtx_ctor]; exact W')
      (by rw [teleCtx_ctor, teleEntry_ctor hlt]; exact hR.instL hls)
      (by rw [teleEntry_ctor hlt]; exact .instL_expr hls h2 h3 _)
    simpa using this
  · obtain ⟨hlt, W'⟩ := hargs hf
    obtain ⟨hctx, u, hR⟩ := hsplit hlt
    obtain ⟨hty, hsl⟩ := hs path pre e hf
    refine ⟨hty, hsl.conv ?_⟩
    rw [teleEntry_ctor hlt, teleEntry_ctor hlt]
    rw [teleCtx_ctor] at W'
    exact (TyEq.step ((hR.instL_r henv hctx hls h2 h3).Lsubst hΔ W')).symm

/-- **The interpretation of a typed term is blind to equivalent levels**, given that the
unfolding table's bodies are. -/
theorem Interp.relevel' {Δ : List VExpr} (hΔ : ⊢ Δ) {Γ : List VExpr} {e : VExpr} {σ ρ m}
    (H : Interp Δ Γ e σ ρ m) :
    ∀ {Γ' : List VExpr} {e' T : VExpr}, ⊢ Γ → ⊢ Γ' → SubstEq Γ' .id .id Γ →
      (∀ {{i A}}, Lookup Γ i A → ∃ A', Lookup Γ' i A') → SubstEq Δ σ σ Γ → Γ ⊢ e : T →
      VEnv.EqUpToLevels LModel.U e e' → Interp Δ Γ' e' σ ρ m := by
  induction H with
  | bot => intros; exact .bot
  | bvar hlk h1 =>
    intro Γ' e' T _ _ _ hL _ _ he
    cases he; obtain ⟨_, hlk'⟩ := hL hlk; exact .bvar hlk' h1
  | sort h1 =>
    intro Γ' e' T _ _ _ _ _ _ he
    cases he with | sort _ _ hll => exact .sort (Univ.sound hll ▸ h1)
  | const hδ hi hb hc ha hat hs hle ih iha =>
    intro Γ' e' T hΓ _ _ _ _ ht he
    cases he with | const h1 h2 h3
    obtain ⟨ci, hc', -, hlen⟩ := VEnv.HasType.const_inv henv hΓ ht
    cases hc.symm.trans hc'
    have hbt := LModel.δ_typed' hδ hc h1 hlen
    obtain ⟨_, hTt⟩ := VEnv.IsDefEq.isType henv (Γ := []) trivial hbt
    exact .const hδ hi (ih (Γ' := []) trivial trivial .nil (fun _ _ h => nomatch h) .nil
      hbt (VEnv.EqUpToLevels.instL_expr h1 h2 h3 _)) hc
      (iha (Γ' := []) trivial trivial .nil (fun _ _ h => nomatch h) .nil hTt
        (VEnv.EqUpToLevels.instL_expr h1 h2 h3 _)) hat (hs.relevel_const hΔ hc h1 h2 hlen h3) hle
  | indConst hT hls hlen h4 h5 h6 h7 h8 h9 h10 ihd ihf =>
    intro Γ' e' T' _ _ _ _ _ _ he
    exact relevel_indCase hΔ hT hls hlen ⟨h4, h5, h6, h7, h8, h9⟩ h10 ihd ihf he
  | ctorConst hc hδ hi hls hlen hcs hw hd hs _ hsc hle ih ihc =>
    intro Γ' e' T' _ _ _ _ _ _ he
    exact relevel_ctorCase' hΔ hc hδ hi hls hlen hcs hw hd hs hsc hle ih ihc he
  | recConst hr hδ hi hls hlen h6 h7 h8 h9 h10 h11 h12 h13 h14 ihd ihl ihc =>
    intro Γ' e' T' _ _ _ _ _ _ he
    exact relevel_recCase hΔ hr hδ hi hls hlen ⟨h6, h7, h8, h9, h10, h11, h12, h13⟩ h14
      ihd ihl ihc he
  | quotConst hq hls hu hc hw hle =>
    intro Γ' e' T' _ _ _ _ _ _ he
    exact relevel_quotCase hΔ hq hls hu hc hw hle he
  | mkConst hq hls hu hcs hw _ hs hle ih =>
    intro Γ' e' T' _ _ _ _ _ _ he
    exact relevel_mkCase hΔ hq hls hu hcs hw hs hle ih he
  | liftConst hq hls hu hv h5 h6 h7 h8 h9 h10 h11 h12 h13 ihd ihl ihc =>
    intro Γ' e' T' _ _ _ _ _ _ he
    exact relevel_liftCase hΔ hq hls hu hv ⟨h5, h6, h7, h8, h9, h10, h11, h12⟩ h13
      ihd ihl ihc he
  | app hF hx hev hle hst ihF iha =>
    intro Γ' e' T hΓ hΓ' W0 hL W ht he
    cases he with | app hF' ha'
    obtain ⟨⟨_, _, hAF⟩, _, hAa⟩ := ht.app_regular hΓ (.inl rfl)
    have heq := VEnv.IsDefEq.eqUpToLevels henv hΔ (hst.move hΔ W)
      (W.eqUpToLevels hΔ ha' (closedN_of_typed hΓ hAa))
    have ⟨_, hA'⟩ := heq.LisType hΔ
    refine .app (ihF hΓ hΓ' W0 hL W hAF hF') (iha hΓ hΓ' W0 hL W hAa ha') ?_ hle
      ((hst.relevel hΓ hAa ha').ctx W0)
    exact hev.mono hΔ ⟨.refl hA', heq⟩ (.refl hx.wf)
  | lam hA hd hwf hNV hbody hle hAt ihA ihbody =>
    intro Γ' e' T hΓ hΓ' W0 hL W ht he
    cases he with | lam hA' hb'
    obtain ⟨u, hAty⟩ := hAt
    obtain ⟨-, _, hAb⟩ := ht.lam_regular hΓ (.inl rfl)
    have hAA' := VEnv.IsDefEq.eqUpToLevels henv hΓ hAty hA'
    have hAσ : TyEq Δ (_ : VExpr) _ := .step (hAA'.Lsubst hΔ W)
    have hΓA : ⊢ (_ :: _) := ⟨hΓ, _, hAty⟩
    have hAA'' := hAA'.ctx_id hΓ' W0
    have W1 := W0.lift_at hAty (by simpa using hAA'')
    rw [VExpr.id_lift] at W1
    refine .lam (ihA hΓ hΓ' W0 hL W hAty hA') hd ⟨hwf.1, hwf.2.1, hwf.2.2.1.retype hAσ,
      hAσ.refl_r⟩ hNV (fun e he => ?_) ?_ ⟨u, hAA''.hasType.2⟩
    · exact ihbody e he hΓA ⟨hΓ', _, hAA''.hasType.2⟩ W1 (Lookup.cons_transport' hL)
        (.cons W hAty (hwf.2.2.1.1 e he).2.1) hAb hb'
    · exact hle.trans hΔ (TShape.LE.T.2 ⟨.refl hwf.2.2.1, hwf.1, hwf.2.1, hAσ, hwf.2.2.2⟩)
  | forallE hA hd hwf hNV hbody hle hAt hBt ihA ihbody =>
    intro Γ' e' T hΓ hΓ' W0 hL W ht he
    cases he with | forallE hA' hB'
    obtain ⟨u, hAty⟩ := hAt
    obtain ⟨v, hBty⟩ := hBt
    have hAA' := VEnv.IsDefEq.eqUpToLevels henv hΓ hAty hA'
    have hΓA : ⊢ (_ :: _) := ⟨hΓ, _, hAty⟩
    have hBB' := VEnv.IsDefEq.eqUpToLevels henv hΓA hBty hB'
    have hAA'' := hAA'.ctx_id hΓ' W0
    have W1 := W0.lift_at hAty (by simpa using hAA'')
    rw [VExpr.id_lift] at W1
    have hAσ : Δ ⊢ _ ≡ _ : _ := hAA'.Lsubst hΔ W
    have hBσ := hBB'.Lsubst (Θ := _ :: Δ) ⟨hΔ, _, hAσ.hasType.1⟩ (W.lift hAty)
    refine .forallE (ihA hΓ hΓ' W0 hL W hAty hA') hd ?_ hNV (fun e he => ?_) ?_ ⟨u, hAA''.hasType.2⟩
      ⟨v, hBB'.hasType.2.ctx_id (show ⊢ (_ :: Γ') from ⟨hΓ', _, hAA''.hasType.2⟩) W1⟩
    · refine ⟨⟨u, hAσ.hasType.2⟩, ⟨v, (hAσ.LdefeqDF_l hBσ).hasType.2⟩, ?_, ?_, trivial⟩
      · exact hwf.2.2.1.conv (.step hAσ.symm)
      refine (hwf.2.2.2.1.forget.retype (.step hAσ)).name fun e he => ?_
      refine (hwf.2.2.2.1.canon e he).conv (.step (u := v) ?_)
      exact VEnv.IsDefEq.LinstDF hΔ (hAσ.LdefeqDF_l hBσ).symm
        (hAσ.defeqDF (hwf.2.2.2.1.1 e he).2.1)
    · exact ihbody e he hΓA ⟨hΓ', _, hAA''.hasType.2⟩ W1 (Lookup.cons_transport' hL)
        (.cons W hAty (hwf.2.2.2.1.1 e he).2.1) hBty hB'
    · exact hle.trans hΔ (TShape.LE.T.2 ⟨⟨.step hAσ, .step hBσ⟩, .refl hwf.2.2.1.forget,
        .refl hwf.2.2.2.1.forget, hwf.2.2.1, hwf.2.2.2.1.canon⟩)
  | proj _ hy hc hle ih =>
    intro Γ' e' T hΓ hΓ' W0 hL W ht he
    cases he with | proj he =>
    obtain ⟨_, hAe⟩ := ht.proj_regular hΓ (.inl rfl)
    exact .proj (ih hΓ hΓ' W0 hL W hAe he) hy hc hle

/-- **Every body in the table is invariant under equivalent levels.** -/
theorem body_levels_of {c b : _} {ci : VConstant} {ls ls' : List VLevel}
    (hδ : LModel.δ c = some b) (hc : LModel.env.constants c = some ci)
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hls' : ∀ l ∈ ls', l.WF LModel.U) (hlen : ls.length = ci.uvars)
    (heq : List.Forall₂ (· ≈ ·) ls ls') : SoundEq [] (b.instL ls) (b.instL ls') := by
  have hlen' : ls'.length = ci.uvars := (Lean4Lean.List.Forall₂.length_eq heq).symm.trans hlen
  intro Δ σ ρ hAdm m
  have hΔ := hAdm.ctx
  exact ⟨fun h => h.relevel' hΔ (Γ' := []) trivial trivial .nil (fun _ _ h => nomatch h) .nil
      (LModel.δ_typed' hδ hc hls hlen) (VEnv.EqUpToLevels.instL_expr hls hls' heq b),
    fun h => h.relevel' hΔ (Γ' := []) trivial trivial .nil (fun _ _ h => nomatch h) .nil
      (LModel.δ_typed' hδ hc hls' hlen')
      (VEnv.EqUpToLevels.instL_expr hls' hls (forall₂_equiv_symm heq) b)⟩

end Lean4Lean.Labelled
