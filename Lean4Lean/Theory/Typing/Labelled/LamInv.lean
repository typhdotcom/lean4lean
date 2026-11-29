import Lean4Lean.Theory.Typing.Labelled.Sound

/-! # Semantic typing under binders

Semantic typing of a λ at a Π decodes to semantic typing of its body at the codomain: at an
admissible stage of the extended context, slot `0` is a query into the λ's saturated
approximant, and `sound_app_dom`'s argument reads the body's approximant off that lookup
(`SoundTy.lam_inv`, `SoundTy.lams_inv`). An open equivalence of bodies lifts under the
binders (`sound_lams_eq`). -/

namespace Lean4Lean.Labelled
set_option linter.unusedSectionVars false
open VExpr
variable [LModel]

theorem Subst.tail_cons_head (σ : Subst) : σ.tail.cons (σ 0) = σ := by
  funext i; cases i <;> rfl

theorem Valuation.tail_push_head (ρ : Valuation) : ρ.tail.push (ρ 0) = ρ := by
  funext i; cases i <;> rfl

/-- `sound_graph_lookup` for a body of any type: a lookup in a λ's graph whose entries are
approximants of `b` is one of `b` at the query. -/
theorem graph_lookup_body {Γ Δ : List VExpr} {A b T : VExpr} {σ ρ} {u : VLevel}
    (hΓA : ⊢ (A :: Γ)) (hA : Γ ⊢ A : .sort u) (hb : A :: Γ ⊢ b : T)
    (hΔ : ⊢ Δ) (W : SubstEq Δ σ σ Γ)
    {n} {g : ShapeFun n}
    (hbody : ∀ e ∈ g, Interp Δ (A :: Γ) b (σ.cons e.tm) (ρ.push e.inp.T) e.out.T)
    {ty tm : VExpr} {x : TShape} (hx : TShape.WF Δ x) (hwρ : Valuation.WF Δ Γ ρ)
    (hq : Δ ⊢ tm : ty) (hty : TyEq Δ ty (A.subst σ)) {c : TShape}
    (hc : TEvaluates Δ g ty tm x c) :
    Interp Δ (A :: Γ) b (σ.cons tm) (ρ.push x) c := by
  have hdir := (VEnv.IsDefEq.dir hΓA hb).1
  have Wtm : SubstEq Δ (σ.cons tm) (σ.cons tm) (A :: Γ) := .cons W hA (hty.defeqDF hq)
  induction hc with
  | bot => exact .bot
  | @entry ej hej hlabj hin =>
    obtain ⟨_, htmj⟩ := hlabj
    have Wcons : SubstEq Δ (σ.cons ej.tm) (σ.cons tm) (A :: Γ) :=
      .cons W hA (hty.defeqDF htmj)
    exact Interp.mono_val hΔ (Valuation.LE.push.2 ⟨Valuation.LE.refl hwρ, hin⟩)
      (VEnv.IsDefEq.stage hΓA hb hΔ Wcons (hbody ej hej))
  | lower hle' _ ih => exact ih.mono hΔ hle'
  | join _ _ _ ih₁ ih₂ => exact (hdir.join hΔ Wtm (hwρ.push hx) ih₁ ih₂).2

theorem SoundTy.lam_inv_at {Γ : List VExpr} {A b B : VExpr} {u v : VLevel}
    (hΓ : ⊢ Γ) (hA : Γ ⊢ A : .sort u) (hB : A :: Γ ⊢ B : .sort v)
    (hb : A :: Γ ⊢ b : B) (hAt : IsTypeAt Γ A)
    (H : SoundTy Γ (.lam A b) (.forallE A B))
    {Δ : List VExpr} {σ₀ : Subst} {ρ₀ : Valuation} {t : VExpr} {x : TShape} (hAdm : Adm Δ (A :: Γ) (σ₀.cons t) (ρ₀.push x)) {m : TShape}
    (hm : Interp Δ (A :: Γ) b (σ₀.cons t) (ρ₀.push x) m) :
    ∃ m' a, Interp Δ (A :: Γ) b (σ₀.cons t) (ρ₀.push x) m' ∧ TShape.LE Δ m m' ∧
      Interp Δ (A :: Γ) B (σ₀.cons t) (ρ₀.push x) a ∧
      TShape.Slot Δ (B.subst (σ₀.cons t)) a (b.subst (σ₀.cons t)) m' := by
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have hΓA : ⊢ (A :: Γ) := ⟨hΓ, _, hA⟩
  have W0 : SubstEq Δ σ₀ σ₀ Γ := by cases W with | cons W0 => exact W0
  have ht : Δ ⊢ t : A.subst σ₀ := by cases W with | cons _ _ h => exact h
  have hAdm0 : Adm Δ Γ σ₀ ρ₀ := Adm.unlift hΔ hΓ (.skip .refl) W hAdm
  have hwρ := hAdm0.wf
  have hAσ : Δ ⊢ A.subst σ₀ : .sort u := hA.Lsubst hΔ W0
  obtain ⟨a0, ha0, hsl0⟩ := hAdm.lookupCanon .zero
  have ha0' : Interp Δ Γ A σ₀ ρ₀ a0 := Interp.unweak_slot hΔ hΓ (.skip .refl) hA W ha0
  have hn0 : a0.Named Δ x t := hsl0.1
  have hxw : x.WF Δ := hn0.wf.forget
  obtain ⟨n, s⟩ := m
  by_cases hbs : s.IsBot
  · have hw0 : s.WF Δ := hm.wf
    rw [Shape.WF.eq_bot_of_isBot (s := s) hw0 hbs] at hm ⊢
    exact ⟨_, .bot, hm, .refl hm.wf, .bot,
      TShape.Named.bot (n := n) (.bot (.bot (.sort rfl))), .bot⟩
  -- the one-entry λ-shape at slot `0`
  obtain ⟨k, hkx, hkn⟩ : ∃ k, x.1 ≤ k ∧ n ≤ k :=
    ⟨max x.1 n, Nat.le_max_left .., Nat.le_max_right ..⟩
  have hwx : (x.2.lift k).WF Δ := (Shape.lift_wf hkx).2 hxw
  have hwxT : TShape.WF Δ (Shape.T (x.2.lift k)) := TShape.WF.T.2 hwx
  have hws : (s.lift k).WF Δ := (Shape.lift_wf hkn).2 hm.wf
  have hnb : ¬ (s.lift k).IsBot := fun hbb => hbs ((Shape.lift_isBot hkn).1 hbb)
  have hwg : Shape.WF (n := k+1) Δ (.lam (A.subst σ₀) [⟨t, x.2.lift k, s.lift k⟩]) := by
    refine ⟨by simp, ?_, ⟨?_, ?_⟩, .step hAσ⟩
    · intro e₀ he₀; cases he₀ with | head => exact hnb | tail _ h => cases h
    · intro e₀ he₀
      cases he₀ with | head => exact ⟨(.step hAσ), ht, hwx, hws⟩ | tail _ h => cases h
    · intro e₀ he₀ e₁ he₁ Θ τ hΘ Wτ _ _
      cases he₀ with | tail _ h => cases h | head
      cases he₁ with | tail _ h => cases h | head
      exact (hws.subst hΘ Wτ).coherent
  have hxlx : TShape.LE Δ (Shape.T (x.2.lift k)) x := TShape.lift_le_self hΔ hkx hxw
  have hlam : Interp Δ Γ (.lam A b) σ₀ ρ₀
      (Shape.T (n := k+1) (.lam (A.subst σ₀) [⟨t, x.2.lift k, s.lift k⟩])) := by
    refine .lam ha0' (hAt.1.apply hAdm0 ha0') hwg ?_ ?_ (.refl hwg) ⟨u, hA⟩
    · intro e₀ he₀
      cases he₀ with | head => exact hn0.lift_subject hΔ hkx | tail _ h => cases h
    · intro e₀ he₀
      cases he₀ with | tail _ h => cases h | head
      refine Interp.lift (m := ⟨n, s⟩) hΔ hkn ?_
      exact Interp.mono_val hΔ (Valuation.LE.push.2 ⟨.refl hwρ, .le_lift hΔ hkx hxw⟩) hm
  -- saturate it
  obtain ⟨F', P, hF', hFle, hP, hNV, _⟩ := H hAdm0 hlam
  have hPpi : P.IsPi := by
    rcases (show P.2 = .bot ∨ P.IsPi from by
        cases hP with
        | bot => exact .inl rfl
        | forallE _ _ _ _ _ hlep => exact TShape.isPi_or_bot_of_le hlep trivial)
      with hb | h
    · cases TShape.le_bot hΔ (hNV.hasType.bot_r hΔ hb) hFle
    · exact h
  cases hNV with
  | base hnb' => cases hnb' hPpi.isBinder
  | ind => cases hPpi
  | @pi _ nP A' B' dP fP _ cs hty hent hin hevc hout
  cases hty with
  | bot => cases TShape.le_bot hΔ rfl hFle
  | @lam nF _ _ A'' G _ _ _ _ G₀ hd hfo hwG hwPi hwG₀ hgG hG₀ev hG₀ty hlabG
  cases hP with | @forallE _ _ _ _ nc gc dc _ _ hAint hdty hwfc _ hbodyc hlePi
  obtain ⟨hPiLab, _, hcovc⟩ := hlePi.forallE_decomp hΔ hwfc (.refl hwfc.2.2.2.1)
  obtain ⟨_, hA'ty⟩ := hwPi.1
  obtain ⟨_, hB'ty⟩ := hwPi.2.1
  have hA'' : TyEq Δ A'' (A.subst σ₀) := hF'.lam_label_ty hAdm0 H
  have xq := (Shape.T (n := k) (x.2.lift k))
  -- a lookup in the code's codomain graph at the query is a code of `B` there
  have hfPw : ∀ e ∈ fP, e.out.T.WF Δ := fun e he => TShape.WF.T.2 (hwPi.2.2.2.1.1 e he).2.2.2.forget
  have toE {c : TShape} (hc : TEvaluates Δ fP (A.subst σ₀) t (x.2.lift k).T c) :
      TEvaluates Δ fP A' t (x.2.lift k).T c := hc.retype hPiLab.1.symm
  have toI {c : TShape} (hc : TEvaluates Δ fP (A.subst σ₀) t (x.2.lift k).T c) :
      Interp Δ (A :: Γ) B (σ₀.cons t) (ρ₀.push x) c := by
    have := sound_graph_lookup hΓA hA hB hΔ W0 hbodyc hwxT hwρ ht (.step hAσ)
      (hc.trans hΔ fun e he => (hcovc e he).retype hPiLab.1)
    exact this.mono_val hΔ (Valuation.LE.push.2 ⟨.refl hwρ, hxlx⟩)
  have toW {c : TShape} (hc : TEvaluates Δ fP (A.subst σ₀) t (x.2.lift k).T c) :
      c.WF Δ (B.subst (σ₀.cons t)) := by
    have hcc : c.WF Δ (B'.inst t) :=
      .lookup hΔ hwPi.2.2.2.1 hwPi.2.2.2.1.canon hA'ty hB'ty (toE hc)
    have := hcc.conv (hPiLab.2.inst' hΔ hA'ty (hPiLab.1.symm.defeqDF ht)).symm
    rwa [inst_lift_cons] at this
  have toT {c : TShape} (hc : TEvaluates Δ fP (A.subst σ₀) t (x.2.lift k).T c) :
      c.HasType Δ .type :=
    TEvaluates.tHasType hΔ (c := TShape.type) rfl hfo (toE hc)
  -- the λ-shape's lookup is covered by the saturated one
  have hcovG : ∀ e ∈ [(⟨t, x.2.lift k, s.lift k⟩ : Entry (Shape k))],
      TEvaluates Δ G (A.subst σ₀) e.tm e.inp.T e.out.T :=
    hFle.lam_decomp hΔ hwG (.refl hwG.2.2.1)
  have hevG : TEvaluates Δ G (A.subst σ₀) t (x.2.lift k).T (s.lift k).T :=
    hcovG _ (List.mem_singleton_self _)
  have hwout : ∀ e ∈ G, e.out.T.WF Δ := fun e he =>
    TShape.WF.T.2 (hwG.2.2.1.1 e he).2.2.2
  have hfσ : Δ ⊢ (VExpr.lam A b).subst σ₀ : (VExpr.forallE A B).subst σ₀ :=
    (VEnv.IsDefEq.lamDF hA hb).Lsubst hΔ W0
  have hΔA : ⊢ (A.subst σ₀ :: Δ) := ⟨hΔ, _, hAσ⟩
  have hbσ : A.subst σ₀ :: Δ ⊢ b.subst σ₀.lift : B.subst σ₀.lift := hb.Lsubst hΔA (W0.lift hA)
  have hbeta : Δ ⊢ .app ((VExpr.lam A b).subst σ₀) t ≡ b.subst (σ₀.cons t) :
      B.subst (σ₀.cons t) := by
    have := VEnv.IsDefEq.beta hbσ ht
    rwa [inst_lift_cons, inst_lift_cons] at this
  have key {w : TShape} (hw' : TEvaluates Δ G (A.subst σ₀) t (x.2.lift k).T w) :
      ∃ w' c, TEvaluates Δ G (A.subst σ₀) t (x.2.lift k).T w' ∧ w.LE Δ w' ∧
        TEvaluates Δ fP (A.subst σ₀) t (x.2.lift k).T c ∧
        c.Named Δ w' (b.subst (σ₀.cons t)) := by
    induction hw' with
    | bot =>
      exact ⟨.bot, .bot, .bot, .refl trivial, .bot, .bot (.bot (.bot (.sort rfl)))⟩
    | @entry q hq hlabq hinq =>
      obtain ⟨pc, hpc, hpceq⟩ : ∃ pc ∈ cs, pc.1 = ⟨q.tm, q.inp.T, q.out.T⟩ := by
        have : (⟨q.tm, q.inp.T, q.out.T⟩ : Entry TShape) ∈
            (Shape.T (n := nF+1) (ShapeS.lam A'' G)).entries :=
          List.mem_map_of_mem (f := fun e => (⟨e.tm, e.inp.T, e.out.T⟩ : Entry TShape)) hq
        rw [hent, List.mem_map] at this
        obtain ⟨pc, hpc, heq⟩ := this
        exact ⟨pc, hpc, heq⟩
      have hcode := hevc pc hpc
      have hdomq := hout pc hpc
      rw [hpceq] at hcode hdomq
      have hqt : Δ ⊢ q.tm ≡ t : A.subst σ₀ := hlabq.2
      have hc' : TEvaluates Δ fP (A.subst σ₀) t (x.2.lift k).T pc.2 :=
        hcode.mono hΔ ⟨hPiLab.1, hPiLab.1.symm.defeqDF hqt⟩ hinq
      refine ⟨q.out.T, pc.2, .entry q hq hlabq hinq, ?_, hc', ?_⟩
      · exact .refl (TShape.WF.T.2 (hwG.2.2.1.1 q hq).2.2.2)
      · have happ : Δ ⊢ .app ((VExpr.lam A b).subst σ₀) q.tm ≡ b.subst (σ₀.cons t) :
            B.subst (σ₀.cons t) := by
          have h1 := VEnv.IsDefEq.appDF hfσ hqt.symm
          rw [subst, inst_lift_cons] at h1
          exact h1.symm.trans hbeta
        exact hdomq.defeq hΔ (toW hc') happ
    | lower hle' _ ih =>
      obtain ⟨w', c, hw'', hlew, hIc, hdc⟩ := ih
      exact ⟨w', c, hw'', hle'.trans hΔ hlew, hIc, hdc⟩
    | @join w₁ w₂ hcj hv₁ hv₂ ih₁ ih₂
    obtain ⟨w₁', c₁, hv₁', hle₁, hc₁, hd₁⟩ := ih₁
    obtain ⟨w₂', c₂, hv₂', hle₂, hc₂, hd₂⟩ := ih₂
    have hcw : w₁'.Compat Δ w₂' := by
      refine TEvaluates.compat hΔ ?_ hwxT hv₁' hv₂'
      exact hwG.2.2.1.2.retype hA''
    have hcc : c₁.Compat Δ c₂ := by
      refine TEvaluates.compat hΔ ?_ hwxT hc₁ hc₂
      exact hwPi.2.2.2.1.2.retype hPiLab.1
    have hc : TEvaluates Δ fP (A.subst σ₀) t (x.2.lift k).T (c₁.join c₂) := .join hcc hc₁ hc₂
    have hcty := toT hc
    have hjc := TShape.le_join hΔ (hc₁.wf hΔ hfPw) (hc₂.wf hΔ hfPw) hcc
    have hj := TShape.le_join hΔ (hv₁'.wf hΔ hwout) (hv₂'.wf hΔ hwout) hcw
    refine ⟨w₁'.join w₂', c₁.join c₂, .join hcw hv₁' hv₂', ?_, hc, ?_⟩
    · exact TShape.join_le hΔ (hle₁.trans hΔ hj.1) (hle₂.trans hΔ hj.2)
    exact (hd₁.mono_r hΔ hjc.1 hcty).join hΔ hcw (hd₂.mono_r hΔ hjc.2 hcty)
  obtain ⟨y', c, hy', hyle, hc, hdc⟩ := key hevG
  -- the lookup's value is an approximant of the body at the stage
  have hIy : Interp Δ (A :: Γ) b (σ₀.cons t) (ρ₀.push x) y' := by
    cases hF' with
    | lam _ _ hwf' _ hbody' hle' =>
      have hcov := hle'.lam_decomp hΔ hwf' (.refl hwf'.2.2.1)
      have := graph_lookup_body hΓA hA hb hΔ W0 hbody' hwxT hwρ ht (.step hAσ)
        (hy'.trans hΔ fun e he => (hcov e he).retype hA'')
      exact this.mono_val hΔ (Valuation.LE.push.2 ⟨.refl hwρ, hxlx⟩)
  refine ⟨y', c, hIy, ?_, toI hc, hdc, toW hc⟩
  exact (TShape.self_le_lift hΔ hkn hm.wf).trans hΔ hyle

/-- **Semantic typing decodes under a λ.** -/
theorem SoundTy.lam_inv {Γ : List VExpr} {A b B : VExpr} {u v : VLevel}
    (hΓ : ⊢ Γ) (hA : Γ ⊢ A : .sort u) (hB : A :: Γ ⊢ B : .sort v)
    (hb : A :: Γ ⊢ b : B) (hAt : IsTypeAt Γ A)
    (H : SoundTy Γ (.lam A b) (.forallE A B)) : SoundTy (A :: Γ) b B := by
  intro Δ σ ρ hAdm m hm
  rw [← Subst.tail_cons_head σ, ← Valuation.tail_push_head ρ] at hAdm hm ⊢
  exact SoundTy.lam_inv_at hΓ hA hB hb hAt H hAdm hm

theorem lams_typed : ∀ (Bs : List VExpr) {Γ : List VExpr} {b T : VExpr} {v : VLevel},
    ⊢ (Bs.reverse ++ Γ) → Bs.reverse ++ Γ ⊢ b : T → Bs.reverse ++ Γ ⊢ T : .sort v →
    ∃ w, (Γ ⊢ .lams Bs b : .foralls Bs T) ∧ Γ ⊢ .foralls Bs T : .sort w
  | [], _, _, _, _, _, hb, hT => ⟨_, by simpa using hb, by simpa using hT⟩
  | A :: As, Γ, b, T, v, hctx, hb, hT => by
    have e : (A :: As).reverse ++ Γ = As.reverse ++ (A :: Γ) := by simp
    rw [e] at hctx hb hT
    obtain ⟨_, u, hA⟩ : ⊢ (A :: Γ) := onCtx_append_right hctx
    obtain ⟨w, h1, h2⟩ := lams_typed As hctx hb hT
    exact ⟨_, VEnv.IsDefEq.lamDF hA h1, VEnv.IsDefEq.forallEDF hA h2⟩

/-- **Semantic typing decodes under a telescope of λs.** -/
theorem SoundTy.lams_inv : ∀ (Bs : List VExpr) {Γ : List VExpr} {b T : VExpr} {v : VLevel},
    ⊢ (Bs.reverse ++ Γ) → Bs.reverse ++ Γ ⊢ b : T → Bs.reverse ++ Γ ⊢ T : .sort v →
    (VExpr.lams Bs b).Pinned Γ →
    SoundTy Γ (.lams Bs b) (.foralls Bs T) → SoundTy (Bs.reverse ++ Γ) b T
  | [], _, _, _, _, _, _, _, _, H => by simpa using H
  | A :: As, Γ, b, T, v, hctx, hb, hT, hP, H => by
    have e : (A :: As).reverse ++ Γ = As.reverse ++ (A :: Γ) := by simp
    rw [e] at hctx hb hT ⊢
    obtain ⟨hΓ, u, hA⟩ : ⊢ (A :: Γ) := onCtx_append_right hctx
    obtain ⟨w, h1, h2⟩ := lams_typed As hctx hb hT
    exact SoundTy.lams_inv As hctx hb hT hP.2.2 (SoundTy.lam_inv hΓ hA h2 h1 hP.1 H)

/-- `sound_lam_eq_of` at one domain, needing of it only that it names itself. -/
theorem sound_lam_eq_of' {Γ : List VExpr} {A b b' : VExpr} {u : VLevel}
    (hA : Γ ⊢ A : .sort u) (hcA : CodeAt Γ A)
    (ihb : SoundEq (A :: Γ) b b')
    {Δ : List VExpr} {σ ρ} (hAdm : Adm Δ Γ σ ρ)
    {m : TShape} (H : Interp Δ Γ (.lam A b) σ ρ m) :
    Interp Δ Γ (.lam A b') σ ρ m := by
  have W := hAdm.stage
  cases H with | bot => exact .bot | @lam _ _ _ _ _ _ _ _ _ hA' hd hwf hNV hbody hle
  refine .lam hA' hd hwf hNV (fun e he => ?_) hle ⟨u, hA⟩
  have hwe := hwf.2.2.1.1 e he
  have W' : SubstEq _ (σ.cons e.tm) (σ.cons e.tm) (A :: Γ) := .cons W hA hwe.2.1
  have hAdm' : Adm _ (A :: Γ) (σ.cons e.tm) (ρ.push e.inp.T) :=
    .cons hAdm W' W.wf hA' ⟨hNV e he, hcA hAdm hA'⟩
  exact (ihb hAdm').1 (hbody e he)

/-- **An open equivalence lifts under a telescope of λs.** -/
theorem sound_lams_eq : ∀ (Bs : List VExpr) {Γ : List VExpr} {b b' : VExpr},
    ⊢ (Bs.reverse ++ Γ) → (VExpr.lams Bs b).Pinned Γ →
    (∀ ⦃Δ σ ρ⦄, Adm Δ (Bs.reverse ++ Γ) σ ρ →
      ∀ {m}, Interp Δ (Bs.reverse ++ Γ) b σ ρ m ↔ Interp Δ (Bs.reverse ++ Γ) b' σ ρ m) →
    SoundEq Γ (.lams Bs b) (.lams Bs b')
  | [], Γ, b, b', _, _, H => by
    intro Δ σ ρ hAdm m; simpa using H (by simpa using hAdm) (m := m)
  | A :: As, Γ, b, b', hctx, hP, H => by
    have e : (A :: As).reverse ++ Γ = As.reverse ++ (A :: Γ) := by simp
    rw [e] at hctx H
    obtain ⟨_, u, hA⟩ : ⊢ (A :: Γ) := onCtx_append_right hctx
    have ih := sound_lams_eq As hctx hP.2.2 H
    intro Δ σ ρ hAdm m
    exact ⟨sound_lam_eq_of' hA hP.1.2.1 ih hAdm, sound_lam_eq_of' hA hP.1.2.1 ih.symm hAdm⟩


end Lean4Lean.Labelled
