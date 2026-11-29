import Lean4Lean.Theory.Typing.Labelled
import Lean4Lean.Theory.Typing.Recursor

/-!
# Constructor specs from a well-formed block

`VInductDecl.WF` checks a constructor's type in `envT`, the environment extended by the block's
type formers. Reading off that the result's arguments are typed along the type former's telescope
(`CtorSpec0.res`) inverts an application, which takes unique typing and Π-injectivity in `envT`:
`VEnv.TypingInv`. Given them there, every field of `CtorSpec0` follows (`CtorSpec0.of_block`).
-/

namespace Lean4Lean
open VExpr

/-- Unique typing and Π-injectivity at one environment and level bound. -/
structure VEnv.TypingInv (env : VEnv) (U : Nat) : Prop where
  uniq {Γ : List VExpr} {e₁ e₂ e₃ A B : VExpr} : OnCtx Γ (env.IsType U) →
    env.IsDefEq U Γ e₁ e₂ A → env.IsDefEq U Γ e₂ e₃ B → ∃ u, env.IsDefEq U Γ A B (.sort u)
  forallE_inv {Γ : List VExpr} {A B A' B' : VExpr} : OnCtx Γ (env.IsType U) →
    env.IsDefEqU U Γ (.forallE A B) (.forallE A' B') →
    (∃ u, env.IsDefEq U Γ A A' (.sort u)) ∧ ∃ u, env.IsDefEq U (A::Γ) B B' (.sort u)

namespace VEnv
variable {env : VEnv} {U : Nat}

/-- The labelled model gives both. -/
theorem typingInv_labelled (henv : env.Ordered) (δ : Name → Option VExpr)
    (hδ : ∀ {c b}, δ c = some b → ∃ ci, env.constants c = some ci ∧
      env.IsDefEq ci.uvars [] (.const c (VLevel.params ci.uvars)) b ci.type)
    (hS : @Labelled.LabelledSound (labelledModel env U henv δ hδ))
    (hF : @Labelled.IndFacts (labelledModel env U henv δ hδ)) : env.TypingInv U where
  uniq hΓ h1 h2 := IsDefEq.uniq_labelled henv δ hδ hS hF hΓ h1 h2
  forallE_inv hΓ H := IsDefEqU.forallE_inv_labelled henv δ hδ hS hF hΓ H

namespace TypingInv
variable (hI : env.TypingInv U) (henv : env.Ordered)
include hI

theorem of_r {Γ e₁ e₂ A} (hΓ : OnCtx Γ (env.IsType U)) (h1 : env.IsDefEqU U Γ e₁ e₂)
    (h2 : env.HasType U Γ e₂ A) : env.IsDefEq U Γ e₁ e₂ A :=
  let ⟨_, h⟩ := h1
  let ⟨_, hu⟩ := hI.uniq hΓ h h2
  .defeqDF hu h

include henv in
/-- `HasType.appN_invT`, from `TypingInv`. -/
theorem appN_invT {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U)) :
    ∀ {Δ As B τ f as},
    env.HasType U Γ f ((VExpr.foralls As B).subst τ) → Ctx.SubstEq env U Γ τ τ Δ →
    env.IsTele U Δ As → (f.appN as).WF env U Γ → as.length = As.length →
    Ctx.SubstEq env U Γ (τ.consList as) (τ.consList as) (As.reverse ++ Δ)
  | _, [], _, _, _, [], _, hτ, _, _, _ => hτ
  | Δ, A :: As, B, τ, f, a :: as, hf, hτ, .cons ⟨_, hA⟩ hAs, hwf, hlen => by
    have hwf1 := appN_wf_prefix henv hΓ (as := [a]) (bs := as) hwf
    obtain ⟨A₁, B₁, h1, h2⟩ := hwf1.app_inv henv hΓ
    have hu : env.IsDefEqU U Γ (.forallE A₁ B₁)
        (.forallE (A.subst τ) ((VExpr.foralls As B).subst τ.lift)) :=
      let ⟨_, h⟩ := hI.uniq hΓ h1 hf; ⟨_, h⟩
    have ⟨⟨u, hA'⟩, _⟩ := hI.forallE_inv hΓ hu
    have ha : env.HasType U Γ a (A.subst τ) := .defeqDF hA' h2
    have hτ' : Ctx.SubstEq env U Γ (τ.cons a) (τ.cons a) (A :: Δ) := .cons hτ hA ha
    have hfa := hf.app ha
    rw [inst_lift_cons] at hfa
    have := appN_invT hΓ (Δ := A :: Δ) hfa hτ' hAs hwf (Nat.succ.inj hlen)
    rw [List.reverse_cons, List.append_assoc]; exact this

include henv in
/-- `TeleDefEq.foralls`, from `TypingInv`. -/
theorem teleDefEq_foralls : ∀ {Γ As Bs R}, OnCtx Γ (env.IsType U) →
    env.TeleDefEq U Γ As Bs → env.IsTele U Γ Bs → env.IsType U (Bs.reverse ++ Γ) R →
    env.IsDefEqU U Γ (.foralls As R) (.foralls Bs R)
  | _, [], [], _, _, .nil, _, ⟨_, hR⟩ => ⟨_, hR⟩
  | Γ, A :: As, B :: Bs, R, hΓ, .cons hAB t, .cons ⟨_, hB⟩ tB, hR => by
    have h1 := hI.of_r hΓ hAB hB
    have ⟨_, h2⟩ := teleDefEq_foralls (Γ := B :: Γ) (R := R) ⟨hΓ, _, hB⟩ t tB
      (by simpa using hR)
    have ⟨_, hY⟩ := tB.foralls (B := R) (by simpa using hR)
    have h3 := hI.of_r (Γ := B :: Γ) ⟨hΓ, _, hB⟩ ⟨_, h2⟩ hY
    have h4 := h3.defeqDFC henv (.succ .zero h1.symm)
    exact ⟨_, .forallEDF h1 h4⟩

include henv in
/-- `TeleDefEq.defeqCtx`, from `TypingInv`. -/
theorem teleDefEq_defeqCtx :
    ∀ {Γ' Γ As Bs}, env.TeleDefEq U Γ As Bs → env.IsDefEqCtx U [] Γ' Γ →
      OnCtx Γ (env.IsType U) → env.IsTele U Γ Bs →
      env.IsDefEqCtx U [] (As.reverse ++ Γ') (Bs.reverse ++ Γ)
  | _, _, [], [], .nil, hΓ, _, _ => hΓ
  | _, _, _ :: _, _ :: _, .cons hAB t, hΓ, hwf, .cons ⟨_, hB⟩ tB => by
    have h1 := (hI.of_r hwf hAB hB).defeqDFC henv (hΓ.symm henv)
    simpa using teleDefEq_defeqCtx t (.succ hΓ h1) ⟨hwf, _, hB⟩ tB

end TypingInv

theorem Ctx.SubstEq.mono {env env' : VEnv} (hle : env ≤ env') {Γ₀ σ σ'} :
    ∀ {Γ}, Ctx.SubstEq env U Γ₀ σ σ' Γ → Ctx.SubstEq env' U Γ₀ σ σ' Γ
  | _, .nil => .nil
  | _, .cons W hA h => .cons (Ctx.SubstEq.mono hle W) (hA.mono hle) (h.mono hle)

end VEnv

theorem VEnv.isTele_of_foralls {env : VEnv} {U : Nat} (henv : env.Ordered) :
    ∀ {Γ As B V}, env.HasType U Γ (.foralls As B) V → env.IsTele U Γ As
  | _, [], _, _, _ => .nil
  | _, _ :: _, _, _, h =>
    have ⟨hA, ⟨_, hB⟩⟩ := VEnv.HasType.forallE_inv henv h
    .cons hA (isTele_of_foralls henv hB)

namespace Labelled
variable [LModel]
open VEnv (isTele_of_foralls)

/-- **A constructor of a well-formed block satisfies `CtorSpec0`**, given unique typing and
Π-injectivity in `envT`, the environment the block's constructors are checked in. -/
theorem CtorSpec0.of_block {env₀ envT : VEnv} {d : VInductDecl} {t : Nat} {T : VInductiveType}
    {c : VConstructor} (hd : d.WF env₀) (hT : env₀.addConstList d.typeConsts = some envT)
    (henvT : envT.Ordered) (hinv : ∀ U, envT.TypingInv U) (hle : envT ≤ LModel.env)
    (hind : IndSpec T.name d t T) (hc : c ∈ T.ctors)
    (hconst : LModel.env.constants c.name = some ⟨d.uvars, c.type⟩) :
    CtorSpec0 c.name d t T c := by
  have hTmem : T ∈ d.types := List.mem_of_getElem? hind.type
  have hTall : T ∈ d.allTypes := List.mem_append_left _ hTmem
  obtain ⟨hTW, hcs⟩ := hd.ctors envT hT T hTall
  have hcW := hcs c hc
  obtain ⟨ps, Ds, hty, htele, hFW, -, -⟩ := hcW.shape
  rw [VInductiveType.typeApp_of_none (hd.types T hTmem).2] at hty
  have hleT : env₀ ≤ envT := VEnv.addConstList_le hT
  have hI := hinv d.uvars
  -- the telescope of parameters and fields, and the declared one related to it
  have hpt : envT.IsTele d.uvars [] d.params := hd.params.mono hleT
  obtain ⟨hft, hfd⟩ := hFW.tele
  have htAll : envT.IsTele d.uvars [] (d.params ++ c.fields.map (·.type)) :=
    hpt.append (by simpa using hft)
  have hdAll : envT.TeleDefEq d.uvars [] (ps ++ Ds) (d.params ++ c.fields.map (·.type)) :=
    htele.append (by simpa using hfd)
  have hctx : envT.IsDefEqCtx d.uvars [] (ps ++ Ds).reverse
      (d.params ++ c.fields.map (·.type)).reverse := by
    simpa using hI.teleDefEq_defeqCtx henvT hdAll .zero trivial htAll
  -- the result type, over the parameters and fields
  have hR : envT.IsType d.uvars (d.params ++ c.fields.map (·.type)).reverse
      (.appN (.const T.name (VLevel.params d.uvars))
        (VExpr.bvars d.params.length c.fields.length ++ c.indices)) := by
    have h := hcW.type
    rw [hty] at h
    obtain ⟨_, ⟨u, hR⟩⟩ := VEnv.IsType.foralls_inv henvT h
    rw [List.append_nil] at hR
    exact ⟨u, hR.defeqDFC henvT hctx⟩
  have hdefeq : envT.IsDefEqU d.uvars [] c.type
      (.foralls (d.params ++ c.fields.map (·.type))
        (.appN (.const T.name (VLevel.params d.uvars))
          (VExpr.bvars d.params.length c.fields.length ++ c.indices))) := by
    rw [hty]; exact hI.teleDefEq_foralls henvT trivial hdAll htAll (by simpa using hR)
  -- the result type at levels, in `envT`
  have hRls : ∀ {ls : List VLevel}, (∀ l ∈ ls, l.WF LModel.U) → ls.length = d.uvars →
      ∃ u, envT.HasType LModel.U (ctorTele d c ls)
        (.appN (.const T.name ls) (ctorResArgs d c ls)) (.sort u) := fun hls hlen => by
    obtain ⟨u, h⟩ := hR
    have h' := h.instL hls
    rw [VExpr.instL_appN, List.map_append, VExpr.instL_bvars] at h'
    simp only [VExpr.instL, VLevel.inst_map_id hlen] at h'
    exact ⟨_, by rw [ctorTele_eq]; exact h'⟩
  -- the constructor at its telescope, at a sort
  have hctorTy : ∀ {ls : List VLevel}, (∀ l ∈ ls, l.WF LModel.U) → ls.length = d.uvars →
      ∃ u, LModel.env.IsDefEq LModel.U [] (c.type.instL ls) (ctorPi d T c ls) (.sort u) :=
      fun {ls} hls hlen => by
    have hU := hinv LModel.U
    obtain ⟨u, hR⟩ := hRls hls hlen
    have hAs : envT.IsTele LModel.U [] (ctorArgTys d c ls) := by
      have := htAll.instL hls
      simpa [ctorArgTys] using this
    obtain ⟨_, hX⟩ := VEnv.IsTele.foralls hAs (B := .appN (.const T.name ls) (ctorResArgs d c ls))
      ⟨u, by simpa [ctorTele] using hR⟩
    have hd' := hdefeq.instL hls
    have e1 : (VExpr.foralls (d.params ++ c.fields.map (·.type))
        (.appN (.const T.name (VLevel.params d.uvars))
          (VExpr.bvars d.params.length c.fields.length ++ c.indices))).instL ls = ctorPi d T c ls := by
      simp [instL_foralls', VExpr.instL_appN, VExpr.instL_bvars, VExpr.instL,
        VLevel.inst_map_id hlen, ctorPi, ctorArgTys, ctorResArgs, List.map_map, Function.comp_def]
    rw [e1] at hd'
    exact ⟨_, (hU.of_r (Γ := []) trivial hd' hX).mono hle⟩
  refine ⟨hind, hc, rfl, hconst, ?_, hcW.indices.1, hdefeq.mono hle, ?_, ?_,
    hctorTy⟩
  · have := htAll.onCtx (Γ := []) trivial
    simp only [List.append_nil] at this
    exact this.mono fun h => h.mono hle
  · intro ls hls hlen
    obtain ⟨u, h⟩ := hRls hls hlen
    have hU := hinv LModel.U
    have hΘ : OnCtx (ctorTele d c ls) (envT.IsType LModel.U) := by
      rw [ctorTele_eq]
      have := htAll.onCtx (Γ := []) trivial
      simp only [List.append_nil] at this
      exact this.instL hls
    -- the type former's telescope at levels
    obtain ⟨_, hTd⟩ := hTW.defeq
    have hTd' := hTd.instL hls
    rw [instL_foralls'] at hTd'
    have hAs : envT.IsTele LModel.U [] (indArgTys d T ls) := by
      have := (isTele_of_foralls henvT hTd.hasType.2).instL hls
      simpa [indArgTys] using this
    obtain ⟨_, hX⟩ := hAs.foralls (B := .sort (d.level.inst ls))
      ⟨_, VEnv.HasType.sort (VLevel.WF.inst hls)⟩
    have hcT : envT.constants T.name = some ⟨d.uvars, T.type⟩ :=
      VEnv.addConstList_constants_of_mem hT (List.mem_map.2 ⟨T, hTmem, rfl⟩)
    have hf0 : envT.HasType LModel.U [] (.const T.name ls)
        (.foralls (indArgTys d T ls) (.sort (d.level.inst ls))) := by
      have h0 := VEnv.HasType.const (Γ := []) hcT hls hlen
      have e := hU.of_r (Γ := []) trivial ⟨_, by simpa [indArgTys, VExpr.instL] using hTd'⟩ hX
      exact .defeqDF e h0
    have hcl : (VExpr.foralls (indArgTys d T ls) (.sort (d.level.inst ls))).ClosedN :=
      VEnv.IsDefEq.closedN henvT hX trivial
    have hf : envT.HasType LModel.U (ctorTele d c ls) (.const T.name ls)
        ((VExpr.foralls (indArgTys d T ls) (.sort (d.level.inst ls))).subst Subst.dflt) := by
      rw [hcl.subst_eq Subst.Fixes.zero]; exact hf0.weak0 henvT
    have hlenA : (ctorResArgs d c ls).length = (indArgTys d T ls).length := by
      simp [ctorResArgs, VExpr.bvars, hcW.indices.1]
    have W := hU.appN_invT henvT hΘ hf .nil hAs ⟨_, h⟩ hlenA
    have e : (indArgTys d T ls).reverse ++ [] = indTele d T ls := by
      simp [indArgTys, indTele]
    rw [e] at W
    exact W.mono hle
  · intro ls hls hlen
    obtain ⟨u, h⟩ := hRls hls hlen
    exact ⟨u, h.mono hle⟩

end Labelled
end Lean4Lean
