import Lean4Lean.Theory.Typing.Labelled.QuotJoin

/-! # Directedness

Two approximants of a typed term have a common upper bound that is again an approximant. This is
intgrah's `HasIdeality`, and it is what lets the approximant set be read as an ideal.

It is an induction on the *first* of the two interpretation derivations (`Interp.dirAt`), not on
typing: a recursor's leaves interpret its iota rules' right sides, which mention the recursor
again, so their typings are not subderivations of the recursor's, while their interpretations are
subderivations of the recursor's. The induction proves `SoundDirAt`: directedness of one
approximant against every approximant at every later stage and larger valuation, which is what the
cross pairs of an appended graph ask under a binder. The term's typing, inverted a layer at a time,
supplies what moving a derivation between stages needs (`Interp.stage`).

Nothing downstream carries a directedness premise: a lemma that needs two approximants joined
takes a typing and reads `IsDefEq.dir`; a substitution's in-range slots go through `SubstEq.dir`. -/

namespace Lean4Lean.Labelled
set_option linter.unusedSectionVars false
open VExpr
variable [LModel]

/-- Directedness of the approximant set at one stage and valuation, his `HasIdeality`: a common
upper bound *in the set*. The hypothesis is `Valuation.WF`, not `Adm`, so the recursive call under
a binder, at the joined argument slot, has nothing to type. -/
def SoundDir (Γ : List VExpr) (t : VExpr) : Prop :=
  ∀ {{Δ : List VExpr}} {σ ρ}, ⊢ Δ → SubstEq Δ σ σ Γ → Valuation.WF Δ Γ ρ →
    ∀ {{m₁ m₂}}, Interp Δ Γ t σ ρ m₁ → Interp Δ Γ t σ ρ m₂ →
      ∃ s, TShape.WF Δ s ∧ Interp Δ Γ t σ ρ s ∧ TShape.LE Δ m₁ s ∧ TShape.LE Δ m₂ s

/-- Directedness gives compatibility and the join, `popl27`'s form. -/
theorem SoundDir.join {Γ : List VExpr} {t} (h : SoundDir Γ t) {Δ σ ρ} (hΔ : ⊢ Δ)
    (W : SubstEq Δ σ σ Γ) (hρ : ρ.WF Δ Γ) {m₁ m₂}
    (h₁ : Interp Δ Γ t σ ρ m₁) (h₂ : Interp Δ Γ t σ ρ m₂) :
    TShape.Compat Δ m₁ m₂ ∧ Interp Δ Γ t σ ρ (m₁.join m₂) :=
  have ⟨_, hws, hs, hle₁, hle₂⟩ := h hΔ W hρ h₁ h₂
  ⟨.of_common_upper hΔ hws hle₁ hle₂, hs.mono hΔ (TShape.join_le hΔ hle₁ hle₂)⟩

theorem _root_.Lean4Lean.VEnv.IsDefEq.stage {Γ : List VExpr} {t t' A : VExpr} (hΓ : ⊢ Γ)
    (H : Γ ⊢ t ≡ t' : A) {Δ : List VExpr} {σ σ' : Subst} (hΔ : ⊢ Δ)
    (W : SubstEq Δ σ σ' Γ) {ρ m} (h : Interp Δ Γ t σ ρ m) : Interp Δ Γ t σ' ρ m :=
  h.stage hΔ hΓ H.hasType.1 W

/-- Above a λ-shape there is only a λ-shape. -/
theorem TShape.LE.lam_ub {Δ : List VExpr} {n} {A : VExpr} {g : ShapeFun n} {z : TShape}
    (h : LE Δ (Shape.T (n := n+1) (ShapeS.lam A g)) z) :
    ∃ (k : Nat) (A' : VExpr) (g' : ShapeFun k),
      z = Shape.T (n := k+1) (ShapeS.lam A' g') := by
  obtain ⟨j, t⟩ := z
  obtain ⟨M, _, _, h2⟩ := h.src_succ
  cases j with | zero => cases t <;> cases h2 | succ j
  cases t with | lam A' g' => exact ⟨j, A', g', rfl⟩ | _ => cases h2

/-- And its domain label is the same one. -/
theorem TShape.LE.lam_dom {Δ : List VExpr} {n k} {A A' : VExpr}
    {g : ShapeFun n} {g' : ShapeFun k}
    (h : LE Δ (Shape.T (n := n+1) (ShapeS.lam A g))
      (Shape.T (n := k+1) (ShapeS.lam A' g'))) : TyEq Δ A A' := by
  obtain ⟨M, _, _, h2⟩ := h.at_succ
  exact h2.2.2.2.1

/-- A table entry at levels: the constant unfolds to the body. -/
theorem LModel.δ_unfold' (hδ : LModel.δ c = some b) (hc : LModel.env.constants c = some ci)
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = ci.uvars) :
    [] ⊢ .const c ls ≡ b.instL ls : ci.type.instL ls := by
  obtain ⟨ci', hc', h⟩ := LModel.δ_unfold hδ
  cases hc.symm.trans hc'
  have := VEnv.IsDefEq.instL hls h
  simpa [VExpr.instL, VLevel.inst_map_id hlen] using this

theorem LModel.δ_typed' (hδ : LModel.δ c = some b) (hc : LModel.env.constants c = some ci)
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = ci.uvars) :
    [] ⊢ b.instL ls : ci.type.instL ls := (LModel.δ_unfold' hδ hc hls hlen).hasType.2

/-- In the empty context every stage and valuation give the same approximants. -/
theorem Interp.nil_stage {Δ : List VExpr} (hΔ : ⊢ Δ) {t T : VExpr} (ht : [] ⊢ t : T)
    {σ ρ σ' ρ' m} (H : Interp Δ [] t σ ρ m) : Interp Δ [] t σ' ρ' m :=
  (H.stage hΔ (show ⊢ ([] : List VExpr) from trivial) ht .nil).mono_val hΔ (fun {_ _} h => nomatch h)

/-- **Two curried constructor shapes join**: the join is again one, with each node's domain
witness read from the side its position falls in. -/
theorem ctorConst_join {Δ Γ : List VExpr} (hΔ : ⊢ Δ) {cn : Name} {ls : List VLevel} {d t T c}
    {σ ρ} (hc : CtorSpec cn d t T c) (hδ : LModel.δ cn = none) (hi : LModel.env.inducts cn = none)
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.uvars)
    {cs₁ cs₂ : TShape} {dom₁ dom₂ dcod₁ dcod₂ : List Nat → TShape}
    (hcs₁ : CurriedI (ctorOut cn ls d.params.length (Univ.mk (d.level.inst ls)).rel) Δ [] []
      (ctorArgTys d c ls) cs₁) (hw₁ : cs₁.WF Δ)
    (hd₁ : ∀ path pre e, cs₁.follow path = some (pre ++ [e]) →
      Interp Δ (teleCtx (ctorArgTys d c ls) pre.length) (teleEntry (ctorArgTys d c ls) pre.length)
        (pathStage pre) (pathVal pre) (dom₁ path))
    (hs₁ : ∀ path pre e, cs₁.follow path = some (pre ++ [e]) →
      (dom₁ path).HasType Δ .type ∧
      (dom₁ path).Slot Δ ((teleEntry (ctorArgTys d c ls) pre.length).subst (pathStage pre))
        e.tm e.inp)
    (hdc₁ : ∀ path es, cs₁.follow path = some es → es.length = (ctorArgTys d c ls).length →
      Interp Δ (ctorArgTys d c ls).reverse (.appN (.const T.name ls) (ctorResArgs d c ls))
        (pathStage es) (pathVal es) (dcod₁ path))
    (hsc₁ : ∀ path es, cs₁.follow path = some es → es.length = (ctorArgTys d c ls).length →
      (dcod₁ path).HasType Δ .type ∧
      (dcod₁ path).Slot Δ ((VExpr.appN (.const T.name ls) (ctorResArgs d c ls)).subst (pathStage es))
        (.appN (.const cn ls) (es.map (·.tm))) (cs₁.leafOf es))
    (hcs₂ : CurriedI (ctorOut cn ls d.params.length (Univ.mk (d.level.inst ls)).rel) Δ [] []
      (ctorArgTys d c ls) cs₂) (hw₂ : cs₂.WF Δ)
    (hd₂ : ∀ path pre e, cs₂.follow path = some (pre ++ [e]) →
      Interp Δ (teleCtx (ctorArgTys d c ls) pre.length) (teleEntry (ctorArgTys d c ls) pre.length)
        (pathStage pre) (pathVal pre) (dom₂ path))
    (hs₂ : ∀ path pre e, cs₂.follow path = some (pre ++ [e]) →
      (dom₂ path).HasType Δ .type ∧
      (dom₂ path).Slot Δ ((teleEntry (ctorArgTys d c ls) pre.length).subst (pathStage pre))
        e.tm e.inp)
    (hdc₂ : ∀ path es, cs₂.follow path = some es → es.length = (ctorArgTys d c ls).length →
      Interp Δ (ctorArgTys d c ls).reverse (.appN (.const T.name ls) (ctorResArgs d c ls))
        (pathStage es) (pathVal es) (dcod₂ path))
    (hsc₂ : ∀ path es, cs₂.follow path = some es → es.length = (ctorArgTys d c ls).length →
      (dcod₂ path).HasType Δ .type ∧
      (dcod₂ path).Slot Δ ((VExpr.appN (.const T.name ls) (ctorResArgs d c ls)).subst (pathStage es))
        (.appN (.const cn ls) (es.map (·.tm))) (cs₂.leafOf es))
    -- a constructor with no arguments: its one path is empty, and both sides end there
    (h0 : ∃ D, ctorArgTys d c ls = [] →
      Interp Δ [] (.appN (.const T.name ls) (ctorResArgs d c ls)) (pathStage []) (pathVal []) D ∧
      D.HasType Δ .type ∧
      D.Slot Δ ((VExpr.appN (.const T.name ls) (ctorResArgs d c ls)).subst (pathStage []))
        (.const cn ls) (cs₁.join cs₂)) :
    cs₁.Compat Δ cs₂ ∧ (cs₁.join cs₂).WF Δ ∧ Interp Δ Γ (.const cn ls) σ ρ (cs₁.join cs₂) ∧
      cs₁.LE Δ (cs₁.join cs₂) ∧ cs₂.LE Δ (cs₁.join cs₂) := by
  have O := hc.curriedOut hls hlen (Univ.mk (d.level.inst ls)).rel
  have hTs : ⊢ (ctorArgTys d c ls).reverse := hc.tele' hls
  have hcc := CurriedI.compat O (hc.curriedOut_compat hls hlen _) hTs (Q := []) rfl hΔ ArgsEq.nil
    .nil (by simp) (by simp) hw₁ hw₂
    hcs₁ hcs₂
  have hwj := hw₁.join hΔ hcc hw₂
  have ⟨hl₁, hl₂⟩ := TShape.le_join hΔ hw₁ hw₂ hcc
  refine ⟨hcc, hwj, ?_, hl₁, hl₂⟩
  -- a node of the join is a lifted node of one side; its witness is that side's
  have key {dom : List Nat → TShape} {cs : TShape} (hK : cs.1 ≤ max cs₁.1 cs₂.1) (hw : cs.WF Δ)
      (hd : ∀ path pre e, cs.follow path = some (pre ++ [e]) →
        Interp Δ (teleCtx (ctorArgTys d c ls) pre.length)
          (teleEntry (ctorArgTys d c ls) pre.length) (pathStage pre) (pathVal pre) (dom path))
      (hs : ∀ path pre e, cs.follow path = some (pre ++ [e]) →
        (dom path).HasType Δ .type ∧
        (dom path).Slot Δ ((teleEntry (ctorArgTys d c ls) pre.length).subst (pathStage pre))
          e.tm e.inp)
      {path pre e} (hf : (cs.lift (max cs₁.1 cs₂.1)).follow path = some (pre ++ [e])) :
      Interp Δ (teleCtx (ctorArgTys d c ls) pre.length) (teleEntry (ctorArgTys d c ls) pre.length)
        (pathStage pre) (pathVal pre) (dom path) ∧
      (dom path).HasType Δ .type ∧
      (dom path).Slot Δ ((teleEntry (ctorArgTys d c ls) pre.length).subst (pathStage pre))
        e.tm e.inp := by
    obtain ⟨es, hes, hrel⟩ := TShape.follow_lift hK hf
    obtain ⟨pre₀, e₀, rfl, hpre, ⟨j, hj, -, rfl⟩⟩ := Forall₂.append_single_inv hrel
    have hwes := TShape.follow_wf hw hes
    have hlen' : pre₀.length = pre.length := Lean4Lean.List.Forall₂.length_eq hpre
    have htm : pre.map (·.tm) = pre₀.map (·.tm) := map_tm_of_lift hpre
    have hstage : pathStage pre = pathStage pre₀ := by simp only [pathStage, htm]
    have hinp : List.Forall₂ (TShape.LE Δ) (pre₀.map (·.inp)) (pre.map (·.inp)) := by
      refine Forall₂.map_iff.2 (Forall₂.imp hpre fun a ha b _ hab => ?_)
      obtain ⟨j, hj, _, rfl⟩ := hab
      exact TShape.LE.le_lift hΔ hj (hwes a (List.mem_append_left _ ha)).1
    have hI := hd path pre₀ e₀ hes
    obtain ⟨hty, hsl⟩ := hs path pre₀ e₀ hes
    rw [hlen'] at hI hsl
    refine ⟨?_, hty, hsl.1.lift_subject hΔ hj, ?_⟩
    · rw [hstage]
      exact hI.mono_val hΔ fun {i _} _ => Valuation.ofList_le hinp i
    · rw [hstage]; exact hsl.2
  -- a full path of the join is a lifted full path of one side; its code is that side's
  have keyF {dcod : List Nat → TShape} {cs : TShape} (hK : cs.1 ≤ max cs₁.1 cs₂.1) (hw : cs.WF Δ)
      (hdc : ∀ path es, cs.follow path = some es → es.length = (ctorArgTys d c ls).length →
        Interp Δ (ctorArgTys d c ls).reverse (.appN (.const T.name ls) (ctorResArgs d c ls))
          (pathStage es) (pathVal es) (dcod path))
      (hsc : ∀ path es, cs.follow path = some es → es.length = (ctorArgTys d c ls).length →
        (dcod path).HasType Δ .type ∧
        (dcod path).Slot Δ ((VExpr.appN (.const T.name ls) (ctorResArgs d c ls)).subst
          (pathStage es)) (.appN (.const cn ls) (es.map (·.tm))) (cs.leafOf es))
      {path es} (hf : (cs.lift (max cs₁.1 cs₂.1)).follow path = some es)
      (hl : es.length = (ctorArgTys d c ls).length) :
      Interp Δ (ctorArgTys d c ls).reverse (.appN (.const T.name ls) (ctorResArgs d c ls))
          (pathStage es) (pathVal es) (dcod path) ∧
      (dcod path).HasType Δ .type ∧
      (dcod path).Slot Δ ((VExpr.appN (.const T.name ls) (ctorResArgs d c ls)).subst
        (pathStage es)) (.appN (.const cn ls) (es.map (·.tm)))
        ((cs.lift (max cs₁.1 cs₂.1)).leafOf es) := by
    obtain ⟨es₀, hes, hrel⟩ := TShape.follow_lift hK hf
    have hwes := TShape.follow_wf hw hes
    have hl₀ : es₀.length = (ctorArgTys d c ls).length :=
      (Lean4Lean.List.Forall₂.length_eq hrel).trans hl
    have htm := map_tm_of_lift hrel
    have hinp := lift_inputs_le hΔ hrel fun e he => (hwes e he).1
    have hps : pathStage es = pathStage es₀ := by simp only [pathStage, htm]
    obtain ⟨hty, hsl⟩ := hsc path es₀ hes hl₀
    obtain ⟨j, hj, hlf⟩ := leafOf_lift hrel hK
    refine ⟨?_, hty, ?_⟩
    · rw [hps]; exact (hdc path es₀ hes hl₀).mono_val hΔ fun {i _} _ => Valuation.ofList_le hinp i
    · rw [hlf, hps, htm]; exact ⟨hsl.1.lift_subject hΔ hj, hsl.2⟩
  obtain ⟨D0, hD0⟩ := h0
  refine .ctorConst (dom := fun path => match path with
      | [] => .bot
      | i :: is => if i < (cs₁.lift (max cs₁.1 cs₂.1)).entries.length then dom₁ (i :: is)
        else dom₂ ((i - (cs₁.lift (max cs₁.1 cs₂.1)).entries.length) :: is))
    (dcod := fun path => match path with
      | [] => D0
      | i :: is => if i < (cs₁.lift (max cs₁.1 cs₂.1)).entries.length then dcod₁ (i :: is)
        else dcod₂ ((i - (cs₁.lift (max cs₁.1 cs₂.1)).entries.length) :: is))
    hc hδ hi hls hlen (CurriedI.join O hΔ (by simp) hcc hw₁ hw₂ hcs₁ hcs₂) hwj
    (fun path pre e hf => ?_) (fun path pre e hf => ?_) (fun path es hf hl => ?_)
    (fun path es hf hl => ?_) (.refl hwj)
  rotate_left 2
  all_goals
    cases path with
    | nil =>
      first
        | (simp [TShape.follow] at hf; done)
        | (cases hf
           have h0 : ctorArgTys d c ls = [] := List.eq_nil_of_length_eq_zero hl.symm
           obtain ⟨hI0, hT0, hS0⟩ := hD0 h0
           first
             | (rw [h0]; exact hI0)
             | exact ⟨hT0, hS0⟩)
    | cons i is =>
      rcases TShape.follow_join hcc hf with ⟨hi', hf'⟩ | ⟨hi', hf'⟩
      · simp only [hi', if_true]
        first
          | (have := key (Nat.le_max_left ..) hw₁ hd₁ hs₁ hf'
             first | exact this.1 | exact this.2)
          | (have := keyF (Nat.le_max_left ..) hw₁ hdc₁ hsc₁ hf' hl
             first
               | exact this.1
               | (have hne := TShape.follow_cons_ne_nil hf'
                  rw [TShape.leafOf_ne_nil _ hne]
                  rw [TShape.leafOf_ne_nil _ hne] at this
                  exact this.2))
      · simp only [Nat.not_lt.2 hi', if_false]
        first
          | (have := key (Nat.le_max_right ..) hw₂ hd₂ hs₂ hf'
             first | exact this.1 | exact this.2)
          | (have := keyF (Nat.le_max_right ..) hw₂ hdc₂ hsc₂ hf' hl
             first
               | exact this.1
               | (have hne := TShape.follow_cons_ne_nil hf'
                  rw [TShape.leafOf_ne_nil _ hne]
                  rw [TShape.leafOf_ne_nil _ hne] at this
                  exact this.2))

/-! ## Directedness at one approximant -/

/-- Directedness of one approximant, against every approximant at every later stage and every
larger well-formed valuation. -/
def SoundDirAt (Δ Γ : List VExpr) (t : VExpr) (σ : Subst) (ρ : Valuation) (m : TShape) : Prop :=
  ∀ ⦃Θ τ ρ' m₂⦄, ⊢ Θ → SubstEq Θ τ τ Δ → (ρ.subst τ).LE Θ Γ ρ' → ρ'.WF Θ Γ →
    Interp Θ Γ t (σ.comp τ) ρ' m₂ →
    ∃ s, TShape.WF Θ s ∧ Interp Θ Γ t (σ.comp τ) ρ' s ∧ (m.subst τ).LE Θ s ∧ m₂.LE Θ s

theorem SoundDirAt.join {Δ Γ : List VExpr} {t σ ρ m} (h : SoundDirAt Δ Γ t σ ρ m)
    {Θ τ ρ' m₂} (hΘ : ⊢ Θ) (Wτ : SubstEq Θ τ τ Δ) (hρ : (ρ.subst τ).LE Θ Γ ρ') (hwρ : ρ'.WF Θ Γ)
    (h₂ : Interp Θ Γ t (σ.comp τ) ρ' m₂) :
    TShape.Compat Θ (m.subst τ) m₂ ∧ Interp Θ Γ t (σ.comp τ) ρ' ((m.subst τ).join m₂) :=
  have ⟨_, hws, hs, hle₁, hle₂⟩ := h hΘ Wτ hρ hwρ h₂
  ⟨.of_common_upper hΘ hws hle₁ hle₂, hs.mono hΘ (TShape.join_le hΘ hle₁ hle₂)⟩

theorem Valuation.LE.subst {Δ Θ Γ : List VExpr} {τ : Subst} (hΘ : ⊢ Θ) (W : SubstEq Θ τ τ Δ)
    {ρ₁ ρ₂ : Valuation} (h : ρ₁.LE Δ Γ ρ₂) : (ρ₁.subst τ).LE Θ Γ (ρ₂.subst τ) :=
  fun {_ _} hlk => (h hlk).subst hΘ W

theorem Valuation.subst_subst {ρ : Valuation} {τ υ : Subst} :
    (ρ.subst τ).subst υ = ρ.subst (τ.comp υ) := by
  funext i; exact TShape.subst_subst'

@[simp] theorem Valuation.subst_id {ρ : Valuation} : ρ.subst .id = ρ := by
  funext i; exact TShape.subst_id'

theorem dirAt_bot {Δ Γ : List VExpr} {t σ ρ n} : SoundDirAt Δ Γ t σ ρ (Shape.T (n := n) .bot) :=
  fun _ _ _ _ _ _ _ _ h₂ => ⟨_, h₂.wf, h₂, TShape.bot_le' (by simp [TShape.subst]), .refl h₂.wf⟩

theorem dirAt_bvar {Δ Γ : List VExpr} {i A σ ρ m} (hlk : Lookup Γ i A) (hle : m.LE Δ (ρ i)) :
    SoundDirAt Δ Γ (.bvar i) σ ρ m := by
  intro Θ τ ρ' m₂ hΘ Wτ hρ hwρ' h₂
  refine ⟨ρ' i, hwρ' hlk, .bvar hlk (.refl (hwρ' hlk)),
    (hle.subst hΘ Wτ).trans hΘ (hρ hlk), ?_⟩
  cases h₂ with | bot => exact TShape.bot_le' rfl | bvar _ h => exact h

theorem dirAt_sort {Δ Γ : List VExpr} {r σ ρ m} (hle : m.LE Δ (.sort (Univ.mk r))) :
    SoundDirAt Δ Γ (.sort r) σ ρ m := by
  intro Θ τ ρ' m₂ hΘ Wτ _ _ h₂
  have hs : (TShape.sort (Univ.mk r)).WF Θ := trivial
  refine ⟨_, hs, .sort (.refl hs), by simpa [TShape.sort, TShape.subst] using hle.subst hΘ Wτ,
    h₂.le_sort⟩

theorem dirAt_const {Δ Γ : List VExpr} {c : Name} {b : VExpr} {ls : List VLevel} {σ₀ ρ₀ σ ρ m}
    {ci : VConstant} {m' a : TShape}
    (hδ : LModel.δ c = some b) (hi : LModel.env.inducts c = none)
    (hb : Interp Δ [] (b.instL ls) σ₀ ρ₀ m') (hc : LModel.env.constants c = some ci)
    (ha : Interp Δ [] (ci.type.instL ls) σ₀ ρ₀ a) (hat : a.HasType Δ .type)
    (hs : a.Slot Δ (ci.type.instL ls) (.const c ls) m') (hle : m.LE Δ m')
    {T : VExpr} (hbt : [] ⊢ b.instL ls : T) {u : VLevel} (hTt : [] ⊢ ci.type.instL ls : .sort u)
    (ihb : SoundDirAt Δ [] (b.instL ls) σ₀ ρ₀ m')
    (iha : SoundDirAt Δ [] (ci.type.instL ls) σ₀ ρ₀ a) : SoundDirAt Δ Γ (.const c ls) σ ρ m := by
  intro Θ τ ρ' m₂ hΘ Wτ hρ hwρ' h₂
  have hb₁ := hb.subst hΘ Wτ
  have ha₁ := ha.subst hΘ Wτ
  have hat₁ : (a.subst τ).HasType Θ .type := hat.subst hΘ Wτ
  have hs₁ := hs.subst hΘ Wτ
  rw [LModel.constType_subst hc] at hs₁
  have H₁ : Interp Θ Γ (.const c ls) (σ.comp τ) ρ' (m.subst τ) :=
    .const hδ hi hb₁ hc ha₁ hat₁ hs₁ (hle.subst hΘ Wτ)
  cases h₂ with
  | bot => exact ⟨_, H₁.wf, H₁, .refl H₁.wf, TShape.bot_le' rfl⟩
  | const hδ' _ hb₂ hc' ha₂ hat₂ hs₂ hle₂ =>
    cases hδ.symm.trans hδ'
    cases hc.symm.trans hc'
    -- the bodies' join, and the codes' join, which types it
    obtain ⟨hcb, hjb⟩ := ihb.join hΘ Wτ (ρ' := ρ₀.subst τ) (fun {_ _} h => nomatch h)
      (fun {_ _} h => nomatch h) (hb₂.nil_stage hΘ hbt)
    obtain ⟨hca, hja⟩ := iha.join hΘ Wτ (ρ' := ρ₀.subst τ) (fun {_ _} h => nomatch h)
      (fun {_ _} h => nomatch h) (ha₂.nil_stage hΘ hTt)
    have ⟨hla₁, hla₂⟩ := TShape.le_join hΘ ha₁.wf ha₂.wf hca
    have hatj := TShape.HasType.join hΘ hca (.of_isType hat₁) (.of_isType hat₂)
    have hnj := TShape.Named.join hΘ hcb (hs₁.1.mono_r hΘ hla₁ hatj) (hs₂.1.mono_r hΘ hla₂ hatj)
    have hwj := TShape.WF.join hΘ hca hs₁.2 hs₂.2
    have ⟨hl₁, hl₂⟩ := TShape.le_join hΘ hb₁.wf hb₂.wf hcb
    exact ⟨_, hjb.wf, .const hδ hi hjb hc hja hatj ⟨hnj, hwj⟩ (.refl hjb.wf),
      (hle.subst hΘ Wτ).trans hΘ hl₁, hle₂.trans hΘ hl₂⟩
  | indConst hT => cases hi.symm.trans hT.inducts
  | ctorConst _ hδ' => cases hδ.symm.trans hδ'
  | recConst _ hδ' => cases hδ.symm.trans hδ'
  | quotConst hq => exact (hq.not_δ quot_mem hδ).elim
  | mkConst hq => exact (hq.not_δ quotMk_mem hδ).elim
  | liftConst hq => exact (hq.not_δ quotLift_mem hδ).elim

theorem dirAt_ctorConst {Δ Γ : List VExpr} {cn : Name} {ls : List VLevel} {d t T c}
    {σ ρ m} {cs : TShape} {dom dcod : List Nat → TShape}
    (hc : CtorSpec cn d t T c) (hδ : LModel.δ cn = none) (hi : LModel.env.inducts cn = none)
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.uvars)
    (hcs : CurriedI (ctorOut cn ls d.params.length (Univ.mk (d.level.inst ls)).rel) Δ [] []
      (ctorArgTys d c ls) cs) (hw : cs.WF Δ)
    (hd : ∀ path pre e, cs.follow path = some (pre ++ [e]) →
      Interp Δ (teleCtx (ctorArgTys d c ls) pre.length) (teleEntry (ctorArgTys d c ls) pre.length)
        (pathStage pre) (pathVal pre) (dom path))
    (hs : ∀ path pre e, cs.follow path = some (pre ++ [e]) →
      (dom path).HasType Δ .type ∧
      (dom path).Slot Δ ((teleEntry (ctorArgTys d c ls) pre.length).subst (pathStage pre))
        e.tm e.inp)
    (hdc : ∀ path es, cs.follow path = some es → es.length = (ctorArgTys d c ls).length →
      Interp Δ (ctorArgTys d c ls).reverse (.appN (.const T.name ls) (ctorResArgs d c ls))
        (pathStage es) (pathVal es) (dcod path))
    (hsc : ∀ path es, cs.follow path = some es → es.length = (ctorArgTys d c ls).length →
      (dcod path).HasType Δ .type ∧
      (dcod path).Slot Δ ((VExpr.appN (.const T.name ls) (ctorResArgs d c ls)).subst (pathStage es))
        (.appN (.const cn ls) (es.map (·.tm))) (cs.leafOf es))
    (ihc0 : ctorArgTys d c ls = [] → SoundDirAt Δ (ctorArgTys d c ls).reverse
      (.appN (.const T.name ls) (ctorResArgs d c ls)) (pathStage []) (pathVal []) (dcod []))
    (hle : m.LE Δ cs) : SoundDirAt Δ Γ (.const cn ls) σ ρ m := by
  intro Θ τ ρ' m₂ hΘ Wτ _ _ h₂
  have hcs₁ : CurriedI (ctorOut cn ls d.params.length (Univ.mk (d.level.inst ls)).rel) Θ [] []
      (ctorArgTys d c ls) (cs.subst τ) := by
    simpa using CurriedI.subst (hc.curriedOut hls hlen _) hΘ Wτ hcs
  have hw₁ := hw.subst hΘ Wτ
  have hle₁ := hle.subst hΘ Wτ
  have hd₁ : ∀ path pre e, (cs.subst τ).follow path = some (pre ++ [e]) →
      Interp Θ (teleCtx (ctorArgTys d c ls) pre.length) (teleEntry (ctorArgTys d c ls) pre.length)
        (pathStage pre) (pathVal pre) ((dom path).subst τ) := by
    intro path pre e hf
    obtain ⟨pre₀, e₀, hf₀, rfl, rfl⟩ := TShape.follow_subst_inv hf
    have := (hd path pre₀ e₀ hf₀).subst hΘ Wτ
    rwa [List.length_map, pathStage_map, pathVal_map]
  have hs₁ : ∀ path pre e, (cs.subst τ).follow path = some (pre ++ [e]) →
      ((dom path).subst τ).HasType Θ .type ∧
      ((dom path).subst τ).Slot Θ ((teleEntry (ctorArgTys d c ls) pre.length).subst (pathStage pre))
        e.tm e.inp := by
    intro path pre e hf
    obtain ⟨pre₀, e₀, hf₀, rfl, rfl⟩ := TShape.follow_subst_inv hf
    obtain ⟨hty, hsl⟩ := hs path pre₀ e₀ hf₀
    refine ⟨hty.subst hΘ Wτ, ?_⟩
    have := hsl.subst hΘ Wτ
    rwa [subst_subst, ← pathStage_map, ← List.length_map (f := Entry.substT τ)] at this
  have hdc₁ : ∀ path es, (cs.subst τ).follow path = some es →
      es.length = (ctorArgTys d c ls).length →
      Interp Θ (ctorArgTys d c ls).reverse (.appN (.const T.name ls) (ctorResArgs d c ls))
        (pathStage es) (pathVal es) ((dcod path).subst τ) := by
    intro path es hf hl
    obtain ⟨es₀, hf₀, rfl⟩ := TShape.follow_subst_full hf
    rw [List.length_map] at hl
    have := (hdc path es₀ hf₀ hl).subst hΘ Wτ
    rwa [pathStage_map, pathVal_map]
  have hsc₁ : ∀ path es, (cs.subst τ).follow path = some es →
      es.length = (ctorArgTys d c ls).length →
      ((dcod path).subst τ).HasType Θ .type ∧
      ((dcod path).subst τ).Slot Θ ((VExpr.appN (.const T.name ls) (ctorResArgs d c ls)).subst
        (pathStage es)) (.appN (.const cn ls) (es.map (·.tm))) ((cs.subst τ).leafOf es) := by
    intro path es hf hl
    obtain ⟨es₀, hf₀, rfl⟩ := TShape.follow_subst_full hf
    rw [List.length_map] at hl
    obtain ⟨hty, hsl⟩ := hsc path es₀ hf₀ hl
    refine ⟨hty.subst hΘ Wτ, ?_⟩
    have := hsl.subst hΘ Wτ
    rw [subst_subst, ← pathStage_map, ← TShape.leafOf_subst, subst_appN] at this
    simpa [List.map_map, Function.comp_def, Entry.substT, VExpr.subst, subst_appN] using this
  have hI₁ := Interp.ctorConst (Γ := Γ) (σ := σ.comp τ) (ρ := ρ') hc hδ hi hls hlen hcs₁ hw₁
    hd₁ hs₁ hdc₁ hsc₁ (.refl hw₁)
  cases h₂ with
  | bot => exact ⟨_, hw₁, hI₁, hle₁, TShape.bot_le' rfl⟩
  | const hδ' => cases hδ.symm.trans hδ'
  | indConst hT => cases hi.symm.trans hT.inducts
  | ctorConst hc₂ _ _ _ _ hcs₂ hw₂ hd₂ hs₂ hdc₂ hsc₂ hle₂ =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hc.unique hc₂
    obtain ⟨_, hwj, hIj, hl₁, hl₂⟩ := ctorConst_join hΘ hc hδ hi hls hlen hcs₁ hw₁ hd₁ hs₁
      hdc₁ hsc₁ hcs₂ hw₂ hd₂ hs₂ hdc₂ hsc₂ (Γ := Γ) (σ := σ.comp τ) (ρ := ρ') (by
      -- a constructor with no arguments: the two codes at its one path join, by directedness
      match hn : ctorArgTys d c ls with
      | _ :: _ => exact ⟨.bot, fun h => nomatch h⟩
      | [] =>
      have hl0 : ([] : List (Entry TShape)).length = (ctorArgTys d c ls).length := by simp [hn]
      obtain ⟨u, hres⟩ := hc.1.resTy hls hlen
      rw [ctorTele, hn] at hres
      have I₂ := hdc₂ [] [] rfl hl0
      rw [hn] at I₂
      have ih := ihc0 hn
      rw [hn] at ih
      obtain ⟨hca, hja⟩ := ih.join hΘ Wτ (ρ' := (pathVal []).subst τ) (fun {_ _} h => nomatch h)
        (fun {_ _} h => nomatch h) (I₂.nil_stage hΘ hres)
      have I₁ := hdc₁ [] [] rfl hl0
      obtain ⟨hT₁, hS₁⟩ := hsc₁ [] [] rfl hl0
      obtain ⟨hT₂, hS₂⟩ := hsc₂ [] [] rfl hl0
      have O := hc.curriedOut hls hlen (Univ.mk (d.level.inst ls)).rel
      have hTs : ⊢ (ctorArgTys d c ls).reverse := hc.tele' hls
      have hcc := CurriedI.compat O (hc.curriedOut_compat hls hlen _) hTs (Q := []) rfl hΘ
        ArgsEq.nil .nil (by simp) (by simp) hw₁ hw₂ hcs₁ hcs₂
      have ⟨hla₁, hla₂⟩ := TShape.le_join hΘ I₁.wf I₂.wf hca
      have hatj := TShape.HasType.join hΘ hca (.of_isType hT₁) (.of_isType hT₂)
      refine ⟨_, fun _ => ⟨hja.nil_stage hΘ hres, hatj, ?_, TShape.WF.join hΘ hca hS₁.2 hS₂.2⟩⟩
      exact TShape.Named.join hΘ hcc (hS₁.1.mono_r hΘ hla₁ hatj) (hS₂.1.mono_r hΘ hla₂ hatj))
    exact ⟨_, hwj, hIj, hle₁.trans hΘ hl₁, hle₂.trans hΘ hl₂⟩
  | recConst hr => exact absurd hc.1 hr.notCtor
  | quotConst hq => exact (hq.not_ctor quot_mem hc).elim
  | mkConst hq => exact (hq.not_ctor quotMk_mem hc).elim
  | liftConst hq => exact (hq.not_ctor quotLift_mem hc).elim

theorem dirAt_app {Δ Γ : List VExpr} {F a : VExpr} {σ ρ m}
    {n} {g : ShapeFun n} {x y : TShape} {A : VExpr}
    (hF : Interp Δ Γ F σ ρ (Shape.T (n := n+1) (ShapeS.lam A g)))
    (ha : Interp Δ Γ a σ ρ x) (hev : TEvaluates Δ g A (a.subst σ) x y) (hle : m.LE Δ y)
    (hst : Stable Δ Γ σ a A)
    (ihF : SoundDirAt Δ Γ F σ ρ (Shape.T (n := n+1) (ShapeS.lam A g)))
    (iha : SoundDirAt Δ Γ a σ ρ x) : SoundDirAt Δ Γ (.app F a) σ ρ m := by
  intro Θ τ ρ' m₂ hΘ Wτ hρ hwρ' h₂
  have H₁ : Interp Θ Γ (.app F a) (σ.comp τ) ρ' (m.subst τ) :=
    ((Interp.app hF ha hev hle hst).subst hΘ Wτ).mono_val hΘ hρ
  cases h₂ with
  | bot => exact ⟨_, H₁.wf, H₁, .refl H₁.wf, TShape.bot_le' rfl⟩
  | app hF₂ ha₂ hev₂ hle₂ hst₂ =>
  obtain ⟨z, hwz, hz, hz₁, hz₂⟩ := ihF hΘ Wτ hρ hwρ' hF₂
  obtain ⟨k, A', g', rfl⟩ := hz₂.lam_ub
  obtain ⟨xx, hwx, hx, hx₁, hx₂⟩ := iha hΘ Wτ hρ hwρ' ha₂
  have hwg := hwz.2.2.1.forget
  have hout : ∀ e ∈ g', e.out.T.WF Θ := fun e he => (hwg.1 e he).2.2.2
  have hmove {n'} {A₀ : VExpr} {g₀ : ShapeFun n'} {x' y' : TShape}
      (hz' : TShape.LE Θ (Shape.T (n := n'+1) (ShapeS.lam A₀ g₀))
        (Shape.T (n := k+1) (ShapeS.lam A' g')))
      (hx' : x'.LE Θ xx) (hev : TEvaluates Θ g₀ A₀ (a.subst (σ.comp τ)) x' y') :
      TEvaluates Θ g' A' (a.subst (σ.comp τ)) xx y' :=
    ((hev.trans hΘ (hz'.lam_decomp hΘ hwz (.refl hwg))).retype hz'.lam_dom).mono_inp hΘ hx'
  have hev₁ := hev.subst hΘ Wτ
  rw [subst_subst] at hev₁
  have hev₁' := hmove hz₁ hx₁ hev₁
  have hev₂' := hmove hz₂ hx₂ hev₂
  have hc := hev₁'.compat hΘ hwg.2 hwx hev₂'
  have hwy₁ := hev₁'.wf hΘ hout
  have hwy₂ := hev₂'.wf hΘ hout
  have hwy := hwy₁.join hΘ hc hwy₂
  have ⟨hly₁, hly₂⟩ := TShape.le_join hΘ hwy₁ hwy₂ hc
  refine ⟨_, hwy, ?_, (hle.subst hΘ Wτ).trans hΘ hly₁, hle₂.trans hΘ hly₂⟩
  exact .app hz hx (.join hc hev₁' hev₂') (.refl hwy) (hst₂.retype hz₂.lam_dom)

theorem dirAt_proj {Δ Γ : List VExpr} {s : Name} {k : Nat} {e : VExpr} {σ ρ m} {x y : TShape}
    (hx : Interp Δ Γ e σ ρ x) (hy : x.fields[k]? = some y)
    (hc : ∀ cn ls ps d t T c, x.ctorHead = some (cn, ls, ps) → CtorSpec cn d t T c →
      ∀ j ≤ k, d.ProjAllowed c ls j) (hle : m.LE Δ y)
    (ihx : SoundDirAt Δ Γ e σ ρ x) : SoundDirAt Δ Γ (.proj s k e) σ ρ m := by
  intro Θ τ ρ' m₂ hΘ Wτ hρ hwρ' h₂
  have H₁ : Interp Θ Γ (.proj s k e) (σ.comp τ) ρ' (m.subst τ) :=
    ((Interp.proj hx hy hc hle).subst hΘ Wτ).mono_val hΘ hρ
  cases h₂ with
  | bot => exact ⟨_, H₁.wf, H₁, .refl H₁.wf, TShape.bot_le' rfl⟩
  | proj hx₂ hy₂ hc₂ hle₂ =>
  obtain ⟨z, hwz, hz, hz₁, hz₂⟩ := ihx hΘ Wτ hρ hwρ' hx₂
  have hy₁ : (x.subst τ).fields[k]? = some (y.subst τ) := by
    rw [TShape.fields_subst, List.getElem?_map, hy]; rfl
  obtain ⟨w, hw, hl₁⟩ := hz₁.field hΘ hy₁
  obtain ⟨w', hw', hl₂⟩ := hz₂.field hΘ hy₂
  cases hw.symm.trans hw'
  have hww : w.WF Θ := (TShape.fields_wf hwz w (List.mem_of_getElem? hw)).1
  exact ⟨w, hww, .proj hz hw (TShape.projOK_le hΘ hy₂ hz₂ hc₂) (.refl hww),
    (hle.subst hΘ Wτ).trans hΘ hl₁, hle₂.trans hΘ hl₂⟩

/-- The λ case. The upper bound of two λ-shapes has one label and the graphs appended; the cross
pairs move the second body to the first's stage along the label equation, and are bounded by the
first body's directedness at the composite stage. -/
theorem dirAt_lam {Δ Γ : List VExpr} (hΓ : ⊢ Γ) {A b B : VExpr} {u : VLevel}
    (hAty : Γ ⊢ A : .sort u) (hb : A :: Γ ⊢ b : B) {σ ρ m} (W : SubstEq Δ σ σ Γ)
    {n} {g : ShapeFun n} {d : TShape}
    (hA₁ : Interp Δ Γ A σ ρ d) (hd₁ : d.HasType Δ .type)
    (hwf₁ : Shape.WF Δ (Shape.lam (A.subst σ) g))
    (hNV₁ : ∀ e ∈ g, d.Named Δ e.inp.T e.tm)
    (hbody₁ : ∀ e ∈ g, Interp Δ (A :: Γ) b (σ.cons e.tm) (ρ.push e.inp.T) e.out.T)
    (hle₁ : m.LE Δ (Shape.T (n := n+1) (ShapeS.lam (A.subst σ) g)))
    (ihA : SoundDirAt Δ Γ A σ ρ d)
    (ihb : ∀ e ∈ g, SoundDirAt Δ (A :: Γ) b (σ.cons e.tm) (ρ.push e.inp.T) e.out.T) :
    SoundDirAt Δ Γ (.lam A b) σ ρ m := by
  intro Θ τ ρ' m₂ hΘ Wτ hρ hwρ' h₂
  have H₁ : Interp Θ Γ (.lam A b) (σ.comp τ) ρ' (m.subst τ) :=
    ((Interp.lam hA₁ hd₁ hwf₁ hNV₁ hbody₁ hle₁ ⟨u, hAty⟩).subst hΘ Wτ).mono_val hΘ hρ
  cases h₂ with
  | bot => exact ⟨_, H₁.wf, H₁, .refl H₁.wf, TShape.bot_le' rfl⟩
  | @lam _ _ _ _ n₂ g₂ d₂ _ _ hA₂ hd₂ hwf₂ hNV₂ hbody₂ hle₂ =>
  have hΓA : ⊢ (A :: Γ) := ⟨hΓ, _, hAty⟩
  have Wc : SubstEq Θ (σ.comp τ) (σ.comp τ) Γ := Wτ.comp hΘ W
  -- the first side, at the later stage
  have hwf₁' : Shape.WF Θ (Shape.lam (A.subst (σ.comp τ)) (ShapeFun.subst (Shape.subst · τ) τ g)) := by
    have := hwf₁.subst hΘ Wτ; rwa [Shape.subst, subst_subst] at this
  have hle₁' : (m.subst τ).LE Θ (Shape.T (n := n+1)
      (ShapeS.lam (A.subst (σ.comp τ)) (ShapeFun.subst (Shape.subst · τ) τ g))) := by
    have := hle₁.subst hΘ Wτ
    simp only [TShape.subst_T, TShape.subst, Shape.subst, subst_subst] at this
    exact this
  have hA₁' : Interp Θ Γ A (σ.comp τ) ρ' (d.subst τ) := (hA₁.subst hΘ Wτ).mono_val hΘ hρ
  have hd₁' : (d.subst τ).HasType Θ .type := hd₁.subst hΘ Wτ
  generalize hg₁ : ShapeFun.subst (Shape.subst · τ) τ g = g₁ at hwf₁' hle₁'
  have hmem {e} (he : e ∈ g₁) : ∃ a ∈ g, e = ⟨a.tm.subst τ, a.inp.subst τ, a.out.subst τ⟩ := by
    subst hg₁; exact ShapeFun.mem_subst.1 he
  have hNV₁' : ∀ e ∈ g₁, (d.subst τ).Named Θ e.inp.T e.tm := by
    intro e he; obtain ⟨a, ha, rfl⟩ := hmem he; exact (hNV₁ a ha).subst hΘ Wτ
  have hbody₁' : ∀ e ∈ g₁,
      Interp Θ (A :: Γ) b ((σ.comp τ).cons e.tm) (ρ'.push e.inp.T) e.out.T := by
    intro e he; obtain ⟨a, ha, rfl⟩ := hmem he
    have := (hbody₁ a ha).subst hΘ Wτ
    rw [Subst.cons_comp, Valuation.subst_push, TShape.subst_T] at this
    exact this.mono_val hΘ (Valuation.LE.push.2 ⟨hρ, .refl ((hwf₁.2.2.1.1 a ha).2.2.1.subst hΘ Wτ)⟩)
  have k₁ : n ≤ max n n₂ := Nat.le_max_left ..
  have k₂ : n₂ ≤ max n n₂ := Nat.le_max_right ..
  -- the joined domain shape, from `A`'s own directedness
  have ⟨hcd, hdj⟩ := ihA.join hΘ Wτ hρ hwρ' hA₂
  have hdjty : ((d.subst τ).join d₂).HasType Θ .type := hd₁'.join_sort' hΘ rfl hd₂ hcd
  have ⟨hled₁, hled₂⟩ := TShape.le_join hΘ hA₁'.wf hA₂.wf hcd
  have hdomj₁ e (he : e ∈ g₁) : ((d.subst τ).join d₂).Named Θ e.inp.T e.tm :=
    (hNV₁' e he).mono_r hΘ hled₁ hdjty
  have hdomj₂ e (he : e ∈ g₂) : ((d.subst τ).join d₂).Named Θ e.inp.T e.tm :=
    (hNV₂ e he).mono_r hΘ hled₂ hdjty
  -- **the cross pairs**
  have hcross : ShapeFun.Compat Shape.Compat Θ (A.subst (σ.comp τ))
      (ShapeFun.lift (.lift (max n n₂)) g₁) (ShapeFun.lift (.lift (max n n₂)) g₂) := by
    intro e he e' he' Θ' τ' hΘ' Wτ' hlab hin
    obtain ⟨e₁, he₁, rfl⟩ := ShapeFun.mem_lift.1 he
    obtain ⟨c, hc, rfl⟩ := ShapeFun.mem_lift.1 he'
    obtain ⟨a, ha, rfl⟩ := hmem he₁
    have hwa := hwf₁.2.2.1.1 a ha
    have hwc := hwf₂.2.2.1.1 c hc
    have Wττ : SubstEq Θ' (τ.comp τ') (τ.comp τ') Δ := Wτ'.comp hΘ' Wτ
    have Wc' : SubstEq Θ' ((σ.comp τ).comp τ') ((σ.comp τ).comp τ') Γ := Wτ'.comp hΘ' Wc
    have hwρτ : (ρ'.subst τ').WF Θ' Γ := hwρ'.subst hΘ' Wτ'
    simp only [← Shape.lift_subst, Shape.subst_subst] at hin ⊢
    have hwa' : Shape.WF Θ' (a.inp.subst (τ.comp τ')) := hwa.2.2.1.subst hΘ' Wττ
    have hwx₁ : TShape.WF Θ' (Shape.T ((a.inp.subst (τ.comp τ')).lift (max n n₂))) :=
      (Shape.lift_wf k₁).2 hwa'
    have hwx₂ : TShape.WF Θ' (Shape.T ((c.inp.subst τ').lift (max n n₂))) :=
      (Shape.lift_wf k₂).2 (hwc.2.2.1.subst hΘ' Wτ')
    have hcx : TShape.Compat Θ' (Shape.T ((a.inp.subst (τ.comp τ')).lift (max n n₂)))
        ((c.inp.subst τ').lift (max n n₂)).T := TShape.Compat.T.2 hin
    have hwxj := hwx₁.join hΘ' hcx hwx₂
    have ⟨hjx₁, hjx₂⟩ := TShape.le_join hΘ' hwx₁ hwx₂ hcx
    -- the label equation, which puts the second body at the first's stage
    have heq : Θ' ⊢ c.tm.subst τ' ≡ (a.tm.subst τ).subst τ' : (A.subst (σ.comp τ)).subst τ' :=
      hlab.2.symm
    rw [subst_subst, subst_subst] at heq
    have Wcons : SubstEq Θ' (((σ.comp τ).comp τ').cons (c.tm.subst τ'))
        (((σ.comp τ).comp τ').cons (a.tm.subst (τ.comp τ'))) (A :: Γ) := .cons Wc' hAty heq
    have hb₂0 := (hbody₂ c hc).subst hΘ' Wτ'
    rw [Subst.cons_comp, Valuation.subst_push] at hb₂0
    have hb₂ := hb.stage hΓA hΘ' Wcons hb₂0
    have hB₂ := hb₂.mono_val hΘ' (Valuation.LE.push.2 ⟨.refl hwρτ,
      (TShape.LE.le_lift hΘ' (m := (c.inp.subst τ').T) k₂ (hwc.2.2.1.subst hΘ' Wτ')).trans hΘ'
        hjx₂⟩)
    rw [Subst.comp_assoc] at hB₂
    have hρ'' : ((ρ.push a.inp.T).subst (τ.comp τ')).LE Θ' (A :: Γ)
        ((ρ'.subst τ').push (((Shape.T ((a.inp.subst (τ.comp τ')).lift (max n n₂)))).join
          (Shape.T ((c.inp.subst τ').lift (max n n₂))))) := by
      rw [Valuation.subst_push]
      refine Valuation.LE.push.2 ⟨?_, ?_⟩
      · rw [← Valuation.subst_subst]; exact Valuation.LE.subst hΘ' Wτ' hρ
      · exact (TShape.LE.le_lift hΘ' (m := (a.inp.subst (τ.comp τ')).T) k₁ hwa').trans hΘ' hjx₁
    obtain ⟨s, hws, _, hs₁, hs₂⟩ := ihb a ha hΘ' Wττ hρ'' (hwρτ.push hwxj)
      (by rw [Subst.cons_comp]; exact hB₂)
    exact (TShape.Compat.def k₁ k₂).1 (.of_common_upper hΘ' hws hs₁ hs₂)
  -- the two λ-shapes are compatible, so their join is well formed
  have hcS : Shape.Compat (n := max n n₂ + 1) Θ
      (.lam (A.subst (σ.comp τ)) (ShapeFun.lift (.lift (max n n₂)) g₁))
      (.lam (A.subst (σ.comp τ)) (ShapeFun.lift (.lift (max n n₂)) g₂)) :=
    ⟨hwf₁'.dom, hcross⟩
  have hwS₁ : (Shape.lift (n := n+1) (max n n₂ + 1) (.lam (A.subst (σ.comp τ)) g₁)).WF Θ :=
    (Shape.lift_wf (Nat.succ_le_succ k₁)).2 hwf₁'
  have hwS₂ : (Shape.lift (n := n₂+1) (max n n₂ + 1) (.lam (A.subst (σ.comp τ)) g₂)).WF Θ :=
    (Shape.lift_wf (Nat.succ_le_succ k₂)).2 hwf₂
  have hwSJ : Shape.WF (n := max n n₂ + 1) Θ
      (.lam (A.subst (σ.comp τ)) (ShapeFun.lift (Shape.lift (max n n₂)) g₁ ++
        ShapeFun.lift (Shape.lift (max n n₂)) g₂)) :=
    hwS₁.join hΘ hcS hwS₂
  refine ⟨_, TShape.WF.T.2 hwSJ, ?_, hle₁'.trans hΘ ?_, hle₂.trans hΘ ?_⟩
  refine .lam hdj hdjty hwSJ ?_ ?_ (.refl hwSJ) ⟨u, hAty⟩
  · intro e he
    match List.mem_append.1 he with
    | .inl he =>
      obtain ⟨a, ha, rfl⟩ := ShapeFun.mem_lift.1 he
      exact (hdomj₁ a ha).lift_subject hΘ (by omega)
    | .inr he =>
      obtain ⟨a, ha, rfl⟩ := ShapeFun.mem_lift.1 he
      exact (hdomj₂ a ha).lift_subject hΘ (by omega)
  · intro e he
    match List.mem_append.1 he with
    | .inl he =>
      obtain ⟨a, ha, rfl⟩ := ShapeFun.mem_lift.1 he
      refine Interp.lift hΘ k₁ ((hbody₁' a ha).mono_val hΘ (Valuation.LE.push.2 ⟨.refl hwρ', ?_⟩))
      exact TShape.LE.le_lift hΘ (m := a.inp.T) k₁ (hwf₁'.2.2.1.1 a ha).2.2.1
    | .inr he =>
      obtain ⟨a, ha, rfl⟩ := ShapeFun.mem_lift.1 he
      refine Interp.lift hΘ k₂ ((hbody₂ a ha).mono_val hΘ (Valuation.LE.push.2 ⟨.refl hwρ', ?_⟩))
      exact TShape.LE.le_lift hΘ (m := a.inp.T) k₂ (hwf₂.2.2.1.1 a ha).2.2.1
  · refine (TShape.LE.def hΘ (Nat.succ_le_succ k₁) (Nat.le_refl _)).2 ?_
    rw [Shape.lift_self]; exact (Shape.le_join hΘ hwS₁ hwS₂ hcS).1
  · refine (TShape.LE.def hΘ (Nat.succ_le_succ k₂) (Nat.le_refl _)).2 ?_
    rw [Shape.lift_self]; exact (Shape.le_join hΘ hwS₁ hwS₂ hcS).2

/-- The Π case: intgrah's `BasisAction.pi_isDirected`, the cross pairs as in `dirAt_lam`. -/
theorem dirAt_forallE {Δ Γ : List VExpr} (hΓ : ⊢ Γ) {A B : VExpr} {u v : VLevel}
    (hAty : Γ ⊢ A : .sort u) (hB : A :: Γ ⊢ B : .sort v) {σ ρ m} (W : SubstEq Δ σ σ Γ)
    {n} {g : ShapeFun n} {d : Shape n}
    (hA₁ : Interp Δ Γ A σ ρ (Shape.T d)) (hd₁ : TShape.HasType Δ (Shape.T d) .type)
    (hwf₁ : Shape.WF (n := n+1) Δ (.forallE (A.subst σ) (B.subst σ.lift) d g))
    (hNV₁ : ∀ e ∈ g, TShape.Named Δ d.T e.inp.T e.tm)
    (hbody₁ : ∀ e ∈ g, Interp Δ (A :: Γ) B (σ.cons e.tm) (ρ.push e.inp.T) e.out.T)
    (hle₁ : m.LE Δ (Shape.T (n := n+1) (.forallE (A.subst σ) (B.subst σ.lift) d g)))
    (ihA : SoundDirAt Δ Γ A σ ρ (Shape.T d))
    (ihB : ∀ e ∈ g, SoundDirAt Δ (A :: Γ) B (σ.cons e.tm) (ρ.push e.inp.T) e.out.T) :
    SoundDirAt Δ Γ (.forallE A B) σ ρ m := by
  intro Θ τ ρ' m₂ hΘ Wτ hρ hwρ' h₂
  have H₁ : Interp Θ Γ (.forallE A B) (σ.comp τ) ρ' (m.subst τ) :=
    ((Interp.forallE hA₁ hd₁ hwf₁ hNV₁ hbody₁ hle₁ ⟨u, hAty⟩ ⟨v, hB⟩).subst hΘ Wτ).mono_val hΘ hρ
  cases h₂ with
  | bot => exact ⟨_, H₁.wf, H₁, .refl H₁.wf, TShape.bot_le' rfl⟩
  | @forallE _ _ _ _ n₂ g₂ d₂ _ _ hA₂ hd₂ hwf₂ hNV₂ hbody₂ hle₂ =>
  have hΓA : ⊢ (A :: Γ) := ⟨hΓ, _, hAty⟩
  have Wc : SubstEq Θ (σ.comp τ) (σ.comp τ) Γ := Wτ.comp hΘ W
  have hwf₁' : Shape.WF (n := n+1) Θ (.forallE (A.subst (σ.comp τ)) (B.subst (σ.comp τ).lift)
      (d.subst τ) (ShapeFun.subst (Shape.subst · τ) τ g)) := by
    have := hwf₁.subst hΘ Wτ
    simp only [Shape.subst, subst_subst, ← Subst.comp_lift] at this
    exact this
  have hle₁' : (m.subst τ).LE Θ (Shape.T (n := n+1) (.forallE (A.subst (σ.comp τ))
      (B.subst (σ.comp τ).lift) (d.subst τ) (ShapeFun.subst (Shape.subst · τ) τ g))) := by
    have := hle₁.subst hΘ Wτ
    simp only [TShape.subst_T, TShape.subst, Shape.subst, subst_subst, ← Subst.comp_lift] at this
    exact this
  have hA₁' : Interp Θ Γ A (σ.comp τ) ρ' (Shape.T (d.subst τ)) := (hA₁.subst hΘ Wτ).mono_val hΘ hρ
  have hd₁' : TShape.HasType Θ (Shape.T (d.subst τ)) .type := hd₁.subst hΘ Wτ
  generalize hg₁ : ShapeFun.subst (Shape.subst · τ) τ g = g₁ at hwf₁' hle₁'
  have hmem {e} (he : e ∈ g₁) : ∃ a ∈ g, e = ⟨a.tm.subst τ, a.inp.subst τ, a.out.subst τ⟩ := by
    subst hg₁; exact ShapeFun.mem_subst.1 he
  have hNV₁' : ∀ e ∈ g₁, TShape.Named Θ (d.subst τ).T e.inp.T e.tm := by
    intro e he; obtain ⟨a, ha, rfl⟩ := hmem he; exact (hNV₁ a ha).subst hΘ Wτ
  have hbody₁' : ∀ e ∈ g₁,
      Interp Θ (A :: Γ) B ((σ.comp τ).cons e.tm) (ρ'.push e.inp.T) e.out.T := by
    intro e he; obtain ⟨a, ha, rfl⟩ := hmem he
    have := (hbody₁ a ha).subst hΘ Wτ
    rw [Subst.cons_comp, Valuation.subst_push, TShape.subst_T] at this
    exact this.mono_val hΘ
      (Valuation.LE.push.2 ⟨hρ, .refl ((hwf₁.2.2.2.1.1 a ha).2.2.1.subst hΘ Wτ)⟩)
  have k₁ : n ≤ max n n₂ := Nat.le_max_left ..
  have k₂ : n₂ ≤ max n n₂ := Nat.le_max_right ..
  -- the joined domain, from `A`'s own directedness
  have ⟨hcd, hdj⟩ := ihA.join hΘ Wτ hρ hwρ' hA₂
  have hcd' : ((d.subst τ).lift (max n n₂)).Compat Θ (d₂.lift (max n n₂)) :=
    (TShape.Compat.def k₁ k₂).1 hcd
  have hwd₁ : (d.subst τ).WF Θ := hwf₁'.2.2.1.forget
  have hwd₂ : d₂.WF Θ := hwf₂.2.2.1.forget
  have hwl₁ := (Shape.lift_wf k₁).2 hwd₁
  have hwl₂ := (Shape.lift_wf k₂).2 hwd₂
  have hwdj : (((d.subst τ).lift (max n n₂)).join (d₂.lift (max n n₂))).WF Θ :=
    hwl₁.join hΘ hcd' hwl₂
  have hdj' : Interp Θ Γ A (σ.comp τ) ρ'
      (((d.subst τ).lift (max n n₂)).join (d₂.lift (max n n₂))).T := hdj
  have hdjty : TShape.HasType Θ
      (((d.subst τ).lift (max n n₂)).join (d₂.lift (max n n₂))).T .type :=
    (hd₁'.lift_subject hΘ k₁).join_sort hΘ rfl (hd₂.lift_subject hΘ k₂) hcd'
  have hled₁ : TShape.LE Θ (Shape.T (d.subst τ))
      (((d.subst τ).lift (max n n₂)).join (d₂.lift (max n n₂))).T :=
    (TShape.LE.def hΘ k₁ (Nat.le_refl _)).2 <| by
      rw [Shape.lift_self]; exact (Shape.le_join hΘ hwl₁ hwl₂ hcd').1
  have hled₂ : TShape.LE Θ (Shape.T d₂)
      (((d.subst τ).lift (max n n₂)).join (d₂.lift (max n n₂))).T :=
    (TShape.LE.def hΘ k₂ (Nat.le_refl _)).2 <| by
      rw [Shape.lift_self]; exact (Shape.le_join hΘ hwl₁ hwl₂ hcd').2
  have hdomj₁ e (he : e ∈ g₁) :
      TShape.Named Θ (Shape.T (((d.subst τ).lift (max n n₂)).join (d₂.lift (max n n₂))))
        e.inp.T e.tm :=
    (hNV₁' e he).mono_r hΘ hled₁ hdjty
  have hdomj₂ e (he : e ∈ g₂) :
      TShape.Named Θ (Shape.T (((d.subst τ).lift (max n n₂)).join (d₂.lift (max n n₂))))
        e.inp.T e.tm :=
    (hNV₂ e he).mono_r hΘ hled₂ hdjty
  -- **the cross pairs**
  have hcross : ShapeFun.Compat Shape.Compat Θ (A.subst (σ.comp τ))
      (ShapeFun.lift (Shape.lift (max n n₂)) g₁)
      (ShapeFun.lift (Shape.lift (max n n₂)) g₂) := by
    intro e he e' he' Θ' τ' hΘ' Wτ' hlab hin
    obtain ⟨e₁, he₁, rfl⟩ := ShapeFun.mem_lift.1 he
    obtain ⟨c, hc, rfl⟩ := ShapeFun.mem_lift.1 he'
    obtain ⟨a, ha, rfl⟩ := hmem he₁
    have hwa := hwf₁.2.2.2.1.1 a ha
    have hwc := hwf₂.2.2.2.1.1 c hc
    have Wττ : SubstEq Θ' (τ.comp τ') (τ.comp τ') Δ := Wτ'.comp hΘ' Wτ
    have Wc' : SubstEq Θ' ((σ.comp τ).comp τ') ((σ.comp τ).comp τ') Γ := Wτ'.comp hΘ' Wc
    have hwρτ : (ρ'.subst τ').WF Θ' Γ := hwρ'.subst hΘ' Wτ'
    simp only [← Shape.lift_subst, Shape.subst_subst] at hin ⊢
    have hwa' : Shape.WF Θ' (a.inp.subst (τ.comp τ')) := hwa.2.2.1.subst hΘ' Wττ
    have hwx₁ : TShape.WF Θ' (Shape.T ((a.inp.subst (τ.comp τ')).lift (max n n₂))) :=
      (Shape.lift_wf k₁).2 hwa'
    have hwx₂ : TShape.WF Θ' (Shape.T ((c.inp.subst τ').lift (max n n₂))) :=
      (Shape.lift_wf k₂).2 (hwc.2.2.1.subst hΘ' Wτ')
    have hcx : TShape.Compat Θ' (Shape.T ((a.inp.subst (τ.comp τ')).lift (max n n₂)))
        ((c.inp.subst τ').lift (max n n₂)).T := TShape.Compat.T.2 hin
    have hwxj := hwx₁.join hΘ' hcx hwx₂
    have ⟨hjx₁, hjx₂⟩ := TShape.le_join hΘ' hwx₁ hwx₂ hcx
    have heq : Θ' ⊢ c.tm.subst τ' ≡ (a.tm.subst τ).subst τ' : (A.subst (σ.comp τ)).subst τ' :=
      hlab.2.symm
    rw [subst_subst, subst_subst] at heq
    have Wcons : SubstEq Θ' (((σ.comp τ).comp τ').cons (c.tm.subst τ'))
        (((σ.comp τ).comp τ').cons (a.tm.subst (τ.comp τ'))) (A :: Γ) := .cons Wc' hAty heq
    have hb₂0 := (hbody₂ c hc).subst hΘ' Wτ'
    rw [Subst.cons_comp, Valuation.subst_push] at hb₂0
    have hb₂ := hB.stage hΓA hΘ' Wcons hb₂0
    have hB₂ := hb₂.mono_val hΘ' (Valuation.LE.push.2 ⟨.refl hwρτ,
      (TShape.LE.le_lift hΘ' (m := (c.inp.subst τ').T) k₂ (hwc.2.2.1.subst hΘ' Wτ')).trans hΘ'
        hjx₂⟩)
    rw [Subst.comp_assoc] at hB₂
    have hρ'' : ((ρ.push a.inp.T).subst (τ.comp τ')).LE Θ' (A :: Γ)
        ((ρ'.subst τ').push (((Shape.T ((a.inp.subst (τ.comp τ')).lift (max n n₂)))).join
          (Shape.T ((c.inp.subst τ').lift (max n n₂))))) := by
      rw [Valuation.subst_push]
      refine Valuation.LE.push.2 ⟨?_, ?_⟩
      · rw [← Valuation.subst_subst]; exact Valuation.LE.subst hΘ' Wτ' hρ
      · exact (TShape.LE.le_lift hΘ' (m := (a.inp.subst (τ.comp τ')).T) k₁ hwa').trans hΘ' hjx₁
    obtain ⟨s, hws, _, hs₁, hs₂⟩ := ihB a ha hΘ' Wττ hρ'' (hwρτ.push hwxj)
      (by rw [Subst.cons_comp]; exact hB₂)
    exact (TShape.Compat.def k₁ k₂).1 (.of_common_upper hΘ' hws hs₁ hs₂)
  -- the two Π-shapes are compatible, so their join is well formed
  obtain ⟨_, hAσ⟩ := hwf₁'.1
  obtain ⟨_, hBσ⟩ := hwf₁'.2.1
  have hcS : Shape.Compat (n := max n n₂ + 1) Θ
      (.forallE (A.subst (σ.comp τ)) (B.subst (σ.comp τ).lift) ((d.subst τ).lift (max n n₂))
        (ShapeFun.lift (Shape.lift (max n n₂)) g₁))
      (.forallE (A.subst (σ.comp τ)) (B.subst (σ.comp τ).lift) (d₂.lift (max n n₂))
        (ShapeFun.lift (Shape.lift (max n n₂)) g₂)) :=
    ⟨.refl hAσ hBσ, hcd', hcross⟩
  have hwS₁ : Shape.WF Θ (Shape.lift (n := n+1) (max n n₂ + 1)
      (.forallE (A.subst (σ.comp τ)) (B.subst (σ.comp τ).lift) (d.subst τ) g₁)) :=
    (Shape.lift_wf (Nat.succ_le_succ k₁)).2 hwf₁'
  have hwS₂ : Shape.WF Θ (Shape.lift (n := n₂+1) (max n n₂ + 1)
      (.forallE (A.subst (σ.comp τ)) (B.subst (σ.comp τ).lift) d₂ g₂)) :=
    (Shape.lift_wf (Nat.succ_le_succ k₂)).2 hwf₂
  have hwSJ : Shape.WF (n := max n n₂ + 1) Θ
      (.forallE (A.subst (σ.comp τ)) (B.subst (σ.comp τ).lift)
        (((d.subst τ).lift (max n n₂)).join (d₂.lift (max n n₂)))
        (ShapeFun.lift (Shape.lift (max n n₂)) g₁ ++
          ShapeFun.lift (Shape.lift (max n n₂)) g₂)) :=
    hwS₁.join hΘ hcS hwS₂
  refine ⟨_, TShape.WF.T.2 hwSJ, ?_, hle₁'.trans hΘ ?_, hle₂.trans hΘ ?_⟩
  refine .forallE hdj' hdjty hwSJ ?_ ?_ (.refl hwSJ) ⟨u, hAty⟩ ⟨v, hB⟩
  · intro e he
    match List.mem_append.1 he with
    | .inl he =>
      obtain ⟨a, ha, rfl⟩ := ShapeFun.mem_lift.1 he
      exact (hdomj₁ a ha).lift_subject hΘ (by omega)
    | .inr he =>
      obtain ⟨a, ha, rfl⟩ := ShapeFun.mem_lift.1 he
      exact (hdomj₂ a ha).lift_subject hΘ (by omega)
  · intro e he
    match List.mem_append.1 he with
    | .inl he =>
      obtain ⟨a, ha, rfl⟩ := ShapeFun.mem_lift.1 he
      refine Interp.lift hΘ k₁ ((hbody₁' a ha).mono_val hΘ (Valuation.LE.push.2 ⟨.refl hwρ', ?_⟩))
      exact TShape.LE.le_lift hΘ (m := a.inp.T) k₁ (hwf₁'.2.2.2.1.1 a ha).2.2.1
    | .inr he =>
      obtain ⟨a, ha, rfl⟩ := ShapeFun.mem_lift.1 he
      refine Interp.lift hΘ k₂ ((hbody₂ a ha).mono_val hΘ (Valuation.LE.push.2 ⟨.refl hwρ', ?_⟩))
      exact TShape.LE.le_lift hΘ (m := a.inp.T) k₂ (hwf₂.2.2.2.1.1 a ha).2.2.1
  · refine (TShape.LE.def hΘ (Nat.succ_le_succ k₁) (Nat.le_refl _)).2 ?_
    rw [Shape.lift_self]; exact (Shape.le_join hΘ hwS₁ hwS₂ hcS).1
  · refine (TShape.LE.def hΘ (Nat.succ_le_succ k₂) (Nat.le_refl _)).2 ?_
    rw [Shape.lift_self]; exact (Shape.le_join hΘ hwS₁ hwS₂ hcS).2

/-! ## The recursor case -/

theorem zipJoin_bounds {Θ : List VExpr} (hΘ : ⊢ Θ) : ∀ {V₁ V₂ : List TShape},
    List.Forall₂ (TShape.Compat Θ) V₁ V₂ → (∀ x ∈ V₁, x.WF Θ) → (∀ x ∈ V₂, x.WF Θ) →
    List.Forall₂ (TShape.LE Θ) V₁ (List.zipWith TShape.join V₁ V₂) ∧
    List.Forall₂ (TShape.LE Θ) V₂ (List.zipWith TShape.join V₁ V₂) ∧
    ∀ x ∈ List.zipWith TShape.join V₁ V₂, x.WF Θ
  | _, _, .nil, _, _ => ⟨.nil, .nil, by simp⟩
  | _, _, .cons hc t, hw₁, hw₂ => by
    have hwa := hw₁ _ (.head _)
    have hwb := hw₂ _ (.head _)
    obtain ⟨h1, h2, h3⟩ := zipJoin_bounds hΘ t (fun x hx => hw₁ x (.tail _ hx))
      (fun x hx => hw₂ x (.tail _ hx))
    have ⟨l₁, l₂⟩ := TShape.le_join hΘ hwa hwb hc
    refine ⟨.cons l₁ h1, .cons l₂ h2, fun x hx => ?_⟩
    simp only [List.zipWith_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hwa.join hΘ hc hwb
    · exact h3 x hx

theorem mem_padSlots {m : Nat} {L : List TShape} {x : TShape} (h : x ∈ padSlots m L) :
    x ∈ L ∨ x = TShape.bot := by
  rcases List.mem_append.1 (List.mem_of_mem_take h) with h | h
  · exact .inl h
  · exact .inr (List.eq_of_mem_replicate h)

theorem forall₂_replicate_right {α β : Type _} {R : α → β → Prop} {b : β} (h : ∀ a, R a b) :
    ∀ (L : List α), List.Forall₂ R L (List.replicate L.length b)
  | [] => .nil
  | _ :: L => .cons (h _) (forall₂_replicate_right h L)

theorem padSlots_nil_right {R : TShape → TShape → Prop} (hb : ∀ z, R z TShape.bot) (m : Nat)
    (L : List TShape) : List.Forall₂ R (padSlots m L) (padSlots m []) := by
  have h := forall₂_replicate_right hb (padSlots m L)
  rw [padSlots_length] at h
  have e : padSlots m [] = List.replicate m TShape.bot := by
    simp only [padSlots, List.nil_append, List.take_replicate, Nat.min_self]
  rw [e]; exact h

/-- Compatible shapes have compatible padded field slots. -/
theorem padSlots_fieldSlots_compat {Θ : List VExpr} (m : Nat) {x y : TShape}
    (h : x.Compat Θ y) :
    List.Forall₂ (TShape.Compat Θ) (padSlots m (fieldSlots x)) (padSlots m (fieldSlots y)) := by
  have hl := padSlots_nil_left (R := TShape.Compat Θ) (fun _ => TShape.Compat.bot_left (n := 0)) m
  have hr := padSlots_nil_right (R := TShape.Compat Θ) (fun _ => TShape.Compat.bot_right (n := 0)) m
  obtain ⟨n, s⟩ := x
  cases n with
  | zero => exact hl _
  | succ n =>
    cases s with
    | ctor cn ls ps fl fv =>
      obtain ⟨n', s'⟩ := y
      cases n' with
      | zero => exact hr _
      | succ n' =>
        cases s' with
        | ctor cn' ls' ps' fl' fv' =>
          exact padSlots_forall₂ (TShape.Compat.bot_left (n := 0)) (TShape.Compat.ctor_inv h).2
        | _ => exact hr _
    | _ => exact hl _

theorem getD_wf {Δ : List VExpr} {xs : List TShape} (hxs : ∀ x ∈ xs, x.WF Δ) (k : Nat) :
    (xs.getD k TShape.bot).WF Δ := by
  rw [List.getD_eq_getElem?_getD]
  cases h : xs[k]? with
  | none => exact TShape.WF.bot (n := 0)
  | some x => exact hxs x (List.mem_of_getElem? h)

theorem iotaList_wf {Δ : List VExpr} {d : VInductDecl} {m : Nat} {src} {xs : List TShape}
    (hxs : ∀ x ∈ xs, x.WF Δ) : ∀ x ∈ iotaList d m src xs, x.WF Δ := by
  intro x hx
  rcases List.mem_append.1 hx with h | h
  · exact hxs x (List.mem_of_mem_take h)
  cases src with
  | some ixs =>
    simp only [fieldVals, List.mem_map] at h
    obtain ⟨o, -, rfl⟩ := h
    cases o with
    | none => exact TShape.WF.bot (n := 0)
    | some i => exact getD_wf hxs _
  | none =>
  · rcases mem_padSlots h with h | rfl
    case inr => exact TShape.WF.bot (n := 0)
    generalize hz : xs.getLast?.getD TShape.bot = z at h
    have hzw : z.WF Δ := by
      cases xs with
      | nil => rw [← hz]; exact TShape.WF.bot (n := 0)
      | cons a l => rw [← hz]; exact hxs _ (getLast_getD_mem (List.cons_ne_nil _ _))
    obtain ⟨n, s⟩ := z
    cases n with
    | zero => change x ∈ ([] : List TShape) at h; nomatch h
    | succ n =>
      cases s with
      | ctor cn ls' ps fl fv =>
        simp only [fieldSlots, List.mem_map] at h
        obtain ⟨y, hy, rfl⟩ := h
        exact hzw.2.2.1 y hy
      | _ => change x ∈ ([] : List TShape) at h; nomatch h

theorem allCtors_single {d : VInductDecl} {j j' q : Nat} {c c' : VConstructor}
    (h : d.allCtors = [(j, c)]) (hq : d.allCtors[q]? = some (j', c')) : q = 0 ∧ c' = c := by
  rw [h] at hq
  cases q with
  | zero => simp at hq; exact ⟨rfl, hq.2.symm⟩
  | succ q => simp at hq

/-- **Two witnesses at related arguments and compatible inputs** name one constructor, have
related iota stages, and compatible iota inputs. -/
theorem RecWitness.pair {rn d j Tj} (hr : RecSpecG rn d j Tj) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) {Θ : List VExpr} (hΘ : ⊢ Θ)
    {ts₁ ts₂ : List VExpr} {xs₁ xs₂ : List TShape} {q₁ q₂ : Nat} {c₁ c₂ : VConstructor}
    {fs₁ fs₂ : List VExpr}
    (hargs : ArgsEq Θ (recArgTys d j Tj ls) ts₁ ts₂)
    (hinps : List.Forall₂ (TShape.Compat Θ) xs₁ xs₂)
    (R₁ : RecWitness Θ d j Tj ls ts₁ xs₁ q₁ c₁ fs₁)
    (R₂ : RecWitness Θ d j Tj ls ts₂ xs₂ q₂ c₂ fs₂) :
    q₂ = q₁ ∧ c₂ = c₁ ∧
      SubstEq Θ (iotaStage d ts₁ fs₁) (iotaStage d ts₂ fs₂) ((iotaCtx d c₁).map (·.instL ls)).reverse ∧
      List.Forall₂ (TShape.Compat Θ) (iotaList d c₁.fields.length (fieldSrc d ls c₁) xs₁)
        (iotaList d c₁.fields.length (fieldSrc d ls c₁) xs₂) := by
  have hlast := Forall₂.getLast_getD (a := TShape.bot) (b := TShape.bot)
    (TShape.Compat.bot_left (n := 0)) hinps
  obtain ⟨hq₁, W₁⟩ := R₁
  obtain ⟨hq₂, W₂⟩ := R₂
  have hV {m : Nat} {src} :
      List.Forall₂ (TShape.Compat Θ) (iotaList d m src xs₁) (iotaList d m src xs₂) := by
    refine Forall₂.append' (Forall₂.take' _ hinps) ?_
    cases src with
    | none => exact padSlots_fieldSlots_compat m hlast
    | some ixs => exact fieldVals_some_forall₂ (TShape.Compat.bot_left (n := 0)) hinps ixs
  have hpl := recNB_le (d := d) (j := j) (Tj := Tj) (ls := ls)
  have hlp₁ : (ts₁.take d.params.length).length = d.params.length := by
    rw [List.length_take, hargs.1]; simp [recNB] at hpl ⊢; omega
  have hlp₂ : (ts₂.take d.params.length).length = d.params.length := by
    rw [List.length_take, hargs.2.1]; simp [recNB] at hpl ⊢; omega
  rcases W₁ with ⟨hr₁, hn₁, k₁, lsc₁, psc₁, fl₁, fv₁, hx₁, hcl₁⟩ | ⟨hr₁, hs₁, hp₁, hf₁, hW₁, hl₁⟩ |
      ⟨hr₁, he₁, hpa₁, e₁, hle₁, hcl₁⟩ <;>
    rcases W₂ with ⟨hr₂, hn₂, k₂, lsc₂, psc₂, fl₂, fv₂, hx₂, hcl₂⟩ | ⟨hr₂, hs₂, hp₂, hf₂, hW₂, hl₂⟩ |
      ⟨hr₂, he₂, hpa₂, e₂, hle₂, hcl₂⟩
  -- AA
  · have hlast' := hlast
    rw [hx₁, hx₂] at hlast'
    obtain ⟨hcl, -⟩ := TShape.Compat.ctor_inv hlast'
    obtain ⟨rfl, rfl⟩ := hr.name_inj hq₁ hq₂ hcl.1
    have hchain := ((hcl₁.symm hΘ).trans hΘ hcl).trans hΘ hcl₂
    obtain ⟨hf1, hf2, W'⟩ := hr.lab_pair hls hq₁ hΘ hlp₁ hlp₂ (params_substEq hargs) hchain
    exact ⟨rfl, rfl, hr.iotaStage_substEq hls hq₁ hargs W' hf1 hf2, hV⟩
  -- AP
  · rw [hr₁] at hr₂; cases hr₂
  -- AE
  · obtain ⟨rfl, rfl⟩ := hr.eta_unique hq₂ hq₁ he₂; exact absurd he₂ hn₁
  -- PA
  · rw [hr₁] at hr₂; cases hr₂
  -- PP
  · obtain ⟨rfl, rfl⟩ := allCtors_single hs₁ hq₂
    obtain ⟨rfl, -⟩ := allCtors_single hs₁ hq₁
    exact ⟨rfl, rfl, hr.iotaStage_substEq hls hq₁ hargs
      (ctorTele_fields (hr.own_of_rel hls hr₁) hls hq₁ hΘ hargs hp₁ hf₁ hf₂ hW₁ hW₂ hl₁ hl₂) hf₁
      hf₂, hV⟩
  -- PE
  · rw [hr₁] at hr₂; cases hr₂
  -- EA
  · obtain ⟨rfl, rfl⟩ := hr.eta_unique hq₁ hq₂ he₁; exact absurd he₁ hn₂
  -- EP
  · rw [hr₁] at hr₂; cases hr₂
  -- EE
  · obtain ⟨rfl, rfl⟩ := hr.eta_unique hq₂ hq₁ he₂
    have hchain := ((hcl₁.symm hΘ).trans hΘ
      (hr.etaProj_congr hls hq₁ he₁ hpa₁ hΘ hargs hle₁ hle₂)).trans hΘ hcl₂
    obtain ⟨hf1, hf2, W'⟩ := hr.lab_pair hls hq₁ hΘ hlp₁ hlp₂ (params_substEq hargs) hchain
    exact ⟨rfl, rfl, hr.iotaStage_substEq hls hq₁ hargs W' hf1 hf2, hV⟩

/-- **The leaves of two recursor shapes are compatible** at a stage where their paths' labels are
related and their inputs compatible: the witnesses name one constructor at related iota stages
(`RecWitness.pair`); the second leaf then moves to the first's iota stage, and the first leaf's
directedness bounds both. -/
theorem recLeaf_compat {rn d j Tj} (hr : RecSpecG rn d j Tj) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) {Δ Θ Θ' : List VExpr} (hΘ' : ⊢ Θ')
    {υ₁ υ₂ : Subst} (W₁ : SubstEq Θ' υ₁ υ₁ Δ) (W₂ : SubstEq Θ' υ₂ υ₂ Θ)
    {es₁ es₂ : List (Entry TShape)} {q₁ q₂ : Nat} {c₁ c₂ : VConstructor} {fs₁ fs₂ : List VExpr}
    (hw₁ : ∀ e ∈ es₁, e.inp.WF Δ) (hw₂ : ∀ e ∈ es₂, e.inp.WF Θ)
    (R₁ : RecWitness Δ d j Tj ls (es₁.map (·.tm)) (es₁.map (·.inp)) q₁ c₁ fs₁)
    (R₂ : RecWitness Θ d j Tj ls (es₂.map (·.tm)) (es₂.map (·.inp)) q₂ c₂ fs₂)
    (L₂ : Interp Θ ((iotaCtx d c₂).map (·.instL ls)).reverse ((iotaBody d q₂ c₂).instL ls)
      (iotaStage d (es₂.map (·.tm)) fs₂)
      (iotaVal d c₂.fields.length (fieldSrc d ls c₂) (es₂.map (·.inp)))
      (leafOut es₂))
    (IH₁ : SoundDirAt Δ ((iotaCtx d c₁).map (·.instL ls)).reverse ((iotaBody d q₁ c₁).instL ls)
      (iotaStage d (es₁.map (·.tm)) fs₁)
      (iotaVal d c₁.fields.length (fieldSrc d ls c₁) (es₁.map (·.inp)))
      (leafOut es₁))
    (hargs : ArgsEq Θ' (recArgTys d j Tj ls) ((es₁.map (·.tm)).map (·.subst υ₁))
      ((es₂.map (·.tm)).map (·.subst υ₂)))
    (hinps : List.Forall₂ (TShape.Compat Θ') ((es₁.map (·.inp)).map (·.subst υ₁))
      ((es₂.map (·.inp)).map (·.subst υ₂))) :
    TShape.Compat Θ' ((leafOut es₁).subst υ₁) ((leafOut es₂).subst υ₂) := by
  have R₁' := R₁.subst hΘ' W₁
  have R₂' := R₂.subst hΘ' W₂
  obtain ⟨rfl, rfl, hst, hV⟩ := RecWitness.pair hr hls hΘ' hargs hinps R₁' R₂'
  have hq := R₁.1
  obtain ⟨B, hB⟩ := hr.body' hls hq
  have L₂' := L₂.subst hΘ' W₂
  rw [← iotaStage_map, ← iotaVal_map] at L₂'
  have L₂'' := L₂'.stage hΘ' (hr.ctx' hls hq) hB (hst.symm hΘ')
  have hwx₁ : ∀ x ∈ (es₁.map (·.inp)).map (·.subst υ₁), x.WF Θ' := by
    intro x hx; simp only [List.map_map, List.mem_map] at hx
    obtain ⟨e, he, rfl⟩ := hx; exact (hw₁ e he).subst hΘ' W₁
  have hwx₂ : ∀ x ∈ (es₂.map (·.inp)).map (·.subst υ₂), x.WF Θ' := by
    intro x hx; simp only [List.map_map, List.mem_map] at hx
    obtain ⟨e, he, rfl⟩ := hx; exact (hw₂ e he).subst hΘ' W₂
  obtain ⟨hle₁, hle₂, hwJ⟩ := zipJoin_bounds hΘ' hV (iotaList_wf hwx₁) (iotaList_wf hwx₂)
  rw [iotaStage_map] at L₂''
  obtain ⟨s, hws, _, hs₁, hs₂⟩ := IH₁ hΘ' W₁
    (by rw [← iotaVal_map]; exact fun {i _} _ => Valuation.ofList_le hle₁ i)
    (Valuation.ofList_wf hwJ)
    (L₂''.mono_val hΘ' fun {i _} _ => Valuation.ofList_le hle₂ i)
  exact .of_common_upper hΘ' hws hs₁ hs₂

theorem dirAt_recConst {Δ Γ : List VExpr} {rn d j Tj} {ls : List VLevel} {σ ρ m}
    {cs : TShape} {dom dcod : List Nat → TShape} {wq wc wfs}
    (hr : RecSpecG rn d j Tj) (hδ : LModel.δ rn = none) (hi : LModel.env.inducts rn = none)
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.recUVars)
    (D : RecData Δ rn d j Tj ls cs dom dcod wq wc wfs) (hle : m.LE Δ cs)
    (ih : ∀ path es, cs.follow path = some es → es.length = (recArgTys d j Tj ls).length →
      SoundDirAt Δ ((iotaCtx d (wc path)).map (·.instL ls)).reverse
        ((iotaBody d (wq path) (wc path)).instL ls) (iotaStage d (es.map (·.tm)) (wfs path))
        (iotaVal d (wc path).fields.length (fieldSrc d ls (wc path)) (es.map (·.inp)))
        (leafOut es)) :
    SoundDirAt Δ Γ (.const rn ls) σ ρ m := by
  intro Θ τ ρ' m₂ hΘ Wτ _ _ h₂
  have D₁ := D.subst hΘ Wτ
  have hle₁ := hle.subst hΘ Wτ
  have H₁ : Interp Θ Γ (.const rn ls) (σ.comp τ) ρ' (m.subst τ) := D₁.interp hr hδ hi hls hlen hle₁
  rcases Interp.recConst_data hr hδ hi h₂ with hb | ⟨cs₂, dom₂, dcod₂, wq₂, wc₂, wfs₂, D₂, hle₂⟩
  · exact ⟨_, H₁.wf, H₁, .refl H₁.wf, TShape.bot_le' hb⟩
  have hlpos := recNB_le (d := d) (j := j) (Tj := Tj) (ls := ls)
  have hcc : (cs.subst τ).Compat Θ cs₂ := by
    refine CurriedI.compat_paths' (CurriedIOut.true (Ts := recArgTys d j Tj ls)) (hr.tele' hls) hΘ
      D₁.wf D₂.wf D₁.curried D₂.curried ?_
    intro path es path' es' hf hf' hl hl' Θ' τ' hΘ' Wτ' hargs hinps
    obtain ⟨es₀, hf₀, rfl⟩ := TShape.follow_subst_full hf
    have hl₀ : es₀.length = (recArgTys d j Tj ls).length := (List.length_map ..).symm.trans hl
    have hne₀ : es₀.map (Entry.substT τ) ≠ [] := by
      intro h; rw [h] at hl; simp at hl; omega
    have hne' : es' ≠ [] := by intro h; rw [h] at hl'; simp at hl'; omega
    rw [TShape.leafOf_ne_nil _ hne₀, TShape.leafOf_ne_nil _ hne', leafOut_map,
      TShape.subst_subst']
    refine recLeaf_compat hr hls hΘ' (Wτ'.comp hΘ' Wτ) Wτ'
      (fun e he => (TShape.follow_wf D.wf hf₀ e he).1)
      (fun e he => (TShape.follow_wf D₂.wf hf' e he).1) (D.wit path es₀ hf₀ hl₀)
      (D₂.wit path' es' hf' hl') (D₂.leaf path' es' hf' hl') (ih path es₀ hf₀ hl₀) ?_ ?_
    · simpa [List.map_map, Function.comp_def, Entry.substT, subst_subst] using hargs
    · simpa [List.map_map, Function.comp_def, Entry.substT, TShape.subst_subst'] using hinps
  have D₃ := D₁.join hΘ D₂ hcc
  have hwj := D₁.wf.join hΘ hcc D₂.wf
  have ⟨hl₁, hl₂⟩ := TShape.le_join hΘ D₁.wf D₂.wf hcc
  exact ⟨_, hwj, D₃.interp hr hδ hi hls hlen (.refl hwj), hle₁.trans hΘ hl₁, hle₂.trans hΘ hl₂⟩

/-! ## The quotient's constants -/

theorem dirAt_quotConst {Δ Γ : List VExpr} (hΔ : ⊢ Δ) {ls : List VLevel} {u : VLevel}
    {c : TShape} {σ ρ m} (hq : QuotSpec) (hls : ls = [u]) (hu : u.WF LModel.U)
    (hc : Curried (quotOut ls) Δ [] (quotArgTys ls) c)
    (hw : c.WF Δ) (hle : m.LE Δ c) : SoundDirAt Δ Γ (.const ``Quot ls) σ ρ m := by
  intro Θ τ ρ' m₂ hΘ Wτ _ _ h₂
  have O := hq.curriedOut hls hu
  have hc₁ : Curried (quotOut ls) Θ [] (quotArgTys ls) (c.subst τ) := by
    simpa using Curried.subst O hΘ Wτ hc
  have hw₁ := hw.subst hΘ Wτ
  have hle₁ := hle.subst hΘ Wτ
  have hi₁ := Interp.quotConst (Γ := Γ) (σ := σ.comp τ) (ρ := ρ') hq hls hu hc₁ hw₁ (.refl hw₁)
  generalize hn : ``Quot = n at h₂
  cases h₂ with
  | bot => exact ⟨_, hw₁, hn ▸ hi₁, hle₁, TShape.bot_le' rfl⟩
  | const hδ => subst hn; exact (hq.not_δ quot_mem hδ).elim
  | indConst hT => subst hn; exact (hq.not_ind quot_mem hT).elim
  | ctorConst hc' => subst hn; exact (hq.not_ctor quot_mem hc').elim
  | recConst hr => subst hn; exact (hq.not_recG quot_mem hr).elim
  | mkConst => exact absurd hn (by decide)
  | liftConst => exact absurd hn (by decide)
  | quotConst _ hls₂ _ hc₂ hw₂ hle₂ =>
    cases hls.symm.trans hls₂
    have hcc := Curried.compat O (hq.quotArgTele hls hu) (Q := []) rfl hΘ ArgsEq.nil hc₁ hc₂
    have hwj := hw₁.join hΘ hcc hw₂
    have ⟨hl₁, hl₂⟩ := TShape.le_join hΘ hw₁ hw₂ hcc
    exact ⟨_, hwj, .quotConst hq hls hu (Curried.join O hΘ hc₁ hc₂) hwj (.refl hwj),
      hle₁.trans hΘ hl₁, hle₂.trans hΘ hl₂⟩

theorem dirAt_mkConst {Δ Γ : List VExpr} {ls : List VLevel} {u : VLevel}
    {σ ρ m} {cs : TShape} {dom : List Nat → TShape} (hq : QuotSpec) (hls : ls = [u])
    (hu : u.WF LModel.U)
    (hcs : CurriedI (mkOut ls (Univ.mk u).rel) Δ [] [] (mkArgTys ls) cs) (hw : cs.WF Δ)
    (hd : ∀ path pre e, cs.follow path = some (pre ++ [e]) →
      Interp Δ (teleCtx (mkArgTys ls) pre.length) (teleEntry (mkArgTys ls) pre.length)
        (pathStage pre) (pathVal pre) (dom path))
    (hs : ∀ path pre e, cs.follow path = some (pre ++ [e]) →
      (dom path).HasType Δ .type ∧
      (dom path).Slot Δ ((teleEntry (mkArgTys ls) pre.length).subst (pathStage pre))
        e.tm e.inp)
    (hle : m.LE Δ cs) : SoundDirAt Δ Γ (.const ``Quot.mk ls) σ ρ m := by
  intro Θ τ ρ' m₂ hΘ Wτ _ _ h₂
  have hcs₁ : CurriedI (mkOut ls (Univ.mk u).rel) Θ [] [] (mkArgTys ls) (cs.subst τ) := by
    simpa using CurriedI.subst (hq.mkCurriedOut hls hu _) hΘ Wτ hcs
  have hw₁ := hw.subst hΘ Wτ
  have hle₁ := hle.subst hΘ Wτ
  have hd₁ : ∀ path pre e, (cs.subst τ).follow path = some (pre ++ [e]) →
      Interp Θ (teleCtx (mkArgTys ls) pre.length) (teleEntry (mkArgTys ls) pre.length)
        (pathStage pre) (pathVal pre) ((dom path).subst τ) := by
    intro path pre e hf
    obtain ⟨pre₀, e₀, hf₀, rfl, rfl⟩ := TShape.follow_subst_inv hf
    have := (hd path pre₀ e₀ hf₀).subst hΘ Wτ
    rwa [List.length_map, pathStage_map, pathVal_map]
  have hs₁ : ∀ path pre e, (cs.subst τ).follow path = some (pre ++ [e]) →
      ((dom path).subst τ).HasType Θ .type ∧
      ((dom path).subst τ).Slot Θ ((teleEntry (mkArgTys ls) pre.length).subst (pathStage pre))
        e.tm e.inp := by
    intro path pre e hf
    obtain ⟨pre₀, e₀, hf₀, rfl, rfl⟩ := TShape.follow_subst_inv hf
    obtain ⟨hty, hsl⟩ := hs path pre₀ e₀ hf₀
    refine ⟨hty.subst hΘ Wτ, ?_⟩
    have := hsl.subst hΘ Wτ
    rwa [subst_subst, ← pathStage_map, ← List.length_map (f := Entry.substT τ)] at this
  have hI₁ := Interp.mkConst (Γ := Γ) (σ := σ.comp τ) (ρ := ρ') hq hls hu hcs₁ hw₁
    hd₁ hs₁ (.refl hw₁)
  generalize hn : ``Quot.mk = n at h₂
  cases h₂ with
  | bot => exact ⟨_, hw₁, hn ▸ hI₁, hle₁, TShape.bot_le' rfl⟩
  | const hδ => subst hn; exact (hq.not_δ quotMk_mem hδ).elim
  | indConst hT => subst hn; exact (hq.not_ind quotMk_mem hT).elim
  | ctorConst hc' => subst hn; exact (hq.not_ctor quotMk_mem hc').elim
  | recConst hr => subst hn; exact (hq.not_recG quotMk_mem hr).elim
  | quotConst => exact absurd hn (by decide)
  | liftConst => exact absurd hn (by decide)
  | mkConst _ hls₂ _ hcs₂ hw₂ hd₂ hs₂ hle₂ =>
    cases hls.symm.trans hls₂
    obtain ⟨_, hwj, hIj, hl₁, hl₂⟩ := mkConst_join hΘ hq hls hu hcs₁ hw₁ hd₁ hs₁
      hcs₂ hw₂ hd₂ hs₂ (Γ := Γ) (σ := σ.comp τ) (ρ := ρ')
    exact ⟨_, hwj, hIj, hle₁.trans hΘ hl₁, hle₂.trans hΘ hl₂⟩

theorem liftList_wf {Δ : List VExpr} {xs : List TShape} (hxs : ∀ x ∈ xs, x.WF Δ) :
    ∀ x ∈ liftList xs, x.WF Δ := by
  intro x hx
  rcases List.mem_append.1 hx with h | h
  · exact hxs x (List.mem_of_mem_take h)
  cases List.mem_singleton.1 h
  have hz := getD_wf hxs 5
  generalize xs.getD 5 TShape.bot = z at hz ⊢
  obtain ⟨n, s⟩ := z
  cases n with
  | zero => exact TShape.WF.bot (n := 0)
  | succ n =>
    cases s with
    | qmk ls as y => exact hz.2
    | _ => exact TShape.WF.bot (n := 0)

/-- **The leaves of two `Quot.lift` shapes are compatible** at a stage where their paths'
labels are related and their inputs compatible. -/
theorem liftLeaf_compat (hq : QuotSpec) {ls : List VLevel} {u v : VLevel} (hls : ls = [u, v])
    (hl : ∀ l ∈ ls, l.WF LModel.U) {Δ Θ Θ' : List VExpr} (hΘ' : ⊢ Θ')
    {υ₁ υ₂ : Subst} (W₁ : SubstEq Θ' υ₁ υ₁ Δ) (W₂ : SubstEq Θ' υ₂ υ₂ Θ)
    {es₁ es₂ : List (Entry TShape)} {a₁ a₂ : VExpr}
    (hw₁ : ∀ e ∈ es₁, e.inp.WF Δ) (hw₂ : ∀ e ∈ es₂, e.inp.WF Θ)
    (R₁ : LiftWitness Δ u (es₁.map (·.tm)) (es₁.map (·.inp)) a₁)
    (R₂ : LiftWitness Θ u (es₂.map (·.tm)) (es₂.map (·.inp)) a₂)
    (L₂ : Interp Θ (quotCtx ls).reverse (.app (.bvar 2) (.bvar 0))
      (liftStage (es₂.map (·.tm)) a₂) (Valuation.ofList (liftList (es₂.map (·.inp))))
      (leafOut es₂))
    (IH₁ : SoundDirAt Δ (quotCtx ls).reverse (.app (.bvar 2) (.bvar 0))
      (liftStage (es₁.map (·.tm)) a₁) (Valuation.ofList (liftList (es₁.map (·.inp))))
      (leafOut es₁))
    (hargs : ArgsEq Θ' (liftArgTys ls) ((es₁.map (·.tm)).map (·.subst υ₁))
      ((es₂.map (·.tm)).map (·.subst υ₂)))
    (hinps : List.Forall₂ (TShape.Compat Θ') ((es₁.map (·.inp)).map (·.subst υ₁))
      ((es₂.map (·.inp)).map (·.subst υ₂))) :
    TShape.Compat Θ' ((leafOut es₁).subst υ₁) ((leafOut es₂).subst υ₂) := by
  have R₁' := R₁.subst hΘ' W₁
  have R₂' := R₂.subst hΘ' W₂
  obtain ⟨hst, hV⟩ := LiftWitness.pair hq hls hl hΘ' hargs hinps R₁' R₂'
  have L₂' := L₂.subst hΘ' W₂
  rw [← liftStage_map, ← Valuation.ofList_map, ← liftList_map] at L₂'
  have L₂'' := L₂'.stage hΘ' (hq.quotCtxTele hls hl) (hq.body_typed hls hl) (hst.symm hΘ')
  rw [liftStage_map] at L₂''
  have hwx₁ : ∀ x ∈ (es₁.map (·.inp)).map (·.subst υ₁), x.WF Θ' := by
    intro x hx; simp only [List.map_map, List.mem_map] at hx
    obtain ⟨e, he, rfl⟩ := hx; exact (hw₁ e he).subst hΘ' W₁
  have hwx₂ : ∀ x ∈ (es₂.map (·.inp)).map (·.subst υ₂), x.WF Θ' := by
    intro x hx; simp only [List.map_map, List.mem_map] at hx
    obtain ⟨e, he, rfl⟩ := hx; exact (hw₂ e he).subst hΘ' W₂
  obtain ⟨hle₁, hle₂, hwJ⟩ := zipJoin_bounds hΘ' hV (liftList_wf hwx₁) (liftList_wf hwx₂)
  obtain ⟨s, hws, _, hs₁, hs₂⟩ := IH₁ hΘ' W₁
    (by rw [← Valuation.ofList_map, ← liftList_map]; exact fun {i _} _ => Valuation.ofList_le hle₁ i)
    (Valuation.ofList_wf hwJ)
    (L₂''.mono_val hΘ' fun {i _} _ => Valuation.ofList_le hle₂ i)
  exact .of_common_upper hΘ' hws hs₁ hs₂

theorem dirAt_liftConst {Δ Γ : List VExpr} {ls : List VLevel} {u v : VLevel} {σ ρ m}
    {cs : TShape} {dom dcod : List Nat → TShape} {wa : List Nat → VExpr}
    (hq : QuotSpec) (hls : ls = [u, v]) (hu : u.WF LModel.U) (hv : v.WF LModel.U)
    (D : LiftData Δ ls u cs dom dcod wa) (hle : m.LE Δ cs)
    (ih : ∀ path es, cs.follow path = some es → es.length = (liftArgTys ls).length →
      SoundDirAt Δ (quotCtx ls).reverse (.app (.bvar 2) (.bvar 0))
        (liftStage (es.map (·.tm)) (wa path)) (Valuation.ofList (liftList (es.map (·.inp))))
        (leafOut es)) :
    SoundDirAt Δ Γ (.const ``Quot.lift ls) σ ρ m := by
  have hl : ∀ l ∈ ls, l.WF LModel.U := by subst hls; simp [hu, hv]
  intro Θ τ ρ' m₂ hΘ Wτ _ _ h₂
  have D₁ := D.subst hΘ Wτ
  have hle₁ := hle.subst hΘ Wτ
  have H₁ : Interp Θ Γ (.const ``Quot.lift ls) (σ.comp τ) ρ' (m.subst τ) :=
    D₁.interp hq hls hu hv hle₁
  rcases Interp.liftConst_data hq h₂ with hb | ⟨u₂, v₂, cs₂, dom₂, dcod₂, wa₂, hls₂, -, -, D₂, hle₂⟩
  · exact ⟨_, H₁.wf, H₁, .refl H₁.wf, TShape.bot_le' hb⟩
  have hu₂ : u₂ = u := by rw [hls] at hls₂; cases hls₂; rfl
  subst hu₂
  have hcc : (cs.subst τ).Compat Θ cs₂ := by
    refine CurriedI.compat_paths' (CurriedIOut.true (Ts := liftArgTys ls)) (hq.liftArgTele hl) hΘ
      D₁.wf D₂.wf D₁.curried D₂.curried ?_
    intro path es path' es' hf hf' hl₁ hl' Θ' τ' hΘ' Wτ' hargs hinps
    obtain ⟨es₀, hf₀, rfl⟩ := TShape.follow_subst_full hf
    have hl₀ : es₀.length = (liftArgTys ls).length := (List.length_map ..).symm.trans hl₁
    have hne₀ : es₀.map (Entry.substT τ) ≠ [] := by
      intro h; rw [h] at hl₁; rw [length_liftArgTys] at hl₁; cases hl₁
    have hne' : es' ≠ [] := by intro h; rw [h] at hl'; rw [length_liftArgTys] at hl'; cases hl'
    rw [TShape.leafOf_ne_nil _ hne₀, TShape.leafOf_ne_nil _ hne', leafOut_map,
      TShape.subst_subst']
    refine liftLeaf_compat hq hls hl hΘ' (Wτ'.comp hΘ' Wτ) Wτ'
      (fun e he => (TShape.follow_wf D.wf hf₀ e he).1)
      (fun e he => (TShape.follow_wf D₂.wf hf' e he).1) (D.wit path es₀ hf₀ hl₀)
      (D₂.wit path' es' hf' hl') (D₂.leaf path' es' hf' hl') (ih path es₀ hf₀ hl₀) ?_ ?_
    · simpa [List.map_map, Function.comp_def, Entry.substT, subst_subst] using hargs
    · simpa [List.map_map, Function.comp_def, Entry.substT, TShape.subst_subst'] using hinps
  have D₃ := D₁.join hΘ D₂ hcc
  have hwj := D₁.wf.join hΘ hcc D₂.wf
  have ⟨hl₁, hl₂⟩ := TShape.le_join hΘ D₁.wf D₂.wf hcc
  exact ⟨_, hwj, D₃.interp hq hls hu hv (.refl hwj), hle₁.trans hΘ hl₁, hle₂.trans hΘ hl₂⟩

/-! ## The type former case -/

theorem TShape.indAtomF_subst {s : Name} {ls : List VLevel} {as : List VExpr} {fc : TShape}
    {τ : Subst} :
    (TShape.indAtomF s ls as fc).subst τ = TShape.indAtomF s ls (as.map (·.subst τ)) (fc.subst τ) :=
  rfl

/-- **The leaves of two type-former shapes are compatible** at a stage where their paths' labels
are related and their inputs compatible: the second field code moves to the first's stage, and the
first's directedness bounds both. -/
theorem indLeaf_compat {s d t T} (hT : IndSpec s d t T) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.uvars) {Δ Θ Θ' : List VExpr}
    (hΘ' : ⊢ Θ') {υ₁ υ₂ : Subst} (W₁ : SubstEq Θ' υ₁ υ₁ Δ) (W₂ : SubstEq Θ' υ₂ υ₂ Θ)
    {es₁ es₂ : List (Entry TShape)} {fc₁ fc₂ l₁ l₂ : TShape}
    (hw₁ : ∀ e ∈ es₁, e.inp.WF Δ) (hw₂ : ∀ e ∈ es₂, e.inp.WF Θ)
    (IH₁ : SoundDirAt Δ (indArgTys d T ls).reverse (indFields T ls) (pathStage es₁)
      (pathVal es₁) fc₁)
    (F₂ : Interp Θ (indArgTys d T ls).reverse (indFields T ls) (pathStage es₂) (pathVal es₂) fc₂)
    (L₁ : l₁.LE Δ (TShape.indAtomF s ls (es₁.map (·.tm)) fc₁))
    (L₂ : l₂.LE Θ (TShape.indAtomF s ls (es₂.map (·.tm)) fc₂))
    (hargs : ArgsEq Θ' (indArgTys d T ls) ((es₁.map (·.tm)).map (·.subst υ₁))
      ((es₂.map (·.tm)).map (·.subst υ₂)))
    (hinps : List.Forall₂ (TShape.Compat Θ') ((es₁.map (·.inp)).map (·.subst υ₁))
      ((es₂.map (·.inp)).map (·.subst υ₂))) :
    (l₁.subst υ₁).Compat Θ' (l₂.subst υ₂) := by
  have hTs := hT.argTele hls
  obtain ⟨u, hF⟩ := hT.fields_typed hls (ls := ls)
  have hps {es : List (Entry TShape)} {υ : Subst} :
      pathStage (es.map (Entry.substT υ)) = Subst.dflt.consList ((es.map (·.tm)).map (·.subst υ)) := by
    simp only [pathStage, List.map_map]; rfl
  have hpv {es : List (Entry TShape)} {υ : Subst} :
      pathVal (es.map (Entry.substT υ)) = Valuation.ofList ((es.map (·.inp)).map (·.subst υ)) := by
    simp only [pathVal, List.map_map]; rfl
  have hwx₁ : ∀ x ∈ (es₁.map (·.inp)).map (·.subst υ₁), x.WF Θ' := by
    intro x hx; simp only [List.map_map, List.mem_map] at hx
    obtain ⟨e, he, rfl⟩ := hx; exact (hw₁ e he).subst hΘ' W₁
  have hwx₂ : ∀ x ∈ (es₂.map (·.inp)).map (·.subst υ₂), x.WF Θ' := by
    intro x hx; simp only [List.map_map, List.mem_map] at hx
    obtain ⟨e, he, rfl⟩ := hx; exact (hw₂ e he).subst hΘ' W₂
  obtain ⟨hle₁, hle₂, hwJ⟩ := zipJoin_bounds hΘ' hinps hwx₁ hwx₂
  have F₂' := F₂.subst hΘ' W₂
  rw [← pathStage_map, ← pathVal_map, hps, hpv] at F₂'
  have F₂'' := F₂'.stage hΘ' hTs hF (hargs.2.2.symm hΘ')
  rw [← hps, pathStage_map] at F₂''
  obtain ⟨x, hwx, _, hs₁, hs₂⟩ := IH₁ hΘ' W₁
    (by rw [← pathVal_map, hpv]; exact fun {i _} _ => Valuation.ofList_le hle₁ i)
    (Valuation.ofList_wf hwJ) (F₂''.mono_val hΘ' fun {i _} _ => Valuation.ofList_le hle₂ i)
  have hc : (fc₁.subst υ₁).Compat Θ' (fc₂.subst υ₂) := .of_common_upper hΘ' hwx hs₁ hs₂
  have hA := TShape.indAtomF_compat (hT.argsEq hls hlen hargs) hc
  have L₁' := L₁.subst hΘ' W₁
  have L₂' := L₂.subst hΘ' W₂
  rw [TShape.indAtomF_subst] at L₁' L₂'
  exact (((hA.anti_right hΘ' L₂').symm hΘ').anti_right hΘ' L₁').symm hΘ'

theorem IndData.compat_subst {Δ Θ : List VExpr} (hΘ : ⊢ Θ) {τ : Subst} (Wτ : SubstEq Θ τ τ Δ)
    {s d t T} (hT : IndSpec s d t T) {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF LModel.U)
    (hlen : ls.length = d.uvars) {cs₁ cs₂ : TShape} {dom₁ fcs₁ dom₂ fcs₂ : List Nat → TShape}
    (D₁ : IndData Δ s d T ls cs₁ dom₁ fcs₁) (D₂ : IndData Θ s d T ls cs₂ dom₂ fcs₂)
    (ih : ∀ path es, cs₁.follow path = some es → es.length = (indArgTys d T ls).length →
      SoundDirAt Δ (indArgTys d T ls).reverse (indFields T ls) (pathStage es) (pathVal es)
        (fcs₁ path)) :
    (cs₁.subst τ).Compat Θ cs₂ := by
  have D₁' := D₁.subst hΘ Wτ
  refine CurriedI.compat_paths' (CurriedIOut.true (Ts := indArgTys d T ls)) (hT.argTele hls) hΘ
    D₁'.wf D₂.wf D₁'.curried D₂.curried ?_
  intro path es path' es' hf hf' hl hl' Θ' τ' hΘ' Wτ' hargs hinps
  obtain ⟨es₀, hf₀, rfl⟩ := TShape.follow_subst_full hf
  have hl₀ : es₀.length = (indArgTys d T ls).length := (List.length_map ..).symm.trans hl
  rw [TShape.leafOf_subst, TShape.subst_subst']
  have := indLeaf_compat hT hls hlen hΘ' (Wτ'.comp hΘ' Wτ) Wτ'
    (fun e he => (TShape.follow_wf D₁.wf hf₀ e he).1)
    (fun e he => (TShape.follow_wf D₂.wf hf' e he).1) (ih path es₀ hf₀ hl₀)
    (D₂.fcI path' es' hf' hl') (D₁.leaf path es₀ hf₀ hl₀).2 (D₂.leaf path' es' hf' hl').2
    (by simpa [List.map_map, Function.comp_def, Entry.substT, subst_subst] using hargs)
    (by simpa [List.map_map, Function.comp_def, Entry.substT, TShape.subst_subst'] using hinps)
  simpa [TShape.subst_id'] using this

/-- A field-code witness indexed by the paths of a join; on the empty path, which is full only
for a type former without arguments, the join of both. -/
def mergeF (L : Nat) (f₁ f₂ : List Nat → TShape) : List Nat → TShape
  | [] => (f₁ []).join (f₂ [])
  | i :: is => if i < L then f₁ (i :: is) else f₂ ((i - L) :: is)

theorem IndData.join {Δ : List VExpr} (hΔ : ⊢ Δ) {s d t T} (hT : IndSpec s d t T)
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.uvars)
    {cs₁ cs₂ : TShape} {dom₁ fcs₁ dom₂ fcs₂ : List Nat → TShape}
    (D₁ : IndData Δ s d T ls cs₁ dom₁ fcs₁) (D₂ : IndData Δ s d T ls cs₂ dom₂ fcs₂)
    (hcc : cs₁.Compat Δ cs₂)
    (h0 : (indArgTys d T ls).length = 0 → ∃ f, f.WF Δ ∧
      Interp Δ (indArgTys d T ls).reverse (indFields T ls) (pathStage []) (pathVal []) f ∧
      (fcs₁ []).LE Δ f ∧ (fcs₂ []).LE Δ f) :
    IndData Δ s d T ls (cs₁.join cs₂)
      (mergeW (cs₁.lift (max cs₁.1 cs₂.1)).entries.length dom₁ dom₂)
      (mergeF (cs₁.lift (max cs₁.1 cs₂.1)).entries.length fcs₁ fcs₂) := by
  -- the empty path is full only when there are no arguments
  have hnil : (indArgTys d T ls).length = 0 →
      Interp Δ (indArgTys d T ls).reverse (indFields T ls) (pathStage []) (pathVal [])
        ((fcs₁ []).join (fcs₂ [])) ∧ ((fcs₁ []).join (fcs₂ [])).HasType Δ .type ∧
      ((cs₁.join cs₂).leafOf []).LE Δ
        (TShape.indAtomF s ls [] ((fcs₁ []).join (fcs₂ []))) := by
    intro hl
    have h0' : indArgTys d T ls = [] := List.eq_nil_of_length_eq_zero hl
    have hl' : ([] : List (Entry TShape)).length = (indArgTys d T ls).length := hl.symm
    obtain ⟨fc₁t, L₁⟩ := D₁.leaf [] [] rfl hl'
    obtain ⟨fc₂t, L₂⟩ := D₂.leaf [] [] rfl hl'
    obtain ⟨f, hwf, hfI, hf₁, hf₂⟩ := h0 hl
    have hc : (fcs₁ []).Compat Δ (fcs₂ []) := .of_common_upper hΔ hwf hf₁ hf₂
    have ⟨hl₁, hl₂⟩ := TShape.le_join hΔ hf₁.wf hf₂.wf hc
    have hl0 : IndLabelEq Δ s ls [] s ls [] :=
      hT.argsEq hls hlen ⟨by simp [h0'], by simp [h0'], by rw [h0']; exact .nil⟩
    refine ⟨hfI.mono hΔ (TShape.join_le hΔ hf₁ hf₂), fc₁t.join_sort' hΔ rfl fc₂t hc, ?_⟩
    simp only [TShape.leafOf, List.getLast?_nil, List.map_nil] at L₁ L₂ ⊢
    exact TShape.join_le hΔ (L₁.trans hΔ (TShape.indAtomF_le hΔ hl0 hl₁))
      (L₂.trans hΔ (TShape.indAtomF_le hΔ hl0 hl₂))
  have hleafJ {i is es} (hf : (cs₁.join cs₂).follow (i :: is) = some es) :
      ((cs₁.join cs₂).leafOf es = (cs₁.lift (max cs₁.1 cs₂.1)).leafOf es ∧
        i < (cs₁.lift (max cs₁.1 cs₂.1)).entries.length ∧
        (cs₁.lift (max cs₁.1 cs₂.1)).follow (i :: is) = some es) ∨
      ((cs₁.join cs₂).leafOf es = (cs₂.lift (max cs₁.1 cs₂.1)).leafOf es ∧
        (cs₁.lift (max cs₁.1 cs₂.1)).entries.length ≤ i ∧
        (cs₂.lift (max cs₁.1 cs₂.1)).follow ((i - (cs₁.lift (max cs₁.1 cs₂.1)).entries.length) ::
          is) = some es) := by
    have hne : es ≠ [] := by
      intro h; subst h; simp [TShape.follow] at hf
      split at hf <;> simp at hf
    rcases TShape.follow_join hcc hf with ⟨hi', hf'⟩ | ⟨hi', hf'⟩
    · exact .inl ⟨by rw [TShape.leafOf_ne_nil _ hne, TShape.leafOf_ne_nil _ hne], hi', hf'⟩
    · exact .inr ⟨by rw [TShape.leafOf_ne_nil _ hne, TShape.leafOf_ne_nil _ hne], hi', hf'⟩
  refine ⟨CurriedI.join (CurriedIOut.true (Ts := indArgTys d T ls)) hΔ (by simp) hcc D₁.wf D₂.wf
      D₁.curried D₂.curried, D₁.wf.join hΔ hcc D₂.wf, fun path pre e hf hl => ?_,
    fun path pre e hf hl => ?_, fun path es hf hl => ?_, fun path es hf hl => ?_⟩
  · cases path with
    | nil => simp [TShape.follow] at hf
    | cons i is =>
      rcases TShape.follow_join hcc hf with ⟨hi', hf'⟩ | ⟨hi', hf'⟩
      · simp only [mergeW, hi', if_true]; exact (D₁.lift_dom hΔ (Nat.le_max_left ..) hf' hl).1
      · simp only [mergeW, Nat.not_lt.2 hi', if_false]
        exact (D₂.lift_dom hΔ (Nat.le_max_right ..) hf' hl).1
  · cases path with
    | nil => simp [TShape.follow] at hf
    | cons i is =>
      rcases TShape.follow_join hcc hf with ⟨hi', hf'⟩ | ⟨hi', hf'⟩
      · simp only [mergeW, hi', if_true]; exact (D₁.lift_dom hΔ (Nat.le_max_left ..) hf' hl).2
      · simp only [mergeW, Nat.not_lt.2 hi', if_false]
        exact (D₂.lift_dom hΔ (Nat.le_max_right ..) hf' hl).2
  · cases path with
    | nil =>
      simp only [TShape.follow, Option.some.injEq] at hf; subst hf
      exact (hnil hl.symm).1
    | cons i is =>
      rcases TShape.follow_join hcc hf with ⟨hi', hf'⟩ | ⟨hi', hf'⟩
      · simp only [mergeF, hi', if_true]; exact (D₁.lift_full hΔ (Nat.le_max_left ..) hf' hl).1
      · simp only [mergeF, Nat.not_lt.2 hi', if_false]
        exact (D₂.lift_full hΔ (Nat.le_max_right ..) hf' hl).1
  · cases path with
    | nil =>
      simp only [TShape.follow, Option.some.injEq] at hf; subst hf
      exact (hnil hl.symm).2
    | cons i is =>
      rcases hleafJ hf with ⟨he, hi', hf'⟩ | ⟨he, hi', hf'⟩
      · simp only [mergeF, hi', if_true]; rw [he]
        exact (D₁.lift_full hΔ (Nat.le_max_left ..) hf' hl).2
      · simp only [mergeF, Nat.not_lt.2 hi', if_false]; rw [he]
        exact (D₂.lift_full hΔ (Nat.le_max_right ..) hf' hl).2

theorem dirAt_indConst {Δ Γ : List VExpr} {s : Name} {ls : List VLevel} {d t T}
    {cs : TShape} {dom fcs : List Nat → TShape} {σ ρ m} (hT : IndSpec s d t T)
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.uvars)
    (D : IndData Δ s d T ls cs dom fcs) (hle : m.LE Δ cs)
    (ih : ∀ path es, cs.follow path = some es → es.length = (indArgTys d T ls).length →
      SoundDirAt Δ (indArgTys d T ls).reverse (indFields T ls) (pathStage es) (pathVal es)
        (fcs path)) :
    SoundDirAt Δ Γ (.const s ls) σ ρ m := by
  intro Θ τ ρ' m₂ hΘ Wτ _ _ h₂
  have D₁ := D.subst hΘ Wτ
  have hle₁ := hle.subst hΘ Wτ
  have H₁ : Interp Θ Γ (.const s ls) (σ.comp τ) ρ' (m.subst τ) := D₁.interp hT hls hlen hle₁
  rcases Interp.indConst_data hT h₂ with hb | ⟨-, -, cs₂, dom₂, fcs₂, D₂, hle₂⟩
  · exact ⟨_, H₁.wf, H₁, .refl H₁.wf, TShape.bot_le' hb⟩
  have hcc := IndData.compat_subst hΘ Wτ hT hls hlen D D₂ ih
  have h0 : (indArgTys d T ls).length = 0 → ∃ f, f.WF Θ ∧
      Interp Θ (indArgTys d T ls).reverse (indFields T ls) (pathStage []) (pathVal []) f ∧
      ((fcs [] ).subst τ).LE Θ f ∧ (fcs₂ []).LE Θ f := by
    intro hl
    have h0' : indArgTys d T ls = [] := List.eq_nil_of_length_eq_zero hl
    have hl' : ([] : List (Entry TShape)).length = (indArgTys d T ls).length := hl.symm
    have F₂ := D₂.fcI [] [] rfl hl'
    have hst : (pathStage ([] : List (Entry TShape))).comp τ = pathStage [] := by
      simp [pathStage]
    rw [← hst] at F₂
    obtain ⟨f, hwf, hfI, h₁, h₂⟩ := ih [] [] rfl hl' hΘ Wτ (by rw [h0']; exact fun {_ _} h => nomatch h)
      (by rw [h0']; exact fun {_ _} h => nomatch h) F₂
    rw [hst] at hfI
    exact ⟨f, hwf, hfI, h₁, h₂⟩
  have D₃ := D₁.join hΘ hT hls hlen D₂ hcc h0
  have hwj := D₁.wf.join hΘ hcc D₂.wf
  have ⟨hl₁, hl₂⟩ := TShape.le_join hΘ D₁.wf D₂.wf hcc
  exact ⟨_, hwj, D₃.interp hT hls hlen (.refl hwj), hle₁.trans hΘ hl₁, hle₂.trans hΘ hl₂⟩

/-! ## Directedness of every typed term -/

/-- **Every approximant of a typed term is directed**, by induction on its derivation. -/
theorem Interp.dirAt {Δ : List VExpr} (hΔ : ⊢ Δ) {Γ t σ ρ m} (H : Interp Δ Γ t σ ρ m) :
    ∀ {T}, ⊢ Γ → Γ ⊢ t : T → SubstEq Δ σ σ Γ → SoundDirAt Δ Γ t σ ρ m := by
  induction H with
  | bot => intros; exact dirAt_bot
  | bvar hlk h => intros; exact dirAt_bvar hlk h
  | sort h => intros; exact dirAt_sort h
  | const hδ hi hb hc ha hat hs hle ihb iha =>
    intro T hΓ ht _
    obtain ⟨ci, hc', hls, hlen⟩ := VEnv.HasType.const_inv henv hΓ ht
    cases hc.symm.trans hc'
    have hbt := LModel.δ_typed' hδ hc hls hlen
    obtain ⟨_, hTt⟩ := VEnv.IsDefEq.isType henv (Γ := []) trivial hbt
    exact dirAt_const hδ hi hb hc ha hat hs hle hbt hTt (ihb trivial hbt .nil)
      (iha trivial hTt .nil)
  | @indConst ls _ _ _ _ _ d _ T cs _ fcs hT hls hlen h4 h5 h6 h7 h8 h9 h10 _ ihf =>
    intro _ _ _ _
    refine dirAt_indConst hT hls hlen ⟨h4, h5, h6, h7, h8, h9⟩ h10 fun path es hf hl => ?_
    obtain ⟨u, hF⟩ := hT.fields_typed hls (ls := ls)
    have hts : ArgsEq Δ (indArgTys d T ls) (es.map (·.tm)) (es.map (·.tm)) := by
      have : ArgsEq Δ ([] ++ (indArgTys d T ls).take es.length) ([] ++ es.map (·.tm))
          ([] ++ es.map (·.tm)) :=
        CurriedI.follow_argsEq' (hT.argTele hls) hΔ _ [] rfl ArgsEq.nil h5 h4 hf (Nat.le_of_eq hl)
      rwa [List.nil_append, List.nil_append, hl, List.take_of_length_le (Nat.le_refl _)] at this
    exact ihf path es hf hl (hT.argTele hls) hF hts.2.2
  | ctorConst hc hδ hi hls hlen hcs hw hd hs hdc hsc hle _ ihc =>
    intro _ _ _ _
    refine dirAt_ctorConst hc hδ hi hls hlen hcs hw hd hs hdc hsc (fun hn => ?_) hle
    obtain ⟨u, hres⟩ := hc.1.resTy hls hlen
    refine ihc [] [] rfl (by rw [hn]; rfl) (by rw [hn]; trivial) hres ?_
    rw [hn]; exact .nil
  | @recConst ls _ _ _ _ rn d j Tj cs dom dcod wq wc wfs hr hδ hi hls hlen h6 h7 h8 h9 h10 h11 h12
      h13 h14 _ ihl _ =>
    intro _ _ _ _
    refine dirAt_recConst hr hδ hi hls hlen ⟨h6, h7, h8, h9, h10, h11, h12, h13⟩ h14
      fun path es hf hl => ?_
    have hW := h10 path es hf hl
    obtain ⟨B, hB⟩ := hr.body' hls hW.1
    have hts : ArgsEq Δ (recArgTys d j Tj ls) (es.map (·.tm)) (es.map (·.tm)) := by
      have : ArgsEq Δ ([] ++ (recArgTys d j Tj ls).take es.length) ([] ++ es.map (·.tm))
          ([] ++ es.map (·.tm)) :=
        CurriedI.follow_argsEq' (hr.tele' hls) hΔ _ [] rfl ArgsEq.nil h7 h6 hf (Nat.le_of_eq hl)
      rwa [List.nil_append, List.nil_append, hl, List.take_of_length_le (Nat.le_refl _)] at this
    exact ihl path es hf hl (hr.ctx' hls hW.1) hB (hW.stage_substEq hr hls hΔ hts)
  | quotConst hq hls hu hc hw hle => intros; exact dirAt_quotConst hΔ hq hls hu hc hw hle
  | mkConst hq hls hu hcs hw hd hs hle _ =>
    intros; exact dirAt_mkConst hq hls hu hcs hw hd hs hle
  | @liftConst ls _ _ _ _ u v cs dom dcod wa hq hls hu hv h5 h6 h7 h8 h9 h10 h11 h12 h13 _ ihl _ =>
    intro _ _ _ _
    have hl : ∀ l ∈ ls, l.WF LModel.U := by subst hls; simp [hu, hv]
    refine dirAt_liftConst hq hls hu hv ⟨h5, h6, h7, h8, h9, h10, h11, h12⟩ h13
      fun path es hf hlen => ?_
    have hts : ArgsEq Δ (liftArgTys ls) (es.map (·.tm)) (es.map (·.tm)) := by
      have : ArgsEq Δ ([] ++ (liftArgTys ls).take es.length) ([] ++ es.map (·.tm))
          ([] ++ es.map (·.tm)) :=
        CurriedI.follow_argsEq' (hq.liftArgTele hl) hΔ _ [] rfl ArgsEq.nil h6 h5 hf
          (Nat.le_of_eq hlen)
      rwa [List.nil_append, List.nil_append, hlen, List.take_of_length_le (Nat.le_refl _)] at this
    exact ihl path es hf hlen (hq.quotCtxTele hls hl) (hq.body_typed hls hl)
      ((h9 path es hf hlen).stage_substEq hq hls hl hΔ hts
        fun x hx => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
          exact (TShape.follow_wf h6 hf e he).1)
  | app hF ha hev hle hst ihF iha =>
    intro T hΓ ht W
    obtain ⟨⟨_, _, hAF⟩, _, hAa⟩ := ht.app_regular hΓ (.inl rfl)
    exact dirAt_app hF ha hev hle hst (ihF hΓ hAF W) (iha hΓ hAa W)
  | lam hA hd hwf hNV hbody hle _ ihA ihbody =>
    intro T hΓ ht W
    obtain ⟨⟨u, hAty⟩, _, hb⟩ := ht.lam_regular hΓ (.inl rfl)
    have hΓA : ⊢ (_ :: _) := ⟨hΓ, _, hAty⟩
    exact dirAt_lam hΓ hAty hb W hA hd hwf hNV hbody hle (ihA hΓ hAty W)
      fun e he => ihbody e he hΓA hb (.cons W hAty (hwf.2.2.1.1 e he).2.1)
  | forallE hA hd hwf hNV hbody hle _ _ ihA ihbody =>
    intro T hΓ ht W
    obtain ⟨⟨u, hAty⟩, v, hB⟩ := ht.forallE_regular (.inl rfl)
    have hΓA : ⊢ (_ :: _) := ⟨hΓ, _, hAty⟩
    exact dirAt_forallE hΓ hAty hB W hA hd hwf hNV hbody hle (ihA hΓ hAty W)
      fun e he => ihbody e he hΓA hB (.cons W hAty (hwf.2.2.2.1.1 e he).2.1)
  | proj hx hy hc hle ih =>
    intro T hΓ ht W
    obtain ⟨_, hAe⟩ := ht.proj_regular hΓ (.inl rfl)
    exact dirAt_proj hx hy hc hle (ih hΓ hAe W)

theorem _root_.Lean4Lean.VEnv.IsDefEq.dir {Γ : List VExpr} {t t' A : VExpr}
    (hΓ : ⊢ Γ) (H : Γ ⊢ t ≡ t' : A) : SoundDir Γ t ∧ SoundDir Γ t' := by
  have key {t T} (ht : Γ ⊢ t : T) : SoundDir Γ t := by
    intro Δ σ ρ hΔ W hwρ m₁ m₂ h₁ h₂
    have := h₁.dirAt hΔ hΓ ht W hΔ (.id hΔ) (by simpa using Valuation.LE.refl hwρ) hwρ
      (by simpa using h₂)
    simpa using this
  exact ⟨key H.hasType.1, key H.hasType.2⟩

/-- **Every in-range slot of a typed substitution is directed.**  The
stage types the slot, so `IsDefEq.dir` applies.  Out of range there is
nothing to say and nothing asks, which is why none of the substitution
lemmas carries a directedness premise: the stage's typing is already on
all of them. -/
theorem SubstEq.dir {Γ Γ' : List VExpr} {θ : Subst} (hΓ' : ⊢ Γ')
    (Wθ : SubstEq Γ' θ θ Γ) {i A} (hlk : Lookup Γ i A) : SoundDir Γ' (θ i) :=
  ((Wθ.lookup hlk).dir hΓ').1

theorem Valuation.Approx.join {Δ Γ Γ' : List VExpr} {θ σ ρ ρ₁ ρ₂} (hΔ : ⊢ Δ)
    (W : SubstEq Δ σ σ Γ') (hwρ : WF Δ Γ' ρ) (hΓ' : ⊢ Γ')
    (Wθ : SubstEq Γ' θ θ Γ)
    (h₁ : Approx Δ Γ' Γ θ σ ρ ρ₁) (h₂ : Approx Δ Γ' Γ θ σ ρ ρ₂) :
    Approx Δ Γ' Γ θ σ ρ (ρ₁.join ρ₂) ∧
      LE Δ Γ ρ₁ (ρ₁.join ρ₂) ∧ LE Δ Γ ρ₂ (ρ₁.join ρ₂) := by
  have key {{i A}} (hlk : Lookup Γ i A) : Interp Δ Γ' (θ i) σ ρ ((ρ₁.join ρ₂) i) ∧
      TShape.LE Δ (ρ₁ i) ((ρ₁.join ρ₂) i) ∧ TShape.LE Δ (ρ₂ i) ((ρ₁.join ρ₂) i) := by
    obtain ⟨hc, hj⟩ := (Wθ.dir hΓ' hlk).join hΔ W hwρ (h₁ hlk) (h₂ hlk)
    obtain ⟨hl₁, hl₂⟩ := TShape.le_join hΔ (h₁ hlk).wf (h₂ hlk).wf hc
    exact ⟨hj, hl₁, hl₂⟩
  exact ⟨fun {_ _} hlk => (key hlk).1, fun {_ _} hlk => (key hlk).2.1,
    fun {_ _} hlk => (key hlk).2.2⟩

/-- And a list of them folds to one. -/
theorem Valuation.Approx.foldr {Δ Γ Γ' : List VExpr} {θ σ ρ} (hΔ : ⊢ Δ)
    (W : SubstEq Δ σ σ Γ') (hwρ : WF Δ Γ' ρ) (hΓ' : ⊢ Γ')
    (Wθ : SubstEq Γ' θ θ Γ) {l : List Valuation}
    (h : ∀ ρ' ∈ l, Approx Δ Γ' Γ θ σ ρ ρ') :
    Approx Δ Γ' Γ θ σ ρ (l.foldr Valuation.join Valuation.nil) ∧
      ∀ ρ' ∈ l, ρ'.LE Δ Γ (l.foldr .join .nil) := by
  induction l with | nil => exact ⟨nil, by simp⟩ | cons ρ₀ l ih
  obtain ⟨hrest, hle⟩ := ih (fun ρ' hρ' => h ρ' (by simp [hρ']))
  obtain ⟨hj, hl₁, hl₂⟩ := join hΔ W hwρ hΓ' Wθ (h ρ₀ (by simp)) hrest
  refine ⟨hj, fun ρ' hρ' => ?_⟩
  match List.mem_cons.1 hρ' with
  | .inl rfl => exact hl₁
  | .inr hm => exact fun {_ _} hlk => (hle ρ' hm hlk).trans hΔ (hl₂ hlk)

/-- Directedness over a list: finitely many approximants of one term have
one above them all.  `SoundDir.join` iterated, with `⊥` at the empty
list — what η needs, since the expansion's graph is finite.

Takes the term's typing rather than its directedness, so that callers
outside this file never have to name `SoundDir`. -/
theorem Interp.list_ub {Δ Γ : List VExpr} {t T σ ρ} (hΓ : ⊢ Γ) (ht : Γ ⊢ t : T)
    (hΔ : ⊢ Δ) (W : SubstEq Δ σ σ Γ) (hρ : ρ.WF Δ Γ)
    {α : Type} {ms : α → TShape} (l : List α) (hl : ∀ a ∈ l, Interp Δ Γ t σ ρ (ms a)) :
    ∃ s, s.WF Δ ∧ Interp Δ Γ t σ ρ s ∧ ∀ a ∈ l, (ms a).LE Δ s := by
  induction l with | nil => exact ⟨.bot, trivial, .bot, nofun⟩ | cons a l ih
  obtain ⟨s, hws, hs, hle⟩ := ih (fun b hb => hl b (.tail _ hb))
  have ha := hl a (.head _)
  obtain ⟨hc, hj⟩ := (ht.dir hΓ).1.join hΔ W hρ ha hs
  obtain ⟨hla, hls⟩ := TShape.le_join hΔ ha.wf hws hc
  refine ⟨_, ha.wf.join hΔ hc hws, hj, fun b hb => ?_⟩
  cases hb with
  | head => exact hla
  | tail _ hb => exact (hle b hb).trans hΔ hls
