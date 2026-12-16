import Lean4Lean.Theory.Typing.Labelled.Inversion

/-!
# Unique typing

A `TyEq` chain is sound (`TyEq.sound`): `SoundEq` is type-agnostic and transitive, so a chain's
endpoints have the same approximants, and the inversions read off a single `SoundEq` invert whole
chains (`TyEq.sort_inv`, `TyEq.forallE_inv`). With those, two typings of a term have types joined
by a chain, by induction on the syntax-directed typing `HasTypeStrong` (`HasTypeStrong.uniq`).
Sorts are then unique, every chain collapses to one equation, and the stratified Π-inversion holds
without a uniqueness hypothesis.

The projection case compares two projections' types at chain-related inductive types, which needs
injectivity of the inductive type former. That is `ProjUnique`, a hypothesis here and discharged
in `IndInversion` (`ProjUnique.of_facts`).
-/

namespace Lean4Lean.Labelled
set_option linter.unusedSectionVars false
open VExpr
variable [LModel]

/-- **Projection types along a chain.** Two typings of one projection `.proj s k e`, at inductive
applications joined by a chain, give projection types joined by a chain. This is the only fact
about the environment unique typing needs; `ProjUnique.of_facts` proves it. -/
class ProjUnique : Prop where
  projTyEq : ∀ {Γ s d t T c k f ls ls' As As' I I' e u u'}, ⊢ Γ →
    LModel.env.inducts s = some (d, t) → d.types[t]? = some T → T.ctors = [c] →
    c.fields[k]? = some f →
    (∀ l ∈ ls, l.WF LModel.U) → ls.length = d.uvars →
    (∀ l ∈ ls', l.WF LModel.U) → ls'.length = d.uvars →
    As.length = d.params.length → I.length = T.indices.length →
    As'.length = d.params.length → I'.length = T.indices.length →
    d.ProjAllowed c ls k → d.ProjAllowed c ls' k →
    Γ ⊢ .appN (.const s ls) (As ++ I) : .sort u →
    Γ ⊢ .appN (.const s ls') (As' ++ I') : .sort u' →
    Γ ⊢ e : .appN (.const s ls) (As ++ I) →
    Γ ⊢ c.projType ls s k As e : .sort (f.level.inst ls) →
    Γ ⊢ c.projType ls' s k As' e : .sort (f.level.inst ls') →
    TyEq Γ (.appN (.const s ls) (As ++ I)) (.appN (.const s ls') (As' ++ I')) →
    TyEq Γ (c.projType ls s k As e) (c.projType ls' s k As' e)

/-- Without inductive types there is nothing to project. -/
theorem ProjUnique.of_inducts_none (h : ∀ s, LModel.env.inducts s = none) : ProjUnique :=
  ⟨fun _ hs => nomatch (h _).symm.trans hs⟩

/-! ## Chains are sound -/

section
variable [LabelledSound] {Γ : List VExpr}

theorem TyEq.sound (hΓ : ⊢ Γ) {A A' : VExpr} (h : TyEq Γ A A') : SoundEq Γ A A' := by
  induction h with
  | step h => exact (h.sound hΓ).eq
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem TyEq.sort_inv (hΓ : ⊢ Γ) {u v : VLevel} (h : TyEq Γ (.sort u) (.sort v)) : u ≈ v :=
  (h.sound hΓ).sort_inv hΓ

theorem TyEq.forallE_inv (hΓ : ⊢ Γ) {A B A' B' : VExpr}
    (h : TyEq Γ (.forallE A B) (.forallE A' B')) : PiLabelEq Γ A B A' B' := by
  obtain ⟨_, hT⟩ := h.isType_l
  have ⟨_, hA⟩ := hT.forallE_dom
  have ⟨_, hB⟩ := hT.forallE_cod
  exact SoundEq.forallE_inv hΓ hA hB (h.sound hΓ)

end

/-! ## Unique typing up to a chain -/

/-- A typing, unfolded to a syntax-directed one at a type the chain joins it to. -/
theorem HasTypeStrong.structural {Γ : List VExpr} (hΓ : ⊢ Γ) {e A : VExpr} {b : Bool}
    (H : LModel.env.HasTypeStrong LModel.U Γ e A b) :
    ∃ A', LModel.env.HasTypeStrong LModel.U Γ e A' false ∧ TyEq Γ A' A := by
  cases b
  · obtain ⟨_, h⟩ := VEnv.IsDefEq.LisType hΓ H.hasType
    exact ⟨_, H, .refl h⟩
  generalize hb : true = b at H
  induction H with cases hb
  | base h =>
    obtain ⟨_, h'⟩ := VEnv.IsDefEq.LisType hΓ h.hasType
    exact ⟨_, h, .refl h'⟩
  | defeq _ h2 _ _ _ _ _ ih =>
    obtain ⟨_, h, c⟩ := ih hΓ rfl
    exact ⟨_, h, c.trans (.step h2.defeq)⟩

theorem HasTypeStrong.uniq [LabelledSound] [ProjUnique] {Γ : List VExpr} (hΓ : ⊢ Γ)
    {e A B : VExpr} {b₁ b₂ : Bool}
    (H1 : LModel.env.HasTypeStrong LModel.U Γ e A b₁)
    (H2 : LModel.env.HasTypeStrong LModel.U Γ e B b₂) : TyEq Γ A B := by
  induction H1 generalizing B b₂ with
  | bvar a1 _ a3 =>
    obtain ⟨_, H2, t⟩ := HasTypeStrong.structural hΓ H2
    let .bvar b1 _ _ := H2; cases a1.uniq b1
    exact (TyEq.refl a3.hasType).trans t
  | sort' a1 a2 a3 =>
    obtain ⟨_, H2, t⟩ := HasTypeStrong.structural hΓ H2
    let .sort' _ b2 b3 := H2
    exact (TyEq.step (VEnv.IsDefEq.sortDF (l := .succ _) (l' := .succ _) a2 b2
      (VLevel.succ_congr (a3.symm.trans b3)))).trans t
  | const a1 _ _ _ _ a6 =>
    obtain ⟨_, H2, t⟩ := HasTypeStrong.structural hΓ H2
    let .const b1 _ _ _ _ _ := H2; cases a1.symm.trans b1
    exact (TyEq.refl a6.hasType).trans t
  | app _ _ _ _ _ _ a7 _ _ _ _ ih5 _ =>
    obtain ⟨_, H2, t⟩ := HasTypeStrong.structural hΓ H2
    let .app _ _ _ _ _ b6 _ _ := H2
    obtain ⟨-, hB⟩ := TyEq.forallE_inv hΓ (ih5 hΓ b6)
    exact (hB.inst0 hΓ a7.hasType).trans t
  | lam _ _ a3 _ _ _ _ _ ih3 =>
    obtain ⟨_, H2, t⟩ := HasTypeStrong.structural hΓ H2
    let .lam _ _ _ _ b5 _ := H2
    have hB := ih3 ⟨hΓ, _, a3.hasType⟩ b5
    exact (TyEq.forallE hB (.refl a3.hasType)).trans t
  | forallE a1 a2 a3 _ ih1 ih2 =>
    obtain ⟨_, H2, t⟩ := HasTypeStrong.structural hΓ H2
    let .forallE b1 b2 b3 b4 := H2
    have hΓ' : ⊢ _ :: _ := ⟨hΓ, _, a3.hasType⟩
    have e1 := TyEq.sort_inv hΓ (ih1 hΓ b3)
    have e2 := TyEq.sort_inv hΓ' (ih2 hΓ' b4)
    exact (TyEq.step (VEnv.IsDefEq.sortDF (l := .imax _ _) (l' := .imax _ _) ⟨a1, a2⟩ ⟨b1, b2⟩
      (VLevel.imax_congr e1 e2))).trans t
  | proj a1 a2 a3 a4 a5 a6 a7 a8 _ _ a11 a12 a13 a14 _ ih2 =>
    obtain ⟨_, H2, t⟩ := HasTypeStrong.structural hΓ H2
    let .proj b1 b2 b3 b4 b5 b6 b7 b8 _ _ b11 b12 b13 b14 := H2
    cases a1.symm.trans b1; cases a2.symm.trans b2
    cases (List.cons.inj (a3.symm.trans b3)).1; cases a4.symm.trans b4
    exact (ProjUnique.projTyEq hΓ a1 ((List.getOpt_eq_getElem? _ _).symm.trans a2) a3
      ((List.getOpt_eq_getElem? _ _).symm.trans a4) a5 a6 b5 b6 a7 a8 b7 b8 a11 b11 a12.hasType
      b12.hasType a13.hasType a14.hasType b14.hasType (ih2 hΓ b13)).trans t
  | base _ ih => exact ih hΓ H2
  | defeq _ a2 _ _ _ _ _ ih => exact (TyEq.step a2.defeq).symm.trans (ih hΓ H2)

section
variable [LabelledSound] [ProjUnique] {Γ : List VExpr}

/-- **Unique typing, up to a chain.** -/
theorem IsDefEq.uniq_tyEq (hΓ : ⊢ Γ) {e₁ e₂ e₃ A B : VExpr}
    (h1 : Γ ⊢ e₁ ≡ e₂ : A) (h2 : Γ ⊢ e₂ ≡ e₃ : B) : TyEq Γ A B :=
  HasTypeStrong.uniq hΓ (h1.strong henv hΓ).hasType'.2 (h2.strong henv hΓ).hasType'.1

/-- **Sort uniqueness.** -/
theorem sortUnique (hΓ : ⊢ Γ) : SortUnique Γ :=
  fun h1 h2 => (IsDefEq.uniq_tyEq hΓ h1 h2).sort_inv hΓ

/-- A chain is one equation, at the sort of either end. -/
theorem TyEq.collapse' (hΓ : ⊢ Γ) {A A' : VExpr} (h : TyEq Γ A A') : ∃ u, Γ ⊢ A ≡ A' : .sort u :=
  let ⟨_, hA⟩ := h.isType_l; ⟨_, h.collapse hΓ (sortUnique hΓ) hA⟩

/-- **Unique typing.** -/
theorem IsDefEq.uniq (hΓ : ⊢ Γ) {e₁ e₂ e₃ A B : VExpr}
    (h1 : Γ ⊢ e₁ ≡ e₂ : A) (h2 : Γ ⊢ e₂ ≡ e₃ : B) : ∃ u, Γ ⊢ A ≡ B : .sort u :=
  (IsDefEq.uniq_tyEq hΓ h1 h2).collapse' hΓ

/-- **Π-injectivity**, as single equations. -/
theorem forallE_inv_eq (hΓ : ⊢ Γ) {A B A' B' S : VExpr}
    (H : Γ ⊢ .forallE A B ≡ .forallE A' B' : S) :
    (∃ u, Γ ⊢ A ≡ A' : .sort u) ∧ ∃ v, A :: Γ ⊢ B ≡ B' : .sort v :=
  have ⟨hA, hB⟩ := forallE_inv hΓ H
  ⟨hA.collapse' hΓ, hB.collapse' (hA.ctxWF hΓ)⟩

theorem forallE_inv_stratified {A B A' B' V V' : VExpr} {n n' : Nat} (hΓ : ⊢ Γ)
    (h1 : LModel.env.IsDefEqU LModel.U Γ (.forallE A B) (.forallE A' B'))
    (h2 : LModel.env.HasTypeStratified LModel.U Γ (.forallE A B) V true n)
    (h3 : LModel.env.HasTypeStratified LModel.U Γ (.forallE A' B') V' true n') :
    (∃ u, Γ ⊢ A ≡ A' : .sort u ∧ LModel.env.HasTypeStratified LModel.U Γ A (.sort u) true n) ∧
    ∃ u, A :: Γ ⊢ B ≡ B' : .sort u ∧
      LModel.env.HasTypeStratified LModel.U (A :: Γ) B (.sort u) true n ∧
      LModel.env.HasTypeStratified LModel.U (A' :: Γ) B' (.sort u) true n' :=
  have ⟨_, _, _, _, hA, _⟩ := strat_forallE_inv h2
  have ⟨_, _, _, _, hA', _⟩ := strat_forallE_inv h3
  have hΓA : ⊢ A :: Γ := ⟨hΓ, _, hA.hasType⟩
  have hΓA' : ⊢ A' :: Γ := ⟨hΓ, _, hA'.hasType⟩
  forallE_inv_stratified_of_sortUnique hΓ (sortUnique hΓ) (sortUnique hΓA) (sortUnique hΓA')
    h1 h2 h3

end

end Lean4Lean.Labelled
