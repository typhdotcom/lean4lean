import Lean4Lean.Theory.Typing.Labelled.Soundness

/-!
# Inversion from soundness

Each principle is four steps: build a probe approximant of one side, move it to the other side
with `IsDefEq.sound` at the identity stage and the `⊥` valuation (`Adm.bot`), and read the head
or the label back off the order.

Π-injectivity comes out as `PiLabelEq`, whose components are `TyEq`: chains of single-sort
definitional equalities. `TyEq.collapse` turns a chain into one equation given sort uniqueness
(`SortUnique`), which the raw judgment does not supply and `Uniqueness` proves.
-/

namespace Lean4Lean.Labelled
set_option linter.unusedSectionVars false
open VExpr
variable [LModel] [LabelledSound]

/-- **Π-injectivity**, up to `TyEq`. -/
theorem forallE_inv {Γ : List VExpr} {A₀ B₀ A₁ B₁ S : VExpr} (hΓ : ⊢ Γ)
    (H : Γ ⊢ .forallE A₀ B₀ ≡ .forallE A₁ B₁ : S) : PiLabelEq Γ A₀ B₀ A₁ B₁ :=
  have ⟨_, hA₀⟩ := H.forallE_dom
  have ⟨_, hB₀⟩ := H.forallE_cod
  SoundEq.forallE_inv hΓ hA₀ hB₀ (H.sound hΓ).eq

/-- **Sort injectivity.** -/
theorem sort_inv {Γ : List VExpr} {u v : VLevel} {S : VExpr} (hΓ : ⊢ Γ)
    (H : Γ ⊢ .sort u ≡ .sort v : S) : u ≈ v :=
  (H.sound hΓ).eq.sort_inv hΓ

/-- **No confusion** between a sort and a Π. -/
theorem sort_forallE_inv {Γ : List VExpr} {u : VLevel} {A B S : VExpr} (hΓ : ⊢ Γ) :
    ¬Γ ⊢ .sort u ≡ .forallE A B : S := by
  intro H
  have h := ((H.sound hΓ).eq (.bot hΓ (.id hΓ))).1 .sort'
  rcases h.le_forallE with hb | ⟨n, d, g, hle⟩
  · cases hb
  cases hle.def_mp (Nat.zero_le _) (Nat.le_refl _)

theorem forallE_sort_inv {Γ : List VExpr} {u : VLevel} {A B S : VExpr} (hΓ : ⊢ Γ) :
    ¬Γ ⊢ .forallE A B ≡ .sort u : S := fun H => sort_forallE_inv hΓ H.symm

theorem IsDefEqU.forallE_inv {Γ : List VExpr} {A₀ B₀ A₁ B₁ : VExpr} (hΓ : ⊢ Γ)
    (H : LModel.env.IsDefEqU LModel.U Γ (.forallE A₀ B₀) (.forallE A₁ B₁)) :
    PiLabelEq Γ A₀ B₀ A₁ B₁ :=
  let ⟨_, H⟩ := H; Labelled.forallE_inv hΓ H

theorem IsDefEqU.sort_inv {Γ : List VExpr} {u v : VLevel} (hΓ : ⊢ Γ)
    (H : LModel.env.IsDefEqU LModel.U Γ (.sort u) (.sort v)) : u ≈ v :=
  let ⟨_, H⟩ := H; Labelled.sort_inv hΓ H

theorem IsDefEqU.sort_forallE_inv {Γ : List VExpr} {u : VLevel} {A B : VExpr} (hΓ : ⊢ Γ) :
    ¬LModel.env.IsDefEqU LModel.U Γ (.sort u) (.forallE A B) :=
  fun ⟨_, H⟩ => Labelled.sort_forallE_inv hΓ H

/-! ## Collapsing a label equality

A `TyEq` chain is one equation exactly when every type in it has a unique sort. -/

/-- Uniqueness of the sort of a type, in a context. -/
def SortUnique (Γ : List VExpr) : Prop :=
  ∀ {X u v}, Γ ⊢ X : .sort u → Γ ⊢ X : .sort v → u ≈ v

theorem TyEq.collapse {Γ : List VExpr} (hΓ : ⊢ Γ) (hU : SortUnique Γ) {A A' : VExpr}
    (h : TyEq Γ A A') {u : VLevel} (hA : Γ ⊢ A : .sort u) : Γ ⊢ A ≡ A' : .sort u := by
  induction h generalizing u with
  | step h =>
    exact .defeqDF (.sortDF (h.LsortWF hΓ) (hA.LsortWF hΓ) (hU h.hasType.1 hA)) h
  | trans _ _ ih1 ih2 =>
    have h1 := ih1 hA
    exact h1.trans (ih2 h1.hasType.2)

/-! ## The stratified form

`VEnv.Injective.forallE_inv_stratified` asks for the components' equations at the sorts their
stratified typings have. Π-injectivity gives the equations up to `TyEq`; with sort uniqueness in
the three contexts involved, the chains collapse and the typings move to the common sort. -/

theorem strat_forallE_inv {Γ : List VExpr} {A B V : VExpr} {b : Bool} {n : Nat}
    (H : LModel.env.HasTypeStratified LModel.U Γ (.forallE A B) V b n) :
    ∃ u v m, m < n ∧ LModel.env.HasTypeStratified LModel.U Γ A (.sort u) true m ∧
      LModel.env.HasTypeStratified LModel.U (A :: Γ) B (.sort v) true m := by
  generalize e : VExpr.forallE A B = t at H
  induction H with
  | forallE _ _ h1 h2 => cases e; exact ⟨_, _, _, Nat.lt_succ_self _, h1, h2⟩
  | base _ ih => exact ih e
  | defeq _ _ _ _ _ _ _ ih =>
    obtain ⟨u, v, m, hm, h1, h2⟩ := ih e
    exact ⟨u, v, m, Nat.lt_succ_of_lt hm, h1, h2⟩
  | _ => cases e

/-- A stratified typing at a sort moves to an equivalent sort, one level up. -/
theorem strat_sort_conv {Γ : List VExpr} {X : VExpr} {v v' : VLevel} {m : Nat}
    (hv : v.WF LModel.U) (hv' : v'.WF LModel.U) (e : v' ≈ v)
    (H : LModel.env.HasTypeStratified LModel.U Γ X (.sort v') true m) :
    LModel.env.HasTypeStratified LModel.U Γ X (.sort v) true (m+1) :=
  .defeq (u := .succ v') hv' (.sortDF hv' hv e) (.base (.sort' hv' hv' rfl))
    (.base (.sort' hv hv' (VLevel.equiv_def'.2 (VLevel.equiv_def'.1 e).symm))) H

theorem forallE_inv_stratified_of_sortUnique {Γ : List VExpr} {A B A' B' V V' : VExpr}
    {n n' : Nat} (hΓ : ⊢ Γ) (hU : SortUnique Γ) (hUA : SortUnique (A :: Γ))
    (hUA' : SortUnique (A' :: Γ))
    (h1 : LModel.env.IsDefEqU LModel.U Γ (.forallE A B) (.forallE A' B'))
    (h2 : LModel.env.HasTypeStratified LModel.U Γ (.forallE A B) V true n)
    (h3 : LModel.env.HasTypeStratified LModel.U Γ (.forallE A' B') V' true n') :
    (∃ u, Γ ⊢ A ≡ A' : .sort u ∧ LModel.env.HasTypeStratified LModel.U Γ A (.sort u) true n) ∧
    ∃ u, A :: Γ ⊢ B ≡ B' : .sort u ∧
      LModel.env.HasTypeStratified LModel.U (A :: Γ) B (.sort u) true n ∧
      LModel.env.HasTypeStratified LModel.U (A' :: Γ) B' (.sort u) true n' := by
  obtain ⟨hAA', hBB'⟩ := IsDefEqU.forallE_inv hΓ h1
  obtain ⟨u, v, m, hm, hA, hB⟩ := strat_forallE_inv h2
  obtain ⟨_, v', m', hm', _, hB'⟩ := strat_forallE_inv h3
  have hAeq := hAA'.collapse hΓ hU hA.hasType
  have hΓA : ⊢ A :: Γ := ⟨hΓ, _, hA.hasType⟩
  have hBeq := hBB'.collapse hΓA hUA hB.hasType
  have hBeq' : A' :: Γ ⊢ B ≡ B' : .sort v := hAeq.LdefeqDF_l hBeq
  have e : v' ≈ v := hUA' hB'.hasType hBeq'.hasType.2
  have hv := hBeq.LsortWF hΓA
  have hv' := hB'.hasType.LsortWF (show ⊢ A' :: Γ from ⟨hΓ, _, hAeq.hasType.2⟩)
  refine ⟨⟨u, hAeq, hA.mono (Nat.le_of_lt hm)⟩, v, hBeq, hB.mono (Nat.le_of_lt hm), ?_⟩
  exact (strat_sort_conv hv hv' e hB').mono hm'

end Lean4Lean.Labelled
