import Lean4Lean.Theory.Typing.Labelled.Basic
import Lean4Lean.Theory.Quot

/-! # Quotients: telescopes, labels, and what the model reads off the environment

The quotient's four constants are declared at telescopes fixed by `addQuot` (`quotTy0`,
`mkTy0`, `liftTy0`, level-polymorphic in `param 0` and `param 1`). `QuotSpec` is what the model
reads off an environment that has them: the declarations, and that no other clause reads their
names. An application of `Quot` and one of `Quot.mk` are labelled by their levels and arguments,
compared along the telescope (`QuotLabelEq`, `MkLabelEq`), as a type former's are. -/

namespace Lean4Lean.Labelled
set_option linter.unusedSectionVars false
open VExpr

/-- `α : Sort u`, `r : α → α → Prop`. -/
def quotTy0 : List VExpr :=
  [.sort (.param 0), .forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))]

/-- `Quot.mk`'s arguments: `α`, `r`, `a : α`. -/
def mkTy0 : List VExpr := quotTy0 ++ [.bvar 1]

/-- `Quot.lift`'s respect hypothesis, `∀ a b, r a b → f a = f b`, under `α r β f`. -/
def liftH0 : VExpr :=
  .forallE (.bvar 3) <| .forallE (.bvar 4) <|
    .forallE (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0)) <|
      .appN (.const ``Eq [.param 1]) [.bvar 4, .app (.bvar 3) (.bvar 2), .app (.bvar 3) (.bvar 1)]

/-- `Quot.lift`'s arguments: `α r`, `β : Sort v`, `f : α → β`, `h`, `q : Quot r`. -/
def liftTy0 : List VExpr :=
  quotTy0 ++ [.sort (.param 1), .forallE (.bvar 2) (.bvar 1), liftH0,
    .appN (.const ``Quot [.param 0]) [.bvar 4, .bvar 3]]

/-- The binders of the quotient's rule: `Quot.lift`'s, with `a : α` for `q`. -/
def quotCtx0 : List VExpr := (liftTy0.take 5) ++ [.bvar 4]

theorem quotConst_type : quotConst = ⟨1, .foralls quotTy0 (.sort (.param 0))⟩ := rfl

theorem quotMkConst_type :
    quotMkConst = ⟨1, .foralls mkTy0 (.appN (.const ``Quot [.param 0]) [.bvar 2, .bvar 1])⟩ := rfl

theorem quotLiftConst_type : quotLiftConst = ⟨2, .foralls liftTy0 (.bvar 3)⟩ := rfl

theorem quotDefEq_eq : quotDefEq = {
    uvars := 2
    lhs := .lams quotCtx0 (.app (.appN (.const ``Quot.lift [.param 0, .param 1])
      [.bvar 5, .bvar 4, .bvar 3, .bvar 2, .bvar 1])
      (.appN (.const ``Quot.mk [.param 0]) [.bvar 5, .bvar 4, .bvar 0]))
    rhs := .lams quotCtx0 (.app (.bvar 2) (.bvar 0))
    type := .foralls quotCtx0 (.bvar 3) } := rfl

/-- The constants whose names the quotient's clauses read. -/
def quotNames : List Name := [``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind]

section
variable [LModel]

/-- **What the model reads off an environment with quotients**: the four declarations and the
quotient's rule, and that the names are neither in the unfolding table, nor type formers,
constructors or recursors. Every field is a fact about a well-formed environment that has run
`addQuot`. -/
structure QuotSpec : Prop where
  quotC : LModel.env.constants ``Quot = some quotConst
  mkC : LModel.env.constants ``Quot.mk = some quotMkConst
  liftC : LModel.env.constants ``Quot.lift = some quotLiftConst
  indC : LModel.env.constants ``Quot.ind = some quotIndConst
  defeq : LModel.env.defeqs quotDefEq
  δ : ∀ n ∈ quotNames, LModel.δ n = none
  inducts : ∀ n ∈ quotNames, LModel.env.inducts n = none
  notCtor : ∀ n ∈ quotNames, ∀ {d t T c}, ¬CtorSpec0 n d t T c
  notRec : ∀ n ∈ quotNames, ∀ {s d t j T}, LModel.env.inducts s = some (d, t) →
    d.allTypes[j]? = some T → d.recName j ≠ n

theorem foralls_tele0 {U' : Nat} {Ts : List VExpr} {B : VExpr}
    (h : LModel.env.IsType U' [] (.foralls Ts B)) : OnCtx Ts.reverse (LModel.env.IsType U') := by
  obtain ⟨_, h⟩ := h
  simpa using (foralls_isTele h).onCtx (Γ := []) trivial

namespace QuotSpec
variable (h : QuotSpec)
include h

theorem quotTele : OnCtx quotTy0.reverse (LModel.env.IsType 1) :=
  foralls_tele0 (henv.constWF h.quotC)

theorem mkTele : OnCtx mkTy0.reverse (LModel.env.IsType 1) :=
  foralls_tele0 (henv.constWF h.mkC)

theorem liftTele : OnCtx liftTy0.reverse (LModel.env.IsType 2) :=
  foralls_tele0 (henv.constWF h.liftC)

end QuotSpec

/-! ## Labels along a fixed telescope -/

/-- Equality of labels along the level-polymorphic telescope `T0`: equivalent levels, and
arguments related along it at the left levels. -/
def TeleLabelEq (T0 : List VExpr) (Δ : List VExpr) (ls : List VLevel) (as : List VExpr)
    (ls' : List VLevel) (as' : List VExpr) : Prop :=
  List.Forall₂ (· ≈ ·) ls ls' ∧ (∀ l ∈ ls, l.WF LModel.U) ∧ (∀ l ∈ ls', l.WF LModel.U) ∧
    as.length = T0.length ∧ as'.length = T0.length ∧
    SubstEq Δ (Subst.dflt.consList as) (Subst.dflt.consList as') (T0.map (·.instL ls)).reverse

namespace TeleLabelEq
variable {T0 Δ Θ : List VExpr} {ls ls' ls'' : List VLevel} {as as' as'' : List VExpr}

theorem refl_l (h : TeleLabelEq T0 Δ ls as ls' as') : TeleLabelEq T0 Δ ls as ls as :=
  let ⟨_, hls, _, ha, _, W⟩ := h
  ⟨forall₂_equiv_refl ls, hls, hls, ha, ha, W.left⟩

theorem symm' {U' : Nat} (hT : OnCtx T0.reverse (LModel.env.IsType U')) (hΔ : ⊢ Δ)
    (h : TeleLabelEq T0 Δ ls as ls' as') : TeleLabelEq T0 Δ ls' as' ls as := by
  obtain ⟨hl, hls, hls', ha, ha', W⟩ := h
  refine ⟨forall₂_equiv_symm hl, hls', hls, ha', ha, ?_⟩
  rw [← List.map_reverse] at W ⊢
  exact SubstEq.instL_congr hΔ hls hls' hl hT (W.symm hΔ)

theorem trans' {U' : Nat} (hT : OnCtx T0.reverse (LModel.env.IsType U')) (hΔ : ⊢ Δ)
    (h₁ : TeleLabelEq T0 Δ ls as ls' as') (h₂ : TeleLabelEq T0 Δ ls' as' ls'' as'') :
    TeleLabelEq T0 Δ ls as ls'' as'' := by
  obtain ⟨hl, hls, hls', ha, _, W⟩ := h₁
  obtain ⟨hl', -, hls'', -, ha'', W'⟩ := h₂
  refine ⟨forall₂_equiv_trans hl hl', hls, hls'', ha, ha'', ?_⟩
  rw [← List.map_reverse] at W W' ⊢
  exact W.trans hΔ (SubstEq.instL_congr hΔ hls' hls (forall₂_equiv_symm hl) hT W')

protected theorem subst (hΘ : ⊢ Θ) {τ : VExpr.Subst} (V : SubstEq Θ τ τ Δ)
    (h : TeleLabelEq T0 Δ ls as ls' as') :
    TeleLabelEq T0 Θ ls (as.map (·.subst τ)) ls' (as'.map (·.subst τ)) := by
  obtain ⟨hl, hls, hls', ha, ha', W⟩ := h
  refine ⟨hl, hls, hls', by simpa using ha, by simpa using ha', ?_⟩
  have := SubstEq.comp hΘ V W
  simpa [VExpr.Subst.consList_comp] using this

end TeleLabelEq

/-- **Equality of quotient-type labels.** -/
def QuotLabelEq (Δ : List VExpr) (ls : List VLevel) (as : List VExpr) (ls' : List VLevel)
    (as' : List VExpr) : Prop :=
  QuotSpec ∧ ls.length = 1 ∧ TeleLabelEq quotTy0 Δ ls as ls' as'

/-- **Equality of `Quot.mk` labels**: the levels, the type, the relation and the element. -/
def MkLabelEq (Δ : List VExpr) (ls : List VLevel) (as : List VExpr) (ls' : List VLevel)
    (as' : List VExpr) : Prop :=
  QuotSpec ∧ ls.length = 1 ∧ TeleLabelEq mkTy0 Δ ls as ls' as'

namespace QuotLabelEq
variable {Δ Θ : List VExpr} {ls ls' ls'' : List VLevel} {as as' as'' : List VExpr}

theorem refl_l (h : QuotLabelEq Δ ls as ls' as') : QuotLabelEq Δ ls as ls as :=
  ⟨h.1, h.2.1, h.2.2.refl_l⟩

protected theorem symm (hΔ : ⊢ Δ) (h : QuotLabelEq Δ ls as ls' as') :
    QuotLabelEq Δ ls' as' ls as :=
  ⟨h.1, (Lean4Lean.List.Forall₂.length_eq h.2.2.1).symm.trans h.2.1,
    h.2.2.symm' h.1.quotTele hΔ⟩

protected theorem trans (hΔ : ⊢ Δ) (h₁ : QuotLabelEq Δ ls as ls' as')
    (h₂ : QuotLabelEq Δ ls' as' ls'' as'') : QuotLabelEq Δ ls as ls'' as'' :=
  ⟨h₁.1, h₁.2.1, h₁.2.2.trans' h₁.1.quotTele hΔ h₂.2.2⟩

protected theorem subst (hΘ : ⊢ Θ) {τ : VExpr.Subst} (V : SubstEq Θ τ τ Δ)
    (h : QuotLabelEq Δ ls as ls' as') :
    QuotLabelEq Θ ls (as.map (·.subst τ)) ls' (as'.map (·.subst τ)) :=
  ⟨h.1, h.2.1, h.2.2.subst hΘ V⟩

end QuotLabelEq

namespace MkLabelEq
variable {Δ Θ : List VExpr} {ls ls' ls'' : List VLevel} {as as' as'' : List VExpr}

theorem refl_l (h : MkLabelEq Δ ls as ls' as') : MkLabelEq Δ ls as ls as :=
  ⟨h.1, h.2.1, h.2.2.refl_l⟩

protected theorem symm (hΔ : ⊢ Δ) (h : MkLabelEq Δ ls as ls' as') :
    MkLabelEq Δ ls' as' ls as :=
  ⟨h.1, (Lean4Lean.List.Forall₂.length_eq h.2.2.1).symm.trans h.2.1,
    h.2.2.symm' h.1.mkTele hΔ⟩

protected theorem trans (hΔ : ⊢ Δ) (h₁ : MkLabelEq Δ ls as ls' as')
    (h₂ : MkLabelEq Δ ls' as' ls'' as'') : MkLabelEq Δ ls as ls'' as'' :=
  ⟨h₁.1, h₁.2.1, h₁.2.2.trans' h₁.1.mkTele hΔ h₂.2.2⟩

protected theorem subst (hΘ : ⊢ Θ) {τ : VExpr.Subst} (V : SubstEq Θ τ τ Δ)
    (h : MkLabelEq Δ ls as ls' as') :
    MkLabelEq Θ ls (as.map (·.subst τ)) ls' (as'.map (·.subst τ)) :=
  ⟨h.1, h.2.1, h.2.2.subst hΘ V⟩

end MkLabelEq

/-- What a quotient-type label names: `T'` is, up to a chain, an application of `Quot` to levels
and arguments label-equal to the label's own. -/
def QuotNames (Δ : List VExpr) (T' : VExpr) (ls : List VLevel) (as : List VExpr) : Prop :=
  ∃ ls' as', QuotLabelEq Δ ls as ls' as' ∧
    (T' = .appN (.const ``Quot ls') as' ∨ TyEq Δ T' (.appN (.const ``Quot ls') as'))

namespace QuotNames
variable {Δ Θ : List VExpr}

theorem conv (h : QuotNames Δ T ls as) (hT : TyEq Δ T' T) : QuotNames Δ T' ls as :=
  let ⟨ls', as', hl, he⟩ := h
  ⟨ls', as', hl, .inr <| match he with | .inl e => e ▸ hT | .inr e => hT.trans e⟩

theorem mono (hΔ : ⊢ Δ) (hl : QuotLabelEq Δ ls₁ as₁ ls as) (h : QuotNames Δ T ls as) :
    QuotNames Δ T ls₁ as₁ := by
  obtain ⟨ls', as', hl', he⟩ := h
  exact ⟨ls', as', hl.trans hΔ hl', he⟩

protected theorem subst (hΘ : ⊢ Θ) {τ : VExpr.Subst} (V : SubstEq Θ τ τ Δ)
    (h : QuotNames Δ T ls as) : QuotNames Θ (T.subst τ) ls (as.map (·.subst τ)) := by
  obtain ⟨ls', as', hl, he⟩ := h
  refine ⟨ls', as'.map (·.subst τ), hl.subst hΘ V, ?_⟩
  rcases he with rfl | he
  · exact .inl (by simp [VExpr.subst_appN, VExpr.subst])
  · have := he.subst hΘ V
    rw [VExpr.subst_appN] at this
    exact .inr this

end QuotNames

end

end Lean4Lean.Labelled
