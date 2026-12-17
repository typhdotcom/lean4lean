import Lean4Lean.Theory.Typing.Telescope

/-!
# The labelled model: ambient data, universes, labels

The model is built over a fixed environment and level bound, carried as the class `LModel` so
that every definition below reads them by instance search. `LModel.δ` is the table of constants
the interpretation unfolds: a constant with `δ c = some b` is read as `b` at its levels, any
other constant has only the `⊥` approximant.

Labels are compared by `TyEq`, the closure of `∃ u, Δ ⊢ A ≡ A' : .sort u` under transitivity.
The raw judgment has no heterogeneous transitivity at sorts, so the single-step relation is not
transitive without sort uniqueness; the closure is what the order on shapes can be built on.
-/

namespace Lean4Lean.Labelled
open VExpr

class LModel where
  env : VEnv
  U : Nat
  ordered : env.Ordered
  δ : Name → Option VExpr
  /-- Every body in the unfolding table is what its constant unfolds to. -/
  δ_unfold : δ c = some b → ∃ ci, env.constants c = some ci ∧
    env.IsDefEq ci.uvars [] (.const c (VLevel.params ci.uvars)) b ci.type

scoped notation:65 Γ " ⊢ " e1 " ≡ " e2 " : " A:36 =>
  VEnv.IsDefEq LModel.env LModel.U Γ e1 e2 A
scoped notation:65 Γ " ⊢ " e1 " : " A:36 => VEnv.IsDefEq LModel.env LModel.U Γ e1 e1 A
scoped notation:65 "⊢ " Γ:36 => OnCtx Γ (VEnv.IsType LModel.env LModel.U)

/-! ## Universes -/

instance _root_.Lean4Lean.VLevel.setoid : Setoid VLevel :=
  ⟨(· ≈ ·), ⟨fun _ => VLevel.equiv_def'.2 rfl, fun h => VLevel.equiv_def'.2 h.symm,
    fun h1 h2 => VLevel.equiv_def'.2 (h1.trans h2)⟩⟩

/-- `l ≈ zero`, decided structurally. A parameter is not `zero`, since it may be assigned `1`. -/
def _root_.Lean4Lean.VLevel.isZero : VLevel → Bool
  | .zero => true
  | .succ _ => false
  | .max a b => a.isZero && b.isZero
  | .imax _ b => b.isZero
  | .param _ => false

theorem natMax_eq_zero {a b : Nat} : Nat.max a b = 0 ↔ a = 0 ∧ b = 0 := by
  show (if a ≤ b then b else a) = 0 ↔ _
  split
  · exact ⟨fun hb => ⟨Nat.eq_zero_of_le_zero (hb ▸ ‹a ≤ b›), hb⟩, fun h => h.2⟩
  · exact ⟨fun ha => ⟨ha, Nat.eq_zero_of_le_zero (ha ▸ Nat.le_of_lt (Nat.gt_of_not_le ‹¬a ≤ b›))⟩,
      fun h => h.1⟩

theorem natImax_eq_zero {a b : Nat} : Lean.Nat.imax a b = 0 ↔ b = 0 := by
  unfold Lean.Nat.imax
  split
  · exact ⟨fun _ => ‹b = 0›, fun _ => rfl⟩
  · exact ⟨fun h => (natMax_eq_zero.1 h).2, fun h => absurd h ‹¬b = 0›⟩

theorem getD_replicate_succ (i : Nat) : (List.replicate (i+1) 1).getD i 0 = 1 := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih

theorem _root_.Lean4Lean.VLevel.isZero_iff {l : VLevel} : l.isZero = true ↔ l ≈ .zero := by
  rw [VLevel.equiv_def]
  induction l with
  | zero => exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  | succ l =>
    refine ⟨fun h => (nomatch h), fun h => absurd (h []) (Nat.succ_ne_zero _)⟩
  | max a b iha ihb =>
    show (a.isZero && b.isZero) = true ↔ _
    rw [Bool.and_eq_true, iha, ihb]
    exact ⟨fun ⟨h₁, h₂⟩ ls => natMax_eq_zero.2 ⟨h₁ ls, h₂ ls⟩,
      fun h => ⟨fun ls => (natMax_eq_zero.1 (h ls)).1, fun ls => (natMax_eq_zero.1 (h ls)).2⟩⟩
  | imax a b _ ihb =>
    show b.isZero = true ↔ _
    rw [ihb]
    exact ⟨fun h ls => natImax_eq_zero.2 (h ls), fun h ls => natImax_eq_zero.1 (h ls)⟩
  | param i =>
    refine ⟨fun h => (nomatch h), fun h => ?_⟩
    have := h (List.replicate (i+1) 1)
    simp only [VLevel.eval, List.getOr_eq_getD, getD_replicate_succ] at this
    exact absurd this (by decide)

theorem _root_.Lean4Lean.VLevel.isZero_congr {a b : VLevel} (h : a ≈ b) : a.isZero = b.isZero :=
  Bool.eq_iff_iff.2 <| VLevel.isZero_iff.trans <|
    (show a ≈ .zero ↔ b ≈ .zero from
      ⟨fun h' => VLevel.equiv_def'.2 ((VLevel.equiv_def'.1 h).symm.trans h'),
       fun h' => VLevel.equiv_def'.2 ((VLevel.equiv_def'.1 h).trans h')⟩).trans VLevel.isZero_iff.symm

@[simp] theorem _root_.Lean4Lean.VLevel.isZero_imax {a b : VLevel} : (VLevel.imax a b).isZero = b.isZero := rfl

/-- A universe: a level up to `≈`. -/
def Univ := Quotient VLevel.setoid

namespace Univ

def mk (l : VLevel) : Univ := Quotient.mk _ l

theorem sound {a b : VLevel} (h : a ≈ b) : mk a = mk b := Quotient.sound h

theorem exact {a b : VLevel} (h : mk a = mk b) : a ≈ b := Quotient.exact h

theorem mk_eq_iff {a b : VLevel} : mk a = mk b ↔ a ≈ b := ⟨exact, sound⟩

/-- `true` outside `Prop`. -/
def rel : Univ → Bool := Quotient.lift (fun l => !l.isZero) fun _ _ h => by
  simp only [VLevel.isZero_congr h]

@[simp] theorem rel_mk {l : VLevel} : (mk l).rel = !l.isZero := rfl

abbrev type : Univ := mk (.succ .zero)
abbrev prop : Univ := mk .zero

end Univ

/-! ## The ambient judgment

Wrappers around the fork's lemmas for the raw judgment, at the model's environment. -/

section
variable [LModel]

abbrev henv : LModel.env.Ordered := LModel.ordered

abbrev SubstEq (Γ₀ : List VExpr) (σ σ' : VExpr.Subst) (Γ : List VExpr) : Prop :=
  VEnv.Ctx.SubstEq LModel.env LModel.U Γ₀ σ σ' Γ

namespace SubstEq
variable {Γ₀ Γ Θ Ξ Δ : List VExpr} {σ σ' τ υ υ' : VExpr.Subst}

theorem nil : SubstEq Γ₀ σ σ' [] := VEnv.Ctx.SubstEq.nil

theorem cons (W : SubstEq Γ₀ σ.tail σ'.tail Γ) (hA : Γ ⊢ A : .sort u)
    (h : Γ₀ ⊢ σ.head ≡ σ'.head : A.subst σ.tail) : SubstEq Γ₀ σ σ' (A :: Γ) :=
  VEnv.Ctx.SubstEq.cons W hA h

theorem left (W : SubstEq Γ₀ σ σ' Γ) : SubstEq Γ₀ σ σ Γ := VEnv.Ctx.SubstEq.left W

theorem wf (W : SubstEq Γ₀ σ σ' Γ) : ⊢ Γ := VEnv.Ctx.SubstEq.wf W

theorem lookup (W : SubstEq Γ₀ σ σ' Γ) (h : Lookup Γ i A) : Γ₀ ⊢ σ i ≡ σ' i : A.subst σ :=
  VEnv.Ctx.SubstEq.lookup W h

theorem skip (W : SubstEq Γ₀ σ σ' Γ) :
    SubstEq (B :: Γ₀) (σ.lift_r (.skip .refl)) (σ'.lift_r (.skip .refl)) Γ :=
  VEnv.Ctx.SubstEq.skip henv W

theorem lift (W : SubstEq Γ₀ σ σ' Γ) (hA : Γ ⊢ A : .sort u) :
    SubstEq (A.subst σ :: Γ₀) σ.lift σ'.lift (A :: Γ) := VEnv.Ctx.SubstEq.lift henv W hA

theorem lift_at (W : SubstEq Γ₀ σ σ' Γ) (hA : Γ ⊢ A : .sort u)
    (hAX : Γ₀ ⊢ A.subst σ ≡ X : .sort u) : SubstEq (X :: Γ₀) σ.lift σ'.lift (A :: Γ) :=
  VEnv.Ctx.SubstEq.lift_at henv W hA hAX

protected theorem id (hΓ : ⊢ Γ) : SubstEq Γ .id .id Γ := VEnv.Ctx.SubstEq.id henv hΓ

end SubstEq

variable {Γ Γ' Θ Δ : List VExpr}

theorem _root_.Lean4Lean.VEnv.IsDefEq.Lweak' (W : Ctx.Lift' l Γ Γ') (H : Γ ⊢ e1 ≡ e2 : A) :
    Γ' ⊢ e1.lift' l ≡ e2.lift' l : A.lift' l := VEnv.IsDefEq.weak' henv W H

theorem _root_.Lean4Lean.VEnv.IsDefEq.Lsubst' (hΘ : ⊢ Θ) (W : SubstEq Θ σ σ' Γ) (H : Γ ⊢ e1 ≡ e2 : A) :
    Θ ⊢ e1.subst σ ≡ e2.subst σ' : A.subst σ := H.substDF henv W.wf hΘ W

theorem _root_.Lean4Lean.VEnv.IsDefEq.Lsubst (hΘ : ⊢ Θ) (W : SubstEq Θ σ σ Γ) (H : Γ ⊢ e1 ≡ e2 : A) :
    Θ ⊢ e1.subst σ ≡ e2.subst σ : A.subst σ := H.Lsubst' hΘ W

theorem _root_.Lean4Lean.VEnv.IsDefEq.LisType (hΓ : ⊢ Γ) (H : Γ ⊢ e1 ≡ e2 : A) : ∃ u, Γ ⊢ A : .sort u :=
  H.isType henv hΓ

theorem _root_.Lean4Lean.VEnv.IsDefEq.LdefeqDF_l (h1 : Γ ⊢ A ≡ A' : .sort u) (h2 : A::Γ ⊢ e1 ≡ e2 : B) :
    A'::Γ ⊢ e1 ≡ e2 : B := h1.defeqDF_l henv h2

theorem _root_.Lean4Lean.VEnv.IsDefEq.Linst0 (_hΓ : ⊢ Γ) (h₀ : Γ ⊢ e₀ : A₀) (H : A₀::Γ ⊢ e1 ≡ e2 : A) :
    Γ ⊢ e1.inst e₀ ≡ e2.inst e₀ : A.inst e₀ := H.instN henv h₀ .zero

theorem _root_.Lean4Lean.VEnv.IsDefEq.LinstDF (hΓ : ⊢ Γ) (hf : A::Γ ⊢ f ≡ f' : B) (ha : Γ ⊢ a ≡ a' : A) :
    Γ ⊢ f.inst a ≡ f'.inst a' : B.inst a := VEnv.IsDefEq.instDF henv hΓ hf ha

theorem _root_.Lean4Lean.VEnv.IsDefEq.LsortWF (hΓ : ⊢ Γ) (H : Γ ⊢ e1 ≡ e2 : .sort u) : u.WF LModel.U := H.sort_r henv hΓ


theorem Lookup.Ltype (hΓ : ⊢ Γ) (h : Lookup Γ i A) : ∃ u, Γ ⊢ A : .sort u :=
  VEnv.IsType.lookup henv hΓ h

namespace SubstEq
variable {Γ₀ Γ Θ Ξ Δ : List VExpr} {σ σ' τ υ υ' : VExpr.Subst}

theorem comp (hΞ : ⊢ Ξ) (V : SubstEq Ξ υ υ Θ) (W : SubstEq Θ σ σ' Δ) :
    SubstEq Ξ (σ.comp υ) (σ'.comp υ) Δ := by
  induction W with | nil => exact .nil | cons _ hA hhead ih
  refine .cons ih hA ?_
  have h := hhead.Lsubst hΞ V
  rwa [subst_subst] at h

theorem comp' (hΞ : ⊢ Ξ) (V : SubstEq Ξ υ υ' Θ) (W : SubstEq Θ σ σ' Δ) :
    SubstEq Ξ (σ.comp υ) (σ'.comp υ') Δ := by
  induction W with | nil => exact .nil | cons _ hA hhead ih
  refine .cons ih hA ?_
  have h := hhead.Lsubst' hΞ V
  rwa [subst_subst] at h

/-- Restriction along a context lift. -/
theorem lift_l {l : Lift} {Γ Γ' : List VExpr} (WΓ : Ctx.Lift' l Γ Γ') (hΓ : ⊢ Γ)
    {σ σ₂ : VExpr.Subst} (W : SubstEq Δ σ σ₂ Γ') :
    SubstEq Δ (σ.lift_l l) (σ₂.lift_l l) Γ := by
  induction WΓ generalizing σ σ₂ with
  | refl => exact W
  | skip _ ih => cases W with | cons W' => exact ih hΓ W'
  | @cons l Γ₀ Γ₀' A _ ih
  obtain ⟨hΓ₀, u, hA⟩ := hΓ
  cases W with | cons W' _ hhead
  refine .cons (ih hΓ₀ W') hA ?_
  show _ ⊢ _ ≡ _ : A.subst (σ.tail.lift_l l)
  exact subst_lift' (e := A) (ρ := l) (σ := σ.tail) ▸ hhead

/-- Extension along a context lift. -/
theorem extend {l : Lift} {Γ Γ' : List VExpr} (WΓ : Ctx.Lift' l Γ Γ') {σ σ₂ : VExpr.Subst}
    (Wd : SubstEq Δ σ σ Γ') (W : SubstEq Δ (σ.lift_l l) σ₂ Γ) :
    ∃ σ₂', SubstEq Δ σ σ₂' Γ' ∧ σ₂'.lift_l l = σ₂ := by
  induction WΓ generalizing σ σ₂ with
  | refl => exact ⟨σ₂, W, rfl⟩
  | skip _ ih =>
    cases Wd with | cons Wd' hA hhead
    obtain ⟨σ₂', W', rfl⟩ := ih Wd' W
    exact ⟨σ₂'.cons σ.head, .cons W' hA hhead, rfl⟩
  | @cons l Γ₀ Γ₀' A _ ih
  cases Wd with | cons Wd' hA'
  cases W with | cons W' hA hhead
  obtain ⟨σ₂', W'', hσ⟩ := ih Wd' W'
  refine ⟨σ₂'.cons σ₂.head, .cons W'' hA' ?_, ?_⟩
  · show _ ⊢ _ ≡ _ : (A.lift' l).subst σ.tail
    exact (subst_lift' (e := A) (ρ := l) (σ := σ.tail)).symm ▸ hhead
  · funext i; cases i with | zero => rfl | succ i => exact congrFun hσ i

protected theorem trans (hΔ : ⊢ Δ) {σ₁ σ₂ σ₃ : VExpr.Subst}
    (W₁ : SubstEq Δ σ₁ σ₂ Γ) (W₂ : SubstEq Δ σ₂ σ₃ Γ) : SubstEq Δ σ₁ σ₃ Γ := by
  induction W₁ generalizing σ₃ with | nil => exact .nil | @cons _ _ _ A _ W₁' hA hhead ih
  cases W₂ with | cons W₂' _ hhead₂
  refine .cons (ih W₂') hA (hhead.trans ?_)
  exact (hA.Lsubst' hΔ W₁').symm.defeqDF hhead₂

end SubstEq

end

/-! ## Substitution algebra -/

abbrev _root_.Lean4Lean.VExpr.type : VExpr := .sort (.succ .zero)
abbrev _root_.Lean4Lean.VExpr.prop : VExpr := .sort .zero


theorem _root_.Lean4Lean.VExpr.Subst.comp_assoc {σ τ υ : VExpr.Subst} :
    (σ.comp τ).comp υ = σ.comp (τ.comp υ) := by
  funext i; exact subst_subst

@[simp] theorem _root_.Lean4Lean.VExpr.Subst.comp_id {σ : VExpr.Subst} : σ.comp .id = σ := by
  funext i; exact subst_id

@[simp] theorem _root_.Lean4Lean.VExpr.Subst.id_comp {σ : VExpr.Subst} :
    VExpr.Subst.id.comp σ = σ := by
  funext i; rfl

theorem _root_.Lean4Lean.VExpr.Subst.cons_comp {σ τ : VExpr.Subst} {e : VExpr} :
    (σ.cons e).comp τ = (σ.comp τ).cons (e.subst τ) := by
  funext i; cases i <;> rfl

theorem _root_.Lean4Lean.VExpr.Subst.lift_l_comp {σ τ : VExpr.Subst} {l : Lift} :
    (σ.comp τ).lift_l l = (σ.lift_l l).comp τ := rfl

@[simp] theorem _root_.Lean4Lean.VExpr.Subst.tail_cons {σ : VExpr.Subst} {e : VExpr} :
    (σ.cons e).tail = σ := rfl

theorem _root_.Lean4Lean.VExpr.Subst.lift_l_cons_l {l : Lift} {σ : VExpr.Subst} {e : VExpr} :
    (VExpr.Subst.lift_l l σ).cons e = VExpr.Subst.lift_l l.cons (σ.cons e) := by
  funext i; cases i <;> rfl

theorem _root_.Lean4Lean.VExpr.Subst.lift_comp_cons {θ σ : VExpr.Subst} {e : VExpr} :
    θ.lift.comp (σ.cons e) = (θ.comp σ).cons e := by
  funext i; cases i with | zero => rfl | succ i => exact lift_subst_cons

theorem _root_.Lean4Lean.VExpr.lift_inst (e : VExpr) : e.lift.inst e' = e := inst_lift ..

theorem _root_.Lean4Lean.VExpr.lift_lift' {A : VExpr} {l : Lift} :
    A.lift.lift' l.cons = (A.lift' l).lift := by
  rw [lift_eq_lift', lift_eq_lift', ← lift'_comp, ← lift'_comp]; simp

theorem _root_.Lean4Lean.VExpr.Subst.lift_eq_cons {σ : VExpr.Subst} :
    σ.lift = (σ.lift_r (.skip .refl)).cons (.bvar 0) := by
  funext i; cases i <;> simp [VExpr.Subst.lift, VExpr.Subst.cons, VExpr.Subst.lift_r,
    lift_eq_lift']

/-! ## Shallow inversion

From a definitional equality mentioning a former on either side, typings for its subterms. -/

section
variable [LModel]

theorem _root_.Lean4Lean.VEnv.IsDefEq.bvar_regular (hΓ : ⊢ Γ) (H : Γ ⊢ e ≡ e' : X)
    (h : e = .bvar i ∨ e' = .bvar i) : ∃ A, Lookup Γ i A := by
  rcases h with rfl | rfl
  · exact VEnv.HasType.bvar_inv henv hΓ H.hasType.1
  · exact VEnv.HasType.bvar_inv henv hΓ H.hasType.2

theorem _root_.Lean4Lean.VEnv.IsDefEq.app_regular (hΓ : ⊢ Γ) (H : Γ ⊢ e ≡ e' : X)
    (h : e = .app F a ∨ e' = .app F a) :
    (∃ A B, Γ ⊢ F : .forallE A B) ∧ ∃ A₀, Γ ⊢ a : A₀ := by
  have : ∃ V, Γ ⊢ .app F a : V := by
    rcases h with rfl | rfl
    · exact ⟨_, H.hasType.1⟩
    · exact ⟨_, H.hasType.2⟩
  obtain ⟨_, h⟩ := this
  obtain ⟨A, B, h1, h2⟩ := VEnv.HasType.app_inv henv hΓ h
  exact ⟨⟨A, B, h1⟩, A, h2⟩

theorem _root_.Lean4Lean.VEnv.IsDefEq.proj_regular (hΓ : ⊢ Γ) (H : Γ ⊢ e₀ ≡ e₀' : X)
    (h : e₀ = .proj s k e ∨ e₀' = .proj s k e) : ∃ A₀, Γ ⊢ e : A₀ := by
  have : ∃ V, Γ ⊢ .proj s k e : V := by
    rcases h with rfl | rfl
    · exact ⟨_, H.hasType.1⟩
    · exact ⟨_, H.hasType.2⟩
  obtain ⟨_, h⟩ := this
  obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, he, -⟩ := VEnv.HasType.proj_inv henv hΓ h
  exact ⟨_, he⟩

theorem _root_.Lean4Lean.VEnv.IsDefEq.lam_regular (hΓ : ⊢ Γ) (H : Γ ⊢ e ≡ e' : X)
    (h : e = .lam A b ∨ e' = .lam A b) :
    (∃ u, Γ ⊢ A : .sort u) ∧ ∃ B, A :: Γ ⊢ b : B := by
  have : ∃ V, Γ ⊢ .lam A b : V := by
    rcases h with rfl | rfl
    · exact ⟨_, H.hasType.1⟩
    · exact ⟨_, H.hasType.2⟩
  obtain ⟨_, h⟩ := this
  exact VEnv.HasType.lam_inv henv hΓ h

theorem _root_.Lean4Lean.VEnv.IsDefEq.forallE_regular (H : Γ ⊢ e ≡ e' : X)
    (h : e = .forallE A B ∨ e' = .forallE A B) :
    (∃ u, Γ ⊢ A : .sort u) ∧ ∃ v, A :: Γ ⊢ B : .sort v := by
  have : ∃ V, Γ ⊢ .forallE A B : V := by
    rcases h with rfl | rfl
    · exact ⟨_, H.hasType.1⟩
    · exact ⟨_, H.hasType.2⟩
  obtain ⟨_, h⟩ := this
  exact VEnv.HasType.forallE_inv henv h

theorem _root_.Lean4Lean.VEnv.IsDefEq.forallE_dom (H : Γ ⊢ .forallE A B ≡ e : X) :
    ∃ u, Γ ⊢ A : .sort u := (H.forallE_regular (.inl rfl)).1

theorem _root_.Lean4Lean.VEnv.IsDefEq.forallE_cod (H : Γ ⊢ .forallE A B ≡ e : X) :
    ∃ v, A :: Γ ⊢ B : .sort v := (H.forallE_regular (.inl rfl)).2

theorem _root_.Lean4Lean.VEnv.IsDefEq.ctx_id {Γ Γ' : List VExpr} (hΓ' : ⊢ Γ')
    (W : SubstEq Γ' .id .id Γ) {e₁ e₂ A : VExpr}
    (h : Γ ⊢ e₁ ≡ e₂ : A) : Γ' ⊢ e₁ ≡ e₂ : A := by simpa using h.Lsubst hΓ' W

end

/-! ## Labels -/

section
variable [LModel]

/-- Equality of type labels: the closure of single-sort definitional equality under
transitivity. -/
inductive TyEq (Δ : List VExpr) : VExpr → VExpr → Prop where
  | step : Δ ⊢ A ≡ A' : .sort u → TyEq Δ A A'
  | trans : TyEq Δ A A' → TyEq Δ A' A'' → TyEq Δ A A''

/-- Equality of term labels: `a` and `a'` are the same argument, at the same type. -/
def LabelEq (Δ : List VExpr) (A a A' a' : VExpr) : Prop := TyEq Δ A A' ∧ Δ ⊢ a ≡ a' : A

/-- Equality of Π labels `(A, B)`. Componentwise, which is a priori finer than an equality of
the two Π types; that the two agree is the inversion theorem. -/
def PiLabelEq (Δ : List VExpr) (A B A' B' : VExpr) : Prop := TyEq Δ A A' ∧ TyEq (A :: Δ) B B'

namespace TyEq
variable {Δ Θ : List VExpr}

theorem refl (hA : Δ ⊢ A : .sort u) : TyEq Δ A A := .step hA

protected theorem symm (h : TyEq Δ A A') : TyEq Δ A' A := by
  induction h with
  | step h => exact .step h.symm
  | trans _ _ ih1 ih2 => exact .trans ih2 ih1

theorem refl_l (h : TyEq Δ A A') : TyEq Δ A A := by
  induction h with
  | step h => exact .step h.hasType.1
  | trans _ _ ih => exact ih

theorem refl_r (h : TyEq Δ A A') : TyEq Δ A' A' := h.symm.refl_l

theorem isType_l (h : TyEq Δ A A') : ∃ u, Δ ⊢ A : .sort u := by
  induction h with
  | step h => exact ⟨_, h.hasType.1⟩
  | trans _ _ ih => exact ih

theorem isType_r (h : TyEq Δ A A') : ∃ u, Δ ⊢ A' : .sort u := h.symm.isType_l

theorem subst (hΘ : ⊢ Θ) (W : SubstEq Θ τ τ Δ) (h : TyEq Δ A A') :
    TyEq Θ (A.subst τ) (A'.subst τ) := by
  induction h with
  | step h => exact .step (h.Lsubst hΘ W)
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem weak' (W : Ctx.Lift' l Δ Θ) (h : TyEq Δ A A') : TyEq Θ (A.lift' l) (A'.lift' l) := by
  induction h with
  | step h => exact .step (h.Lweak' W)
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- **Retyping along the equation.** -/
theorem defeqDF (h : TyEq Δ A A') (H : Δ ⊢ a ≡ b : A) : Δ ⊢ a ≡ b : A' := by
  induction h with
  | step h => exact h.defeqDF H
  | trans _ _ ih1 ih2 => exact ih2 (ih1 H)

/-- Context conversion along a label equality. -/
theorem defeqDF_l (h : TyEq Δ A A') (H : A :: Δ ⊢ e1 ≡ e2 : B) : A' :: Δ ⊢ e1 ≡ e2 : B := by
  induction h generalizing e1 e2 B with
  | step h => exact h.LdefeqDF_l H
  | trans _ _ ih1 ih2 => exact ih2 (ih1 H)

theorem ctx (h : TyEq Δ A A') (H : TyEq (A :: Δ) B B') : TyEq (A' :: Δ) B B' := by
  induction H with
  | step H => exact .step (h.defeqDF_l H)
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem inst0 (hΔ : ⊢ Δ) (ha : Δ ⊢ a : A) (h : TyEq (A :: Δ) B B') :
    TyEq Δ (B.inst a) (B'.inst a) := by
  induction h with
  | step h => exact .step (VEnv.IsDefEq.Linst0 hΔ ha h)
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem ctxWF (hΔ : ⊢ Δ) (h : TyEq Δ A A') : ⊢ A :: Δ := ⟨hΔ, h.isType_l⟩

/-- The two components packaged as one equality of Π types. -/
theorem forallE (hB : TyEq (A :: Δ) B B') (hA : TyEq Δ A A') :
    TyEq Δ (.forallE A B) (.forallE A' B') := by
  have hB' : TyEq (A' :: Δ) B B' := hA.ctx hB
  refine .trans (A' := .forallE A' B) ?_ ?_
  · clear hB'
    induction hA generalizing B B' with
    | step h =>
      obtain ⟨v, hBB⟩ := hB.isType_l
      exact .step (.forallEDF h hBB)
    | trans h1 h2 ih1 ih2 => exact .trans (ih1 hB) (ih2 (h1.ctx hB))
  · obtain ⟨u, hA'⟩ := hA.isType_r
    clear hB hA
    induction hB' with
    | step h => exact .step (.forallEDF hA' h)
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2

end TyEq

namespace LabelEq
variable {Δ Θ : List VExpr}

theorem refl (hA : Δ ⊢ A : .sort u) (ha : Δ ⊢ a : A) : LabelEq Δ A a A a := ⟨.refl hA, ha⟩

protected theorem symm : LabelEq Δ A a A' a' → LabelEq Δ A' a' A a
  | ⟨h1, h2⟩ => ⟨h1.symm, h1.defeqDF h2.symm⟩

protected theorem trans : LabelEq Δ A a A' a' → LabelEq Δ A' a' A'' a'' → LabelEq Δ A a A'' a''
  | ⟨h1, h2⟩, ⟨h3, h4⟩ => ⟨h1.trans h3, h2.trans (h1.symm.defeqDF h4)⟩

theorem subst (hΘ : ⊢ Θ) (W : SubstEq Θ τ τ Δ) :
    LabelEq Δ A a A' a' → LabelEq Θ (A.subst τ) (a.subst τ) (A'.subst τ) (a'.subst τ)
  | ⟨h1, h2⟩ => ⟨h1.subst hΘ W, h2.Lsubst hΘ W⟩

theorem right : LabelEq Δ A a A' a' → LabelEq Δ A' a A' a'
  | ⟨h1, h2⟩ => ⟨h1.refl_r, h1.defeqDF h2⟩

/-- Move a same-type label equality along an equality of types. -/
theorem retype (hT : TyEq Δ A A') : LabelEq Δ A a A b → LabelEq Δ A' a A' b
  | ⟨_, h2⟩ => ⟨hT.refl_r, hT.defeqDF h2⟩

end LabelEq

namespace PiLabelEq
variable {Δ Θ : List VExpr}

/-- The label equality packaged as one equality of Π types. -/
theorem forallE (_ : ⊢ Δ) : PiLabelEq Δ A B A' B' → TyEq Δ (.forallE A B) (.forallE A' B')
  | ⟨h1, h2⟩ => h2.forallE h1

theorem refl (hA : Δ ⊢ A : .sort u) (hB : A :: Δ ⊢ B : .sort v) : PiLabelEq Δ A B A B :=
  ⟨.refl hA, .refl hB⟩

protected theorem symm (_ : ⊢ Δ) : PiLabelEq Δ A B A' B' → PiLabelEq Δ A' B' A B
  | ⟨h1, h2⟩ => ⟨h1.symm, h1.ctx h2.symm⟩

protected theorem trans (_ : ⊢ Δ) :
    PiLabelEq Δ A B A' B' → PiLabelEq Δ A' B' A'' B'' → PiLabelEq Δ A B A'' B''
  | ⟨h1, h2⟩, ⟨h3, h4⟩ => ⟨h1.trans h3, h2.trans (h1.symm.ctx h4)⟩

theorem subst (hΘ : ⊢ Θ) (W : SubstEq Θ τ τ Δ) :
    PiLabelEq Δ A B A' B' →
      PiLabelEq Θ (A.subst τ) (B.subst τ.lift) (A'.subst τ) (B'.subst τ.lift)
  | ⟨h1, h2⟩ =>
    have ⟨_, hA⟩ := h1.isType_l
    have hA' := hA.Lsubst hΘ W
    have hΘA : ⊢ A.subst τ :: Θ := ⟨hΘ, _, hA'⟩
    ⟨h1.subst hΘ W, h2.subst hΘA (W.lift hA)⟩

end PiLabelEq

/-- **A query term is stable at a label.** Reading the term at the stage and at any later stage
out of `Γ` gives two terms equal *at the label*, and this stays true under any substitution of
the ambient context. -/
def Stable (Δ Γ : List VExpr) (σ : VExpr.Subst) (a A : VExpr) : Prop :=
  ∀ ⦃Θ τ σ₂⦄, ⊢ Θ → SubstEq Θ τ τ Δ → SubstEq Θ (σ.comp τ) σ₂ Γ →
    Θ ⊢ a.subst (σ.comp τ) ≡ a.subst σ₂ : A.subst τ


namespace Stable
variable {Δ Γ Γ' Θ : List VExpr}

/-- The usual way to get one: the term is typed in `Γ`, and the label is that type at the
stage. -/
theorem of_typed (ha : Γ ⊢ a : A₀) (hTy : TyEq Δ A (A₀.subst σ)) : Stable Δ Γ σ a A := by
  intro Θ τ σ₂ hΘ V W
  have hT : TyEq Θ (A.subst τ) (A₀.subst (σ.comp τ)) := by
    have := hTy.subst hΘ V; rwa [subst_subst] at this
  exact hT.symm.defeqDF (ha.Lsubst' hΘ W)

/-- What the clauses use it for: the query term moves with the stage. -/
theorem move (hΔ : ⊢ Δ) (H : Stable Δ Γ σ a A) (W : SubstEq Δ σ σ₂ Γ) :
    Δ ⊢ a.subst σ ≡ a.subst σ₂ : A := by
  have h := H hΔ (.id hΔ) (σ₂ := σ₂) (by rwa [VExpr.Subst.comp_id])
  rwa [VExpr.Subst.comp_id, subst_id] at h

theorem retype (hTy : TyEq Δ A A') (H : Stable Δ Γ σ a A) : Stable Δ Γ σ a A' :=
  fun _ _ _ hΘ V W => (hTy.subst hΘ V).defeqDF (H hΘ V W)

protected theorem subst (V : SubstEq Θ τ₀ τ₀ Δ) (H : Stable Δ Γ σ a A) :
    Stable Θ Γ (σ.comp τ₀) a (A.subst τ₀) := by
  intro Ξ τ σ₂ hΞ V' W
  rw [VExpr.Subst.comp_assoc] at W
  have h := H hΞ (V'.comp' hΞ V) W
  rw [VExpr.Subst.comp_assoc, subst_subst]
  exact h

theorem ctx (W₀ : SubstEq Γ' .id .id Γ) (H : Stable Δ Γ σ a A) : Stable Δ Γ' σ a A := by
  intro Θ τ σ₂ hΘ V W
  have hW := W.comp' hΘ W₀
  rw [VExpr.Subst.id_comp, VExpr.Subst.id_comp] at hW
  exact H hΘ V hW

theorem stage (W₀ : SubstEq Δ σ σ₂ Γ) (H : Stable Δ Γ σ a A) : Stable Δ Γ σ₂ a A := by
  intro Θ τ σ₃ hΘ V W
  have hmid : SubstEq Θ (σ.comp τ) (σ₂.comp τ) Γ := V.comp' hΘ W₀
  exact (H hΘ V hmid).symm.trans (H hΘ V (hmid.trans hΘ W))

theorem weak' (hΓ : ⊢ Γ) (WΓ : Ctx.Lift' l Γ Γ')
    (H : Stable Δ Γ (σ'.lift_l l) a A) : Stable Δ Γ' σ' (a.lift' l) A := by
  intro Θ τ σ₂ hΘ V W
  have hW := W.lift_l WΓ hΓ
  rw [VExpr.Subst.lift_l_comp] at hW
  simp only [subst_lift', VExpr.Subst.lift_l_comp]
  exact H hΘ V hW

theorem unweak (WΓ : Ctx.Lift' l Γ Γ') (hd : SubstEq Δ σ' σ' Γ')
    (H : Stable Δ Γ' σ' (a.lift' l) A) : Stable Δ Γ (σ'.lift_l l) a A := by
  intro Θ τ σ₂ hΘ V W
  rw [VExpr.Subst.lift_l_comp.symm] at W
  obtain ⟨σ₂', W', rfl⟩ := (V.comp hΘ hd).extend WΓ W
  have h := H hΘ V W'
  rw [subst_lift', subst_lift'] at h
  rw [VExpr.Subst.lift_l_comp.symm]
  exact h

theorem substTerm (Wθ : SubstEq Γ' θ θ Γ) (H : Stable Δ Γ (θ.comp σ) a A) :
    Stable Δ Γ' σ (a.subst θ) A := by
  intro Θ τ σ₂ hΘ V W
  have hW : SubstEq Θ ((θ.comp σ).comp τ) (θ.comp σ₂) Γ := by
    rw [VExpr.Subst.comp_assoc]; exact W.comp' hΘ Wθ
  have h := H hΘ V hW
  rw [VExpr.Subst.comp_assoc] at h
  simp only [subst_subst]
  exact h

end Stable

end


/-! ## Inductive type formers

A type former has no unfolding: the model reads its telescope of parameters and indices off the
block the environment records for it (`IndSpec`), and labels an application of it by the head,
the levels and the arguments (`IndLabelEq`). -/

section
variable [LModel]

namespace SubstEq
variable {Δ Γ : List VExpr}

protected theorem symm (hΔ : ⊢ Δ) {σ σ' : VExpr.Subst} (W : SubstEq Δ σ σ' Γ) :
    SubstEq Δ σ' σ Γ := by
  induction W with | nil => exact .nil | cons W hA hh ih
  exact .cons ih hA ((hA.Lsubst' hΔ W).defeqDF hh.symm)

/-- A substitution along a context at levels `ls` is one along it at equivalent levels. -/
theorem instL_congr (hΔ : ⊢ Δ) {ls ls' : List VLevel} {U' : Nat}
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hls' : ∀ l ∈ ls', l.WF LModel.U)
    (heq : List.Forall₂ (· ≈ ·) ls ls') :
    ∀ {Γ : List VExpr} {σ σ'}, OnCtx Γ (LModel.env.IsType U') →
      SubstEq Δ σ σ' (Γ.map (·.instL ls)) → SubstEq Δ σ σ' (Γ.map (·.instL ls'))
  | [], _, _, _, _ => .nil
  | _ :: Γ, _, _, ⟨hΓ, _, hA⟩, W => by
    simp only [List.map_cons] at W
    obtain _ | ⟨W, _, ha⟩ := W
    have hd := (hA.instL_r henv hΓ hls hls' heq).substDF henv (hΓ.instL hls) hΔ W.left
    exact .cons (instL_congr hΔ hls hls' heq hΓ W) (hA.instL hls') (hd.defeqDF ha)

end SubstEq

omit [LModel] in
theorem forall₂_equiv_refl : ∀ ls : List VLevel, List.Forall₂ (· ≈ ·) ls ls
  | [] => .nil
  | _ :: ls => .cons (VLevel.equiv_def'.2 rfl) (forall₂_equiv_refl ls)

omit [LModel] in
theorem forall₂_equiv_symm : ∀ {ls ls' : List VLevel},
    List.Forall₂ (· ≈ ·) ls ls' → List.Forall₂ (· ≈ ·) ls' ls
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (VLevel.equiv_def'.2 (VLevel.equiv_def'.1 h).symm) (forall₂_equiv_symm t)

omit [LModel] in
theorem forall₂_equiv_trans : ∀ {ls ls' ls'' : List VLevel},
    List.Forall₂ (· ≈ ·) ls ls' → List.Forall₂ (· ≈ ·) ls' ls'' → List.Forall₂ (· ≈ ·) ls ls''
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h t, .cons h' t' =>
    .cons (VLevel.equiv_def'.2 ((VLevel.equiv_def'.1 h).trans (VLevel.equiv_def'.1 h')))
      (forall₂_equiv_trans t t')

/-- The parameters and indices of a type at levels `ls`, outermost first. -/
def indArgTys (d : VInductDecl) (T : VInductiveType) (ls : List VLevel) : List VExpr :=
  (d.params ++ T.indices).map (·.instL ls)

/-- The same as a context, innermost first: the context `VEnv.Injective.indApp_inv` relates
arguments along. -/
def indTele (d : VInductDecl) (T : VInductiveType) (ls : List VLevel) : List VExpr :=
  (d.params.map (·.instL ls) ++ T.indices.map (·.instL ls)).reverse

omit [LModel] in
theorem indTele_eq {d : VInductDecl} {T : VInductiveType} {ls : List VLevel} :
    indTele d T ls = (d.params ++ T.indices).reverse.map (·.instL ls) := by
  simp [indTele, List.map_reverse]

omit [LModel] in
@[simp] theorem length_indTele {d : VInductDecl} {T : VInductiveType} {ls : List VLevel} :
    (indTele d T ls).length = d.params.length + T.indices.length := by
  simp [indTele, Nat.add_comm]

omit [LModel] in
@[simp] theorem length_indArgTys {d : VInductDecl} {T : VInductiveType} {ls : List VLevel} :
    (indArgTys d T ls).length = d.params.length + T.indices.length := by simp [indArgTys]

/-- The type former's type, read as its telescope. -/
def indPi (d : VInductDecl) (T : VInductiveType) (ls : List VLevel) : VExpr :=
  .foralls (indArgTys d T ls) (.sort (d.level.inst ls))

instance List.decEqNil' {α : Type _} (l : List α) : Decidable (l = []) :=
  decidable_of_iff _ List.isEmpty_iff

omit [LModel] in
/-- A list has exactly one element or not, decided by its shape. -/
theorem single_or_not {α : Type _} : ∀ l : List α, (∃ c, l = [c]) ∨ ¬∃ c, l = [c]
  | [] => .inr fun ⟨_, h⟩ => nomatch h
  | [c] => .inl ⟨c, rfl⟩
  | _ :: _ :: _ => .inr fun ⟨_, h⟩ => nomatch h

/-- The fields of `T`'s constructor when it has exactly one, as a telescope ending in `Type` over
the parameters, weakened past the indices; `Type` otherwise. -/
def indFields0 (T : VInductiveType) : VExpr :=
  match T.ctors, T.indices with
  | [c], [] => VExpr.foralls (c.fields.map (·.type)) (.sort (.succ .zero))
  | [c], _ :: _ => (VExpr.foralls (c.fields.map (·.type)) (.sort (.succ .zero))).liftN T.indices.length
  | _, _ => .sort (.succ .zero)

/-- `indFields0` at levels `ls`. A type former's atom carries an approximant of it. -/
def indFields (T : VInductiveType) (ls : List VLevel) : VExpr := (indFields0 T).instL ls

/-- **What the model reads off the environment about a type former.** The environment records
`s` as the `t`th type `T` of the block `d`, declares it, and its declared type is its telescope of
parameters and indices ending in the block's sort; the fields of a single constructor form a
telescope over the parameters, each field's type a type of the field's own sort. Every field is a
fact about a well-formed environment (`VEnv.WF`); none is semantic. -/
structure IndSpec (s : Name) (d : VInductDecl) (t : Nat) (T : VInductiveType) : Prop where
  inducts : LModel.env.inducts s = some (d, t)
  type : d.types[t]? = some T
  const : LModel.env.constants s = some ⟨d.uvars, T.type⟩
  defeq : LModel.env.IsDefEqU d.uvars [] T.type (.foralls (d.params ++ T.indices) (.sort d.level))
  level : d.level.WF d.uvars
  fields : ∀ {c}, T.ctors = [c] →
    OnCtx (d.params ++ c.fields.map (·.type)).reverse (LModel.env.IsType d.uvars)
  fieldSorts : ∀ {c}, T.ctors = [c] → ∀ (k : Nat) (f : VField), c.fields[k]? = some f →
    LModel.env.HasType d.uvars (((c.fields.take k).map (·.type)).reverse ++ d.params.reverse)
      f.type (.sort f.level) ∧ f.level.WF d.uvars

theorem IndSpec.unique {s d t T d' t' T'} (h : IndSpec s d t T) (h' : IndSpec s d' t' T') :
    d = d' ∧ t = t' ∧ T = T' := by
  have e := h.inducts.symm.trans h'.inducts
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨rfl, rfl, Option.some.inj (h.type.symm.trans h'.type)⟩

theorem foralls_isTele {U : Nat} : ∀ {Γ As B V},
    LModel.env.HasType U Γ (.foralls As B) V → LModel.env.IsTele U Γ As
  | _, [], _, _, _ => .nil
  | _, _ :: _, _, _, h =>
    have ⟨hA, ⟨_, hB⟩⟩ := VEnv.HasType.forallE_inv henv h
    .cons hA (foralls_isTele hB)

/-- The telescope is well formed at the block's levels. -/
theorem IndSpec.tele0 {s d t T} (h : IndSpec s d t T) :
    OnCtx (d.params ++ T.indices).reverse (LModel.env.IsType d.uvars) := by
  obtain ⟨_, h⟩ := h.defeq
  simpa using (foralls_isTele h.hasType.2).onCtx (Γ := []) trivial

theorem IndSpec.tele {s d t T} (h : IndSpec s d t T) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) : ⊢ indTele d T ls := by
  rw [indTele_eq]; exact h.tele0.instL hls

omit [LModel] in
theorem instL_foralls' (ls : List VLevel) : ∀ (As : List VExpr) (B : VExpr),
    (VExpr.foralls As B).instL ls = .foralls (As.map (·.instL ls)) (B.instL ls)
  | [], _ => rfl
  | _ :: As, B => by simp [VExpr.instL, instL_foralls' ls As B]

/-- **Equality of inductive-application labels**: the same type former, equivalent levels, and
arguments related along its telescope at the left levels. -/
def IndLabelEq (Δ : List VExpr) (s : Name) (ls : List VLevel) (as : List VExpr)
    (s' : Name) (ls' : List VLevel) (as' : List VExpr) : Prop :=
  s = s' ∧ List.Forall₂ (· ≈ ·) ls ls' ∧ ∃ d t T, IndSpec s d t T ∧
    (∀ l ∈ ls, l.WF LModel.U) ∧ (∀ l ∈ ls', l.WF LModel.U) ∧ ls.length = d.uvars ∧
    as.length = d.params.length + T.indices.length ∧
    as'.length = d.params.length + T.indices.length ∧
    SubstEq Δ (Subst.dflt.consList as) (Subst.dflt.consList as') (indTele d T ls)

namespace IndLabelEq
variable {Δ Θ : List VExpr}

theorem refl_l (h : IndLabelEq Δ s ls as s' ls' as') : IndLabelEq Δ s ls as s ls as :=
  let ⟨_, _, d, t, T, hT, hls, _, hlen, ha, _, W⟩ := h
  ⟨rfl, forall₂_equiv_refl ls, d, t, T, hT, hls, hls, hlen, ha, ha, W.left⟩

protected theorem symm (hΔ : ⊢ Δ) (h : IndLabelEq Δ s ls as s' ls' as') :
    IndLabelEq Δ s' ls' as' s ls as := by
  obtain ⟨rfl, hl, d, t, T, hT, hls, hls', hlen, ha, ha', W⟩ := h
  refine ⟨rfl, forall₂_equiv_symm hl, d, t, T, hT, hls', hls,
    (Lean4Lean.List.Forall₂.length_eq hl).symm.trans hlen, ha', ha, ?_⟩
  have := SubstEq.instL_congr hΔ hls hls' hl hT.tele0 (by rw [← indTele_eq]; exact W.symm hΔ)
  rwa [← indTele_eq] at this

protected theorem trans (hΔ : ⊢ Δ) (h₁ : IndLabelEq Δ s ls as s' ls' as')
    (h₂ : IndLabelEq Δ s' ls' as' s'' ls'' as'') : IndLabelEq Δ s ls as s'' ls'' as'' := by
  obtain ⟨rfl, hl, d, t, T, hT, hls, hls', hlen, ha, ha', W⟩ := h₁
  obtain ⟨rfl, hl', d', t', T', hT', -, hls'', -, -, ha'', W'⟩ := h₂
  obtain ⟨rfl, rfl, rfl⟩ := hT.unique hT'
  refine ⟨rfl, forall₂_equiv_trans hl hl', d, t, T, hT, hls, hls'', hlen, ha, ha'', ?_⟩
  have := SubstEq.instL_congr hΔ hls' hls (forall₂_equiv_symm hl) hT.tele0
    (by rw [← indTele_eq]; exact W')
  rw [← indTele_eq] at this
  exact W.trans hΔ this

protected theorem subst (hΘ : ⊢ Θ) {τ : VExpr.Subst} (V : SubstEq Θ τ τ Δ)
    (h : IndLabelEq Δ s ls as s' ls' as') :
    IndLabelEq Θ s ls (as.map (·.subst τ)) s' ls' (as'.map (·.subst τ)) := by
  obtain ⟨rfl, hl, d, t, T, hT, hls, hls', hlen, ha, ha', W⟩ := h
  refine ⟨rfl, hl, d, t, T, hT, hls, hls', hlen, by simpa using ha, by simpa using ha', ?_⟩
  have := SubstEq.comp hΘ V W
  simpa [VExpr.Subst.consList_comp] using this

/-- The parameters of two label-equal inductive applications are related along the parameters,
at the left levels. -/
theorem params (h : IndLabelEq Δ s ls as s' ls' as') {d t T} (hT : IndSpec s d t T) :
    SubstEq Δ (Subst.dflt.consList (as.take d.params.length))
      (Subst.dflt.consList (as'.take d.params.length)) (d.params.map (·.instL ls)).reverse := by
  obtain ⟨rfl, -, d', t', T', hT', -, -, -, ha, ha', W⟩ := h
  obtain ⟨rfl, rfl, rfl⟩ := hT.unique hT'
  unfold indTele at W
  rw [← List.take_append_drop d.params.length as, ← List.take_append_drop d.params.length as',
    Subst.consList_append, Subst.consList_append, List.reverse_append] at W
  exact VEnv.Ctx.SubstEq.dropList (by simp; omega) (by simp; omega) W

end IndLabelEq

omit [LModel] in
theorem onCtx_append_right {P : List VExpr → VExpr → Prop} :
    ∀ {A B : List VExpr}, OnCtx (A ++ B) P → OnCtx B P
  | [], _, h => h
  | _ :: _, _, h => onCtx_append_right h.1

/-- The parameters' telescope is well formed at the block's levels. -/
theorem IndSpec.params_tele {s d t T} (h : IndSpec s d t T) :
    OnCtx d.params.reverse (LModel.env.IsType d.uvars) := by
  have := h.tele0
  rw [List.reverse_append] at this
  exact onCtx_append_right this

/-- What an inductive-application label names: `T'` is, up to a chain, an application of the head
to levels and arguments label-equal to the label's own. -/
def IndNames (Δ : List VExpr) (T' : VExpr) (s : Name) (ls : List VLevel) (as : List VExpr) :
    Prop :=
  ∃ ls' as', IndLabelEq Δ s ls as s ls' as' ∧
    (T' = .appN (.const s ls') as' ∨ TyEq Δ T' (.appN (.const s ls') as'))

namespace IndNames
variable {Δ Θ : List VExpr}

theorem conv (h : IndNames Δ T s ls as) (hT : TyEq Δ T' T) : IndNames Δ T' s ls as :=
  let ⟨ls', as', hl, he⟩ := h
  ⟨ls', as', hl, .inr <| match he with | .inl e => e ▸ hT | .inr e => hT.trans e⟩

theorem mono (hΔ : ⊢ Δ) (hl : IndLabelEq Δ s₁ ls₁ as₁ s ls as) (h : IndNames Δ T s ls as) :
    IndNames Δ T s₁ ls₁ as₁ := by
  obtain ⟨ls', as', hl', he⟩ := h
  cases hl.1
  exact ⟨ls', as', hl.trans hΔ hl', he⟩

protected theorem subst (hΘ : ⊢ Θ) {τ : VExpr.Subst} (V : SubstEq Θ τ τ Δ)
    (h : IndNames Δ T s ls as) : IndNames Θ (T.subst τ) s ls (as.map (·.subst τ)) := by
  obtain ⟨ls', as', hl, he⟩ := h
  refine ⟨ls', as'.map (·.subst τ), hl.subst hΘ V, ?_⟩
  rcases he with rfl | he
  · exact .inl (by simp [VExpr.subst_appN, VExpr.subst])
  · have := he.subst hΘ V
    rw [VExpr.subst_appN] at this
    exact .inr this

end IndNames

/-! ## Constructors

A constructor is read off the block that records its type (`CtorSpec`): its arguments are the
block's parameters followed by its fields, and its result is the type former at the parameters
and the constructor's indices. A constructor application is labelled by the constructor, the
levels, and the parameter and field labels, compared along that telescope (`CtorLabelEq`). -/

/-- A constructor's arguments at levels `ls`, parameters then fields, outermost first. -/
def ctorArgTys (d : VInductDecl) (c : VConstructor) (ls : List VLevel) : List VExpr :=
  (d.params ++ c.fields.map (·.type)).map (·.instL ls)

/-- The same as a context, innermost first. -/
def ctorTele (d : VInductDecl) (c : VConstructor) (ls : List VLevel) : List VExpr :=
  (ctorArgTys d c ls).reverse

/-- The type former's arguments at the constructor's result, under its parameters and fields. -/
def ctorResArgs (d : VInductDecl) (c : VConstructor) (ls : List VLevel) : List VExpr :=
  VExpr.bvars d.params.length c.fields.length ++ c.indices.map (·.instL ls)

/-- The constructor's type, read as its telescope. -/
def ctorPi (d : VInductDecl) (T : VInductiveType) (c : VConstructor) (ls : List VLevel) : VExpr :=
  .foralls (ctorArgTys d c ls) (.appN (.const T.name ls) (ctorResArgs d c ls))

omit [LModel] in
@[simp] theorem length_ctorArgTys {d : VInductDecl} {c : VConstructor} {ls : List VLevel} :
    (ctorArgTys d c ls).length = d.params.length + c.fields.length := by simp [ctorArgTys]

omit [LModel] in
@[simp] theorem length_ctorTele {d : VInductDecl} {c : VConstructor} {ls : List VLevel} :
    (ctorTele d c ls).length = d.params.length + c.fields.length := by simp [ctorTele]

/-- What the model reads off the environment about a constructor: it is a constructor of a type
the environment records, declared at its type, whose telescope of parameters and fields is well
formed and whose result's arguments are typed along the type former's telescope. -/
structure CtorSpec0 (cn : Name) (d : VInductDecl) (t : Nat) (T : VInductiveType)
    (c : VConstructor) : Prop where
  ind : IndSpec T.name d t T
  mem : c ∈ T.ctors
  name : c.name = cn
  const : LModel.env.constants cn = some ⟨d.uvars, c.type⟩
  tele : OnCtx (d.params ++ c.fields.map (·.type)).reverse (LModel.env.IsType d.uvars)
  indLen : c.indices.length = T.indices.length
  defeq : LModel.env.IsDefEqU d.uvars [] c.type
    (.foralls (d.params ++ c.fields.map (·.type))
      (.appN (.const T.name (VLevel.params d.uvars))
        (VExpr.bvars d.params.length c.fields.length ++ c.indices)))
  res : ∀ {ls : List VLevel}, (∀ l ∈ ls, l.WF LModel.U) → ls.length = d.uvars →
    SubstEq (ctorTele d c ls) (Subst.dflt.consList (ctorResArgs d c ls))
      (Subst.dflt.consList (ctorResArgs d c ls)) (indTele d T ls)
  resTy : ∀ {ls : List VLevel}, (∀ l ∈ ls, l.WF LModel.U) → ls.length = d.uvars →
    ∃ u, ctorTele d c ls ⊢ .appN (.const T.name ls) (ctorResArgs d c ls) : .sort u
  ctorTy : ∀ {ls : List VLevel}, (∀ l ∈ ls, l.WF LModel.U) → ls.length = d.uvars →
    ∃ u, [] ⊢ c.type.instL ls ≡ ctorPi d T c ls : .sort u

/-- `CtorSpec0`, at the only block that has a constructor of that name. -/
def CtorSpec (cn : Name) (d : VInductDecl) (t : Nat) (T : VInductiveType) (c : VConstructor) :
    Prop :=
  CtorSpec0 cn d t T c ∧
    ∀ {d' t' T' c'}, CtorSpec0 cn d' t' T' c' → d' = d ∧ t' = t ∧ T' = T ∧ c' = c

theorem CtorSpec.unique {cn d t T c d' t' T' c'} (h : CtorSpec cn d t T c)
    (h' : CtorSpec cn d' t' T' c') : d = d' ∧ t = t' ∧ T = T' ∧ c = c' :=
  let ⟨e1, e2, e3, e4⟩ := h.2 h'.1; ⟨e1.symm, e2.symm, e3.symm, e4.symm⟩

theorem CtorSpec.tele' {cn d t T c} (h : CtorSpec cn d t T c) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) : ⊢ ctorTele d c ls := by
  have := h.1.tele.instL hls
  simpa [ctorTele, ctorArgTys, List.map_reverse] using this

omit [LModel] in
theorem snoc_induction {α : Type _} {P : List α → Prop} (nil : P [])
    (snoc : ∀ l a, P l → P (l ++ [a])) (l : List α) : P l := by
  suffices h : ∀ l : List α, P l.reverse by simpa using h l.reverse
  intro l; induction l with
  | nil => exact nil
  | cons a l ih => simpa using snoc _ a ih

/-- The body of a nonempty telescope's type is a type. -/
theorem foralls_body_sort {U : Nat} : ∀ {Γ : List VExpr} {As : List VExpr} {B V : VExpr},
    LModel.env.HasType U Γ (.foralls As B) V → As ≠ [] →
      ∃ u, LModel.env.HasType U (As.reverse ++ Γ) B (.sort u)
  | _, [], _, _, _, h => absurd rfl h
  | Γ, A :: As, B, _, h, _ => by
    obtain ⟨_, ⟨v, hB⟩⟩ := VEnv.HasType.forallE_inv henv h
    cases As with
    | nil => exact ⟨v, by simpa using hB⟩
    | cons A' As' =>
      obtain ⟨u, hu⟩ := foralls_body_sort hB (List.cons_ne_nil _ _)
      exact ⟨u, by simpa using hu⟩

/-- A constructor's result is a type over its parameters and fields, at the block's own levels,
when there is something to bind. -/
theorem CtorSpec0.res_generic {cn d t T c} (h : CtorSpec0 cn d t T c)
    (hne : d.params ++ c.fields.map (·.type) ≠ []) :
    ∃ u, LModel.env.HasType d.uvars (d.params ++ c.fields.map (·.type)).reverse
      (.appN (.const T.name (VLevel.params d.uvars))
        (VExpr.bvars d.params.length c.fields.length ++ c.indices)) (.sort u) := by
  obtain ⟨_, hd⟩ := h.defeq
  simpa using foralls_body_sort hd.hasType.2 hne

/-- A substitution along an extension of a context, whose restriction moves along the context,
moves the same way. -/
theorem SubstEq.splice {Δ Γ : List VExpr} {σ₁ σ₂ : Subst} (W : SubstEq Δ σ₁ σ₂ Γ) :
    ∀ {Fs : List VExpr} {fl : List VExpr}, fl.length = Fs.length →
    SubstEq Δ (σ₁.consList fl) (σ₁.consList fl) (Fs.reverse ++ Γ) →
    SubstEq Δ (σ₁.consList fl) (σ₂.consList fl) (Fs.reverse ++ Γ) := by
  intro Fs
  induction Fs using snoc_induction with
  | nil =>
    intro fl hl _
    obtain rfl : fl = [] := List.eq_nil_of_length_eq_zero hl
    exact W
  | snoc Fs F ih =>
    intro fl hl Wf
    obtain ⟨fl, f, rfl⟩ : ∃ fl' f, fl = fl' ++ [f] := by
      cases fl using snoc_induction with
      | nil =>
        simp only [List.length_nil, List.length_append, List.length_singleton] at hl
        exact absurd hl.symm (Nat.succ_ne_zero _)
      | snoc fl' f => exact ⟨fl', f, rfl⟩
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hl
    rw [Subst.consList_concat] at Wf ⊢
    rw [Subst.consList_concat]
    simp only [List.reverse_append, List.reverse_singleton, 
      List.cons_append] at Wf ⊢
    obtain _ | ⟨W', hF, hf⟩ := Wf
    exact .cons (ih hl W') hF hf

/-- A constructor of a structure with eta: the only one of a type with no indices, in a block
whose constructors do not mention its types. -/
def IsEtaCtor (cn : Name) : Prop :=
  ∃ d t T c, CtorSpec cn d t T c ∧ T.ctors.length = 1 ∧ T.indices = [] ∧ d.isRec = false

/-- The type of the constructor `c`'s field after the fields `pre`, at levels `ls`, the parameters
`ps` and the labels `pre`. -/
def _root_.Lean4Lean.VConstructor.fieldTy (c : VConstructor) (ls : List VLevel)
    (ps pre : List VExpr) : VExpr :=
  (((c.fields[pre.length]?.map VField.type).getD default).instL ls).subst
    (Subst.dflt.consList (ps ++ pre))

/-- **Equality of constructor-application labels**: the same constructor, equivalent levels, and
parameter and field labels related along its telescope at the left levels. -/
def CtorLabelEq (Δ : List VExpr) (cn : Name) (ls : List VLevel) (ps fs : List VExpr)
    (cn' : Name) (ls' : List VLevel) (ps' fs' : List VExpr) : Prop :=
  cn = cn' ∧ List.Forall₂ (· ≈ ·) ls ls' ∧ ∃ d t T c, CtorSpec cn d t T c ∧
    (∀ l ∈ ls, l.WF LModel.U) ∧ (∀ l ∈ ls', l.WF LModel.U) ∧ ls.length = d.uvars ∧
    ps.length = d.params.length ∧ ps'.length = d.params.length ∧
    fs.length = c.fields.length ∧ fs'.length = c.fields.length ∧
    SubstEq Δ (Subst.dflt.consList (ps ++ fs)) (Subst.dflt.consList (ps' ++ fs')) (ctorTele d c ls)

omit [LModel] in
theorem ctorTele_eq {d : VInductDecl} {c : VConstructor} {ls : List VLevel} :
    ctorTele d c ls = (d.params ++ c.fields.map (·.type)).reverse.map (·.instL ls) := by
  simp [ctorTele, ctorArgTys, List.map_reverse]

namespace CtorLabelEq
variable {Δ Θ : List VExpr}

theorem refl_l (h : CtorLabelEq Δ cn ls ps fs cn' ls' ps' fs') :
    CtorLabelEq Δ cn ls ps fs cn ls ps fs :=
  let ⟨_, _, d, t, T, c, hc, hls, _, hlen, hp, _, hf, _, W⟩ := h
  ⟨rfl, forall₂_equiv_refl ls, d, t, T, c, hc, hls, hls, hlen, hp, hp, hf, hf, W.left⟩

protected theorem symm (hΔ : ⊢ Δ) (h : CtorLabelEq Δ cn ls ps fs cn' ls' ps' fs') :
    CtorLabelEq Δ cn' ls' ps' fs' cn ls ps fs := by
  obtain ⟨rfl, hl, d, t, T, c, hc, hls, hls', hlen, hp, hp', hf, hf', W⟩ := h
  refine ⟨rfl, forall₂_equiv_symm hl, d, t, T, c, hc, hls', hls,
    (Lean4Lean.List.Forall₂.length_eq hl).symm.trans hlen, hp', hp, hf', hf, ?_⟩
  have := SubstEq.instL_congr hΔ hls hls' hl hc.1.tele (by rw [← ctorTele_eq]; exact W.symm hΔ)
  rwa [← ctorTele_eq] at this

protected theorem trans (hΔ : ⊢ Δ) (h₁ : CtorLabelEq Δ cn ls ps fs cn' ls' ps' fs')
    (h₂ : CtorLabelEq Δ cn' ls' ps' fs' cn'' ls'' ps'' fs'') :
    CtorLabelEq Δ cn ls ps fs cn'' ls'' ps'' fs'' := by
  obtain ⟨rfl, hl, d, t, T, c, hc, hls, hls', hlen, hp, hp', hf, hf', W⟩ := h₁
  obtain ⟨rfl, hl', d', t', T', c', hc', -, hls'', -, -, hp'', -, hf'', W'⟩ := h₂
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hc.unique hc'
  refine ⟨rfl, forall₂_equiv_trans hl hl', d, t, T, c, hc, hls, hls'', hlen, hp, hp'', hf,
    hf'', ?_⟩
  have := SubstEq.instL_congr hΔ hls' hls (forall₂_equiv_symm hl) hc.1.tele
    (by rw [← ctorTele_eq]; exact W')
  rw [← ctorTele_eq] at this
  exact W.trans hΔ this

protected theorem subst (hΘ : ⊢ Θ) {τ : VExpr.Subst} (V : SubstEq Θ τ τ Δ)
    (h : CtorLabelEq Δ cn ls ps fs cn' ls' ps' fs') :
    CtorLabelEq Θ cn ls (ps.map (·.subst τ)) (fs.map (·.subst τ)) cn' ls'
      (ps'.map (·.subst τ)) (fs'.map (·.subst τ)) := by
  obtain ⟨rfl, hl, d, t, T, c, hc, hls, hls', hlen, hp, hp', hf, hf', W⟩ := h
  refine ⟨rfl, hl, d, t, T, c, hc, hls, hls', hlen, by simpa using hp, by simpa using hp',
    by simpa using hf, by simpa using hf', ?_⟩
  have := SubstEq.comp hΘ V W
  simpa [VExpr.Subst.consList_comp] using this

/-- The parameters of two label-equal constructor applications are related along the parameters,
at the left levels. -/
theorem params (h : CtorLabelEq Δ cn ls ps fs cn' ls' ps' fs') {d t T c}
    (hc : CtorSpec cn d t T c) :
    SubstEq Δ (Subst.dflt.consList ps) (Subst.dflt.consList ps')
      (d.params.map (·.instL ls)).reverse := by
  obtain ⟨rfl, -, d', t', T', c', hc', -, -, -, hp, hp', hf, hf', W⟩ := h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hc.unique hc'
  simp only [ctorTele, ctorArgTys, List.map_append, List.reverse_append] at W
  rw [Subst.consList_append, Subst.consList_append] at W
  exact VEnv.Ctx.SubstEq.dropList (by simp [hf]) (by simp [hf']) W

/-- Two label-equal constructor applications' `j`-th field labels are equal at the left field
type, and their `j`-th field types are equal types. -/
theorem field (hΔ : ⊢ Δ) (h : CtorLabelEq Δ cn ls ps fs cn' ls' ps' fs') {d t T c}
    (hc : CtorSpec cn d t T c) {j : Nat} {l l' : VExpr} (hl : fs[j]? = some l)
    (hl' : fs'[j]? = some l') :
    TyEq Δ (c.fieldTy ls ps (fs.take j)) (c.fieldTy ls' ps' (fs'.take j)) ∧
      Δ ⊢ l ≡ l' : c.fieldTy ls ps (fs.take j) := by
  obtain ⟨rfl, heq, d', t', T', c', hc', hls, hls', -, hp, hp', hf, hf', W⟩ := h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hc.unique hc'
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hl
  obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.1 hl'
  have hjF : j < (c.fields.map VField.type).length := by simp; omega
  have hsplit {α} (xs : List α) (hx : j < xs.length) :
      xs = (xs.take j ++ [xs[j]]) ++ xs.drop (j+1) := by
    rw [List.take_append_getElem hx, List.take_append_drop]
  have hT : (d.params ++ (c.fields.map VField.type)).reverse.map (·.instL ls) =
      (((c.fields.map VField.type).drop (j+1)).map (·.instL ls)).reverse ++
        ((c.fields.map VField.type)[j].instL ls :: ((d.params ++ (c.fields.map VField.type).take j).map (·.instL ls)).reverse) := by
    conv => lhs; rw [hsplit (c.fields.map VField.type) hjF]
    simp [List.map_reverse]
  rw [ctorTele_eq, hT, hsplit fs hj, hsplit fs' hj'] at W
  simp only [Subst.consList_append] at W
  have W₁ := VEnv.Ctx.SubstEq.dropList (as := fs.drop (j+1)) (as' := fs'.drop (j+1))
    (Bs := ((c.fields.map VField.type).drop (j+1)).map (·.instL ls)) (by simp; omega)
    (by simp; omega) W
  obtain _ | ⟨W₂, hA, hh⟩ := W₁
  replace W₂ : SubstEq Δ (Subst.dflt.consList (ps ++ fs.take j))
      (Subst.dflt.consList (ps' ++ fs'.take j))
      ((d.params ++ (c.fields.map VField.type).take j).map (·.instL ls)).reverse := by
    rw [Subst.consList_append, Subst.consList_append]; exact W₂
  replace hh : Δ ⊢ fs[j] ≡ fs'[j] :
      ((c.fields.map VField.type)[j].instL ls).subst (Subst.dflt.consList (ps ++ fs.take j)) := by
    rw [Subst.consList_append]; exact hh
  have hft (ls₀ : List VLevel) (ps₀ fs₀ : List VExpr) (hfs : j < fs₀.length) :
      c.fieldTy ls₀ ps₀ (fs₀.take j) =
        ((c.fields.map VField.type)[j].instL ls₀).subst (Subst.dflt.consList (ps₀ ++ fs₀.take j)) := by
    simp [VConstructor.fieldTy, Nat.min_eq_left (Nat.le_of_lt hfs),
      List.getElem?_eq_getElem (show j < c.fields.length by omega)]
  rw [hft ls ps fs hj, hft ls' ps' fs' hj']
  refine ⟨?_, hh⟩
  -- the generic typing of the `j`-th field type, over the parameters and earlier fields
  have hctx := hc.1.tele
  rw [hsplit (c.fields.map VField.type) hjF, ← List.append_assoc, List.reverse_append] at hctx
  have hctx' := onCtx_append_right hctx
  have hrev : (d.params ++ ((c.fields.map VField.type).take j ++
      [(c.fields.map VField.type)[j]])).reverse = (c.fields.map VField.type)[j] ::
        (d.params ++ (c.fields.map VField.type).take j).reverse := by simp
  rw [hrev] at hctx'
  obtain ⟨hctx₀, u, hG⟩ := hctx'
  have H := hG.instL_r henv hctx₀ hls hls' heq
  rw [List.map_reverse] at H
  have hΓ : ⊢ ((d.params ++ (c.fields.map VField.type).take j).map (·.instL ls)).reverse := by
    have := hctx₀.instL hls; rw [List.map_reverse] at this; exact this
  have H₁ := (hA.substDF henv hΓ hΔ W₂)
  have H₂ := H.substDF henv hΓ hΔ (W₂.symm hΔ).left
  exact .trans (.step H₁) (.step (u := u.inst ls) H₂)

end CtorLabelEq

end

/-! ## Projections of a structure, along its whole field telescope -/

theorem projs_concat {s : Name} {e : VExpr} (k : Nat) :
    VExpr.projs s (k + 1) e = VExpr.projs s k e ++ [.proj s k e] := by
  simp [VExpr.projs, List.range_succ]

section
variable [LModel] {s : Name} {d : VInductDecl} {t : Nat} {T : VInductiveType} {c : VConstructor}
  (hT : IndSpec s d t T) (h1 : T.ctors = [c])
  {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF LModel.U)
include hT h1 hls

/-- The field telescope's `j`th entry, over the parameters and the earlier fields, at levels
`ls`. -/
theorem IndSpec.field_entry {j : Nat} {f : VField} (hf : c.fields[j]? = some f) :
    ((c.fields.take j).map (·.type.instL ls)).reverse ++ (d.params.map (·.instL ls)).reverse ⊢
      f.type.instL ls : .sort (f.level.inst ls) := by
  have := ((hT.fieldSorts h1 j f hf).1).instL hls
  simpa [List.map_reverse, List.map_map, Function.comp_def, VExpr.instL, VEnv.HasType] using this

theorem IndSpec.field_ctx (j : Nat) :
    ⊢ ((c.fields.take j).map (·.type.instL ls)).reverse ++ (d.params.map (·.instL ls)).reverse := by
  have h0 := (hT.fields h1).instL hls
  have e : (d.params ++ c.fields.map (·.type)) = (d.params ++ (c.fields.take j).map (·.type)) ++
      (c.fields.drop j).map (·.type) := by
    rw [List.append_assoc, ← List.map_append, List.take_append_drop]
  rw [e, List.reverse_append, List.map_append] at h0
  have := onCtx_append_right h0
  simpa [List.map_reverse, List.map_map, Function.comp_def, List.reverse_append] using this

/-- **Projections of definitionally equal terms of a structure are definitionally equal, and so
are their types**, when every projection up to the `k`th is allowed. -/
theorem IndSpec.projCongr (hlen : ls.length = d.uvars) {Γ : List VExpr}
    (hΓ : ⊢ Γ) {x x' : VExpr} {u : VLevel} {As Is : List VExpr} (hA : As.length = d.params.length)
    (hIs : Is.length = T.indices.length)
    (W : SubstEq Γ (Subst.dflt.consList As) (Subst.dflt.consList As)
      (d.params.map (·.instL ls)).reverse)
    (hS : Γ ⊢ .appN (.const s ls) (As ++ Is) : .sort u)
    (hx : Γ ⊢ x ≡ x' : .appN (.const s ls) (As ++ Is)) :
    ∀ k (f : VField), c.fields[k]? = some f → (∀ j ≤ k, d.ProjAllowed c ls j) →
      Γ ⊢ c.projType ls s k As x ≡ c.projType ls s k As x' : .sort (f.level.inst ls) ∧
      Γ ⊢ .proj s k x ≡ .proj s k x' : c.projType ls s k As x := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
  intro f hf hP
  have hk : k < c.fields.length := (List.getElem?_eq_some_iff.1 hf).1
  -- the parameters and earlier projections, along the telescope
  have key : ∀ j ≤ k, SubstEq Γ (Subst.dflt.consList (As ++ VExpr.projs s j x))
      (Subst.dflt.consList (As ++ VExpr.projs s j x'))
      (((c.fields.take j).map (·.type.instL ls)).reverse ++ (d.params.map (·.instL ls)).reverse) := by
    intro j
    induction j with
    | zero => intro _; simpa [VExpr.projs] using W
    | succ j ihj =>
      intro hj
      have hjf : j < c.fields.length := by omega
      have hfj : c.fields[j]? = some c.fields[j] := List.getElem?_eq_getElem hjf
      have Wj := ihj (by omega)
      have H := (ih j (by omega) _ hfj fun i hi => hP i (by omega)).2
      rw [projs_concat, projs_concat, ← List.append_assoc, ← List.append_assoc,
        Subst.consList_concat, Subst.consList_concat]
      rw [List.take_add_one, List.getElem?_eq_getElem hjf]
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil,
        List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append]
      refine .cons (u := c.fields[j].level.inst ls) Wj
        (by simpa [List.map_map, Function.comp_def] using hT.field_entry h1 hls hfj) ?_
      simpa [VConstructor.projType, List.getOpt_eq_getElem?, hfj] using H
  have Wk := key k (Nat.le_refl _)
  have hFk := hT.field_entry h1 hls hf
  have H := hFk.substDF henv (hT.field_ctx h1 hls k) hΓ Wk
  have hPT : Γ ⊢ c.projType ls s k As x ≡ c.projType ls s k As x' : .sort (f.level.inst ls) := by
    simpa [VConstructor.projType, List.getOpt_eq_getElem?, hf] using H
  refine ⟨hPT, ?_⟩
  exact .projDF hT.inducts (by rw [List.getOpt_eq_getElem?]; exact hT.type) h1
    (by rw [List.getOpt_eq_getElem?]; exact hf) hls hlen hA hIs hA hIs hS hx (hP k (Nat.le_refl _)) hPT

/-- **Projections that are labels make the projection type the field type**: when the first `k`
projections of `X` are the labels `fl` at their field types, the parameters and those projections
move along the field telescope to the parameters and labels. -/
theorem IndSpec.projs_fields {Γ : List VExpr} (hΓ : ⊢ Γ) {X : VExpr} {As fl : List VExpr}
    (W : SubstEq Γ (Subst.dflt.consList As) (Subst.dflt.consList As)
      (d.params.map (·.instL ls)).reverse) :
    ∀ k, k ≤ c.fields.length → (∀ j < k, ∃ l, fl[j]? = some l ∧
      Γ ⊢ .proj s j X ≡ l : c.fieldTy ls As (fl.take j)) →
    SubstEq Γ (Subst.dflt.consList (As ++ VExpr.projs s k X)) (Subst.dflt.consList (As ++ fl.take k))
      (((c.fields.take k).map (·.type.instL ls)).reverse ++ (d.params.map (·.instL ls)).reverse)
  | 0, _, _ => by simpa [VExpr.projs] using W
  | k+1, hk, hP => by
    have Wk := IndSpec.projs_fields hΓ W k (by omega) fun j hj => hP j (by omega)
    obtain ⟨l, hl, H⟩ := hP k (by omega)
    have hkf : k < c.fields.length := by omega
    have hfk : c.fields[k]? = some c.fields[k] := List.getElem?_eq_getElem hkf
    have hE := hT.field_entry h1 hls hfk
    have HT := hE.substDF henv (hT.field_ctx h1 hls k) hΓ Wk
    have hkl : k ≤ fl.length := (Nat.le_of_lt (List.getElem?_eq_some_iff.1 hl).1)
    simp only [VConstructor.fieldTy, List.length_take, Nat.min_eq_left hkl, hfk,
      Option.map_some, Option.getD_some] at H
    rw [projs_concat, ← List.append_assoc, Subst.consList_concat, List.take_add_one, hl,
      Option.toList_some, ← List.append_assoc, Subst.consList_concat]
    rw [List.take_add_one, hfk]
    simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append]
    refine .cons (u := c.fields[k].level.inst ls) Wk
      (by simpa [List.map_map, Function.comp_def] using hE) ?_
    exact (TyEq.step HT).symm.defeqDF H

/-- The projection type at `k`, under the hypotheses of `projs_fields`, is the field type. -/
theorem IndSpec.projType_field {Γ : List VExpr} (hΓ : ⊢ Γ) {X : VExpr} {As fl : List VExpr}
    (W : SubstEq Γ (Subst.dflt.consList As) (Subst.dflt.consList As)
      (d.params.map (·.instL ls)).reverse) {k} {f : VField} (hf : c.fields[k]? = some f)
    (hkl : k ≤ fl.length)
    (hP : ∀ j < k, ∃ l, fl[j]? = some l ∧ Γ ⊢ .proj s j X ≡ l : c.fieldTy ls As (fl.take j)) :
    Γ ⊢ c.projType ls s k As X ≡ c.fieldTy ls As (fl.take k) : .sort (f.level.inst ls) := by
  have hk : k < c.fields.length := (List.getElem?_eq_some_iff.1 hf).1
  have H := (hT.field_entry h1 hls hf).substDF henv (hT.field_ctx h1 hls k) hΓ
    (hT.projs_fields h1 hls hΓ W k (Nat.le_of_lt hk) hP)
  simpa [VConstructor.projType, VConstructor.fieldTy, List.getOpt_eq_getElem?, hf, Nat.min_eq_left hkl] using H

/-- Projections that are labels at their field types stay so along a definitional equality. -/
theorem IndSpec.projLabel_congr (hlen : ls.length = d.uvars)
    {Γ : List VExpr} (hΓ : ⊢ Γ) {X X' : VExpr} {As Is fl : List VExpr}
    (hA : As.length = d.params.length) (hIs : Is.length = T.indices.length)
    (W : SubstEq Γ (Subst.dflt.consList As) (Subst.dflt.consList As)
      (d.params.map (·.instL ls)).reverse)
    (hx : Γ ⊢ X ≡ X' : .appN (.const s ls) (As ++ Is)) {k} (hk : k < c.fields.length)
    (hP : ∀ j ≤ k, d.ProjAllowed c ls j)
    (hL : ∀ j ≤ k, ∃ l, fl[j]? = some l ∧ Γ ⊢ .proj s j X ≡ l : c.fieldTy ls As (fl.take j)) :
    ∃ l, fl[k]? = some l ∧ Γ ⊢ .proj s k X' ≡ l : c.fieldTy ls As (fl.take k) := by
  obtain ⟨u, hS⟩ := hx.isType henv hΓ
  have hf : c.fields[k]? = some c.fields[k] := List.getElem?_eq_getElem hk
  obtain ⟨l, hl, H⟩ := hL k (Nat.le_refl _)
  have HT := hT.projType_field h1 hls hΓ W hf
    (Nat.le_of_lt (List.getElem?_eq_some_iff.1 hl).1) fun j hj => hL j (Nat.le_of_lt hj)
  have hC := (hT.projCongr h1 hls hlen hΓ hA hIs W hS hx k _ hf hP).2
  exact ⟨l, hl, .trans ((TyEq.step HT).defeqDF hC).symm H⟩

/-- **A projection of a structure's constructor applied to parameters and fields is the field**,
at the field type, when every projection up to it is allowed: by the iota rule for projections,
once the earlier projections are seen to be the earlier fields. -/
theorem IndSpec.projIota (hlen : ls.length = d.uvars) {cn t'}
    (hc : CtorSpec cn d t' T c) {Γ : List VExpr} (hΓ : ⊢ Γ) {As Is fs : List VExpr}
    (hA : As.length = d.params.length) (hIs : Is.length = T.indices.length)
    (hfl : fs.length = c.fields.length)
    (W : SubstEq Γ (Subst.dflt.consList As) (Subst.dflt.consList As)
      (d.params.map (·.instL ls)).reverse)
    (Wf : SubstEq Γ (Subst.dflt.consList (As ++ fs)) (Subst.dflt.consList (As ++ fs))
      (ctorTele d c ls))
    (hX : Γ ⊢ .appN (.const cn ls) (As ++ fs) : .appN (.const s ls) (As ++ Is)) :
    ∀ k (f : VField) (a : VExpr), c.fields[k]? = some f → fs[k]? = some a →
      (∀ j ≤ k, d.ProjAllowed c ls j) →
      Γ ⊢ .proj s k (.appN (.const cn ls) (As ++ fs)) ≡ a : c.fieldTy ls As (fs.take k) := by
  have hcn : c.name = cn := hc.1.name
  have hcl : CtorLabelEq Γ cn ls As fs cn ls As fs :=
    ⟨rfl, forall₂_equiv_refl ls, d, t', T, c, hc, hls, hls, hlen, hA, hA, hfl, hfl, Wf⟩
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
  intro f a hf ha hP
  have hk : k < c.fields.length := (List.getElem?_eq_some_iff.1 hf).1
  have HT := hT.projType_field h1 hls hΓ W (fl := fs) hf (by omega) fun j hj => by
    have hjf : j < c.fields.length := by omega
    exact ⟨fs[j], List.getElem?_eq_getElem (by omega),
      ih j hj _ _ (List.getElem?_eq_getElem hjf) (List.getElem?_eq_getElem (by omega))
        fun i hi => hP i (by omega)⟩
  have haT := (hcl.field hΓ hc ha ha).2
  rw [← hcn] at hX HT ⊢
  exact (TyEq.step HT).defeqDF (.projIota hT.inducts (by rw [List.getOpt_eq_getElem?]; exact hT.type) h1
    (by rw [List.getOpt_eq_getElem?]; exact hf) (by rw [List.getOpt_eq_getElem?]; exact ha) hls hlen hA hfl
    hIs hX (hP k (Nat.le_refl _)) HT.hasType.1 ((TyEq.step HT).symm.defeqDF haT))

end

/-- **A constructor applied along its telescope has its result type.** -/
theorem CtorSpec.app_typed [LModel] {cn d t T c} (hc : CtorSpec cn d t T c) {Γ : List VExpr}
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.uvars)
    {args : List VExpr} (hl : args.length = d.params.length + c.fields.length)
    (W : SubstEq Γ (Subst.dflt.consList args) (Subst.dflt.consList args) (ctorTele d c ls)) :
    Γ ⊢ .appN (.const cn ls) args :
      (VExpr.appN (.const T.name ls) (ctorResArgs d c ls)).subst (Subst.dflt.consList args) := by
  obtain ⟨_, hu⟩ := hc.1.ctorTy hls hlen
  have h0 : [] ⊢ .const cn ls : c.type.instL ls :=
    .constDF hc.1.const hls hls (by simp [hlen]) (forall₂_equiv_refl ls)
  have h1 := hu.defeqDF h0
  have hF : (ctorPi d T c ls).subst Subst.dflt = ctorPi d T c ls :=
    (hu.hasType.2.closedN henv trivial).subst_eq Subst.Fixes.zero
  have h2 : Γ ⊢ .const cn ls : (ctorPi d T c ls).subst Subst.dflt := by
    rw [hF]; exact h1.weak0 henv
  exact VEnv.HasType.appN_substT (Δ := []) h2 (by simpa using hl) (by simpa [ctorTele] using W)

/-- The constructor's result at its arguments: the parameters, then its indices there. -/
theorem ctorResArgs_subst {d : VInductDecl} {c : VConstructor} {ls : List VLevel}
    {ps fl : List VExpr} (hp : ps.length = d.params.length) (hf : fl.length = c.fields.length) :
    (ctorResArgs d c ls).map (·.subst (Subst.dflt.consList (ps ++ fl))) =
      ps ++ (c.indices.map (·.instL ls)).map (·.subst (Subst.dflt.consList (ps ++ fl))) := by
  rw [ctorResArgs, List.map_append, Subst.consList_append,
    show c.fields.length = 0 + fl.length by omega, VExpr.subst_bvars_consList_ge, ← hp,
    VExpr.subst_bvars_consList]

/-- **The projections of a constructor application are its field labels, and those of any
label-equal one**: at the left field types, for a type with one constructor. -/
theorem CtorSpec.labelProj [LModel] {cn d t T c} (hc : CtorSpec cn d t T c) (h1 : T.ctors = [c])
    {Γ : List VExpr} (hΓ : ⊢ Γ) {ls ls' : List VLevel}
    {ps fl ps' fl' : List VExpr} (hl : CtorLabelEq Γ cn ls ps fl cn ls' ps' fl') :
    ∀ k (f : VField) (a : VExpr), c.fields[k]? = some f → fl[k]? = some a →
      (∀ j ≤ k, d.ProjAllowed c ls j) →
      Γ ⊢ .proj T.name k (.appN (.const cn ls') (ps' ++ fl')) ≡ a : c.fieldTy ls ps (fl.take k) := by
  intro k f a hf ha hP
  have hl0 := hl
  obtain ⟨-, heq, d', t', T', c', hc', hls, hls', hlen, hp, hp', hfl, hfl', Wf⟩ := hl0
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hc.unique hc'
  have hlen' : ls'.length = d.uvars := (Lean4Lean.List.Forall₂.length_eq heq).symm.trans hlen
  have hl' := hl.symm hΓ
  have Wf' : SubstEq Γ (Subst.dflt.consList (ps' ++ fl')) (Subst.dflt.consList (ps' ++ fl'))
      (ctorTele d c ls') := by
    obtain ⟨-, -, d₂, t₂, T₂, c₂, hc₂, -, -, -, -, -, -, -, W₂⟩ := hl'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hc.unique hc₂
    exact W₂.left
  have hX := hc.app_typed hls' hlen' (by simp [hp', hfl']) Wf'
  rw [VExpr.subst_appN, ctorResArgs_subst hp' hfl'] at hX
  simp only [VExpr.subst] at hX
  obtain ⟨a', ha'⟩ : ∃ a', fl'[k]? = some a' :=
    ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.1 hf).1; omega)⟩
  have H := hc.1.ind.projIota h1 hls' hlen' hc hΓ hp' (by simp [hc.1.indLen]) hfl'
    (hl'.refl_l.params hc) Wf' hX k f a' hf ha'
    fun j hj => (hP j hj).congr heq
  obtain ⟨hTf, hlab⟩ := hl.field hΓ hc ha ha'
  exact .trans (hTf.symm.defeqDF H) hlab.symm

end Lean4Lean.Labelled
