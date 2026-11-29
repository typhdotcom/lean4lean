import Lean4Lean.Theory.Typing.Labelled.RecIotaFrom

/-!
# Inputs for the arguments of a telescope

A curried shape along a telescope `Ts` (a constructor's, a recursor's) asks each input typed at a
code of its entry, read at the earlier arguments' labels and inputs (`TeleDom`). When the
arguments are variables of an admissible stage, their slots serve (`dom_of_lift`). For arbitrary
arguments with semantic typings at the instantiated entries, inputs above any given approximants
exist (`tele_inputs`): each argument's approximant is saturated by its typing, and its code moved
back along the substitution by the earlier arguments (`Interp.to_substTerm`), whose saturation is
the same construction one entry shorter.
-/

namespace Lean4Lean.Labelled
set_option linter.unusedSectionVars false
open VExpr
variable [LModel]

/-- Input `xs[r]` for argument `args[r]` of the telescope `Ts` is hereditarily typed at a code of
the `r`th entry, read at the earlier arguments' labels and inputs. -/
def TeleDom (Δ : List VExpr) (Ts args : List VExpr) (σ : Subst) (xs : List TShape) (r : Nat) :
    Prop :=
  ∃ a, Interp Δ (teleCtx Ts r) (teleEntry Ts r)
      (Subst.dflt.consList ((args.take r).map (·.subst σ))) (Valuation.ofList (xs.take r)) a ∧
    a.HasType Δ .type ∧
    a.Slot Δ ((teleEntry Ts r).subst (Subst.dflt.consList ((args.take r).map (·.subst σ))))
      ((args.getD r default).subst σ) (xs.getD r TShape.bot)

/-- Admissibility only reads a stage at the context's variables. -/
theorem Adm.congr_stage {Δ Γ : List VExpr} {σ₁ σ₂ : Subst} {ρ : Valuation}
    (h : Adm Δ Γ σ₁ ρ) (he : ∀ i < Γ.length, σ₁ i = σ₂ i) : Adm Δ Γ σ₂ ρ := by
  have hΔ := h.ctx
  have W := h.stage
  have hΓ : ⊢ Γ := W.wf
  have W₂ : SubstEq Δ σ₁ σ₂ Γ := SubstEq.congr_right W he
  refine ⟨hΔ, (W₂.symm hΔ).left, fun {i A} hlk => ?_⟩
  obtain ⟨a, ha, hsl⟩ := h.lookupCanon hlk
  obtain ⟨u, hA⟩ := Lookup.Ltype hΓ hlk
  refine ⟨a, ha.stage hΔ hΓ hA W₂, ?_⟩
  have hcl : A.ClosedN Γ.length := VEnv.IsDefEq.closedN henv hA (VEnv.CtxWF.closed henv hΓ)
  rw [← hcl.subst_congr he, ← he i hlk.lt]
  exact hsl

theorem take_succ_getD {α : Type _} {L : List α} {n : Nat} (h : n < L.length) (a : α) :
    L.take (n + 1) = L.take n ++ [L.getD n a] := by
  rw [List.take_succ_eq_append_getElem h]; simp [List.getD, List.getElem?_eq_getElem h]

/-- **Typed inputs along a telescope are an admissible valuation** at the arguments' labels. -/
theorem Adm.of_teleDom {Δ : List VExpr} (hΔ : ⊢ Δ) {Ts args : List VExpr} (hTs : ⊢ Ts.reverse)
    {σ : Subst} {xs : List TShape} : ∀ {n : Nat}, n ≤ Ts.length → n ≤ args.length →
    n ≤ xs.length →
    SubstEq Δ (Subst.dflt.consList ((args.take n).map (·.subst σ)))
      (Subst.dflt.consList ((args.take n).map (·.subst σ))) (teleCtx Ts n) →
    (∀ r < n, TeleDom Δ Ts args σ xs r) →
    Adm Δ (teleCtx Ts n) (Subst.dflt.consList ((args.take n).map (·.subst σ)))
      (Valuation.ofList (xs.take n))
  | 0, _, _, _, W, _ => ⟨hΔ, W, fun {_ _} h => by simp [teleCtx] at h; nomatch h⟩
  | n + 1, h1, h2, h3, W, hD => by
    rw [teleCtx_succ (by omega), take_succ_getD (by omega) default, List.map_append,
      List.map_singleton, Subst.consList_concat] at W ⊢
    rw [take_succ_getD (by omega) TShape.bot, Valuation.ofList_concat]
    have W' : SubstEq Δ (Subst.dflt.consList ((args.take n).map (·.subst σ)))
        (Subst.dflt.consList ((args.take n).map (·.subst σ))) (teleCtx Ts n) := by
      cases W with | cons W' _ _ => exact W'
    have IH := Adm.of_teleDom hΔ hTs (n := n) (by omega) (by omega) (by omega) W'
      (fun r hr => hD r (by omega))
    obtain ⟨a, ha, -, hsl⟩ := hD n (by omega)
    exact Adm.cons IH W (teleCtx_wf hTs n) ha hsl

theorem ofList_getD {L : List TShape} {i : Nat} (hi : i < L.length) :
    Valuation.ofList L i = L.getD (L.length - 1 - i) TShape.bot := by
  simp [Valuation.ofList, List.getD, List.getElem?_reverse hi]

theorem consList_getD {L : List VExpr} {i : Nat} (hi : i < L.length) :
    Subst.dflt.consList L i = L.getD (L.length - 1 - i) default := by
  rw [Subst.consList_lt _ _ _ hi]
  simp [List.getD, List.getElem_reverse, List.getElem?_eq_getElem (show L.length - 1 - i < L.length by omega)]

theorem forall₂_of_getD {α β : Type _} {R : α → β → Prop} {a : α} {b : β} :
    ∀ {L : List α} {L' : List β}, L.length = L'.length →
      (∀ r < L.length, R (L.getD r a) (L'.getD r b)) → List.Forall₂ R L L'
  | [], [], _, _ => .nil
  | x :: L, y :: L', hl, h =>
    .cons (by simpa using h 0 (by simp))
      (forall₂_of_getD (by simpa using hl) fun r hr => by simpa using h (r + 1) (by simp; omega))

theorem forall₂_getD {α β : Type _} {R : α → β → Prop} {a : α} {b : β} :
    ∀ {L : List α} {L' : List β}, List.Forall₂ R L L' → ∀ r < L.length, R (L.getD r a) (L'.getD r b)
  | _, _, .cons h _, 0, _ => by simpa using h
  | _, _, .cons _ t, r + 1, hr => by simpa using forall₂_getD t r (by simp at hr; omega)

theorem consList_comp_agree (L : List VExpr) (τ : Subst) {i : Nat} (hi : i < L.length) :
    (Subst.dflt.consList L).comp τ i = Subst.dflt.consList (L.map (·.subst τ)) i := by
  rw [Subst.comp_consList, Subst.consList_lt _ _ _ (by simpa), Subst.consList_lt _ _ _ (by simpa)]

theorem ArgsEq.prefix {Δ Ts p : List VExpr} (h : ArgsEq Δ Ts p p) {n : Nat} (hn : n ≤ Ts.length) :
    SubstEq Δ (Subst.dflt.consList (p.take n)) (Subst.dflt.consList (p.take n)) (teleCtx Ts n) := by
  have := (show ArgsEq Δ (Ts.take n ++ Ts.drop n) p p by rw [List.take_append_drop]; exact h).takeLen
  rw [List.length_take, Nat.min_eq_left hn] at this
  exact this.2.2

theorem ArgsEq.entry {Δ Ts p : List VExpr} (h : ArgsEq Δ Ts p p) {r : Nat} (hr : r < Ts.length) :
    Δ ⊢ p.getD r default : (teleEntry Ts r).subst (Subst.dflt.consList (p.take r)) := by
  have W := h.prefix (n := r + 1) hr
  rw [teleCtx_succ hr, take_succ_getD (by rw [h.1]; exact hr) default, Subst.consList_concat] at W
  cases W with | cons _ _ hh => exact hh

/-- `SoundTy` whose codes are types. -/
def SoundTyT (Γ : List VExpr) (t A : VExpr) : Prop :=
  ∀ ⦃Δ : List VExpr⦄ ⦃σ ρ⦄, Adm Δ Γ σ ρ →
    ∀ {m}, Interp Δ Γ t σ ρ m →
      ∃ m' a, Interp Δ Γ t σ ρ m' ∧ TShape.LE Δ m m' ∧
        Interp Δ Γ A σ ρ a ∧ a.HasType Δ .type ∧ TShape.Slot Δ (A.subst σ) a (t.subst σ) m'

theorem SoundTyT.of {Γ : List VExpr} {t A : VExpr} (h : SoundTy Γ t A) (hT : TypedAt Γ A .type) :
    SoundTyT Γ t A := by
  intro Δ σ ρ hAdm m hm
  obtain ⟨m', a, h1, h2, h3, h4⟩ := h hAdm hm
  exact ⟨m', a, h1, h2, h3, hT.apply hAdm h3, h4⟩

theorem SoundTyT.soundTy {Γ : List VExpr} {t A : VExpr} (h : SoundTyT Γ t A) : SoundTy Γ t A := by
  intro Δ σ ρ hAdm m hm
  obtain ⟨m', a, h1, h2, h3, -, h4⟩ := h hAdm hm
  exact ⟨m', a, h1, h2, h3, h4⟩

/-- **Typed inputs for arguments with semantic typings at the instantiated entries**, whose codes
are types: above approximants of the first `n` arguments there are approximants typed along the
telescope. -/
theorem tele_inputsT {Δ Γ : List VExpr} {σ : Subst} {ρ : Valuation} (hAdm : Adm Δ Γ σ ρ)
    {Ts args : List VExpr} (hTs : ⊢ Ts.reverse) (hargs : ArgsEq Γ Ts args args)
    (hsound : ∀ r < Ts.length, SoundTyT Γ (args.getD r default)
      ((teleEntry Ts r).subst (Subst.dflt.consList (args.take r))))
    (hpin : ∀ r < Ts.length, (teleEntry Ts r).Pinned (teleCtx Ts r)) :
    ∀ n ≤ Ts.length, ∀ ys : List TShape, ys.length = n →
      (∀ r < n, Interp Δ Γ (args.getD r default) σ ρ (ys.getD r TShape.bot)) →
      ∃ xs : List TShape, xs.length = n ∧
        (∀ r < n, Interp Δ Γ (args.getD r default) σ ρ (xs.getD r TShape.bot)) ∧
        List.Forall₂ (TShape.LE Δ) ys xs ∧ ∀ r < n, TeleDom Δ Ts args σ xs r := by
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have hΓ : ⊢ Γ := W.wf
  have hwρ := hAdm.wf
  have hal : args.length = Ts.length := hargs.1
  intro n
  induction n with
  | zero =>
    intro _ ys hys _
    cases ys with
    | nil => exact ⟨[], rfl, fun _ h => absurd h (Nat.not_lt_zero _), .nil,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | cons => simp at hys
  | succ n ih =>
  intro hn ys hys hy
  have hn' : n < Ts.length := by omega
  have hlen_n : (teleCtx Ts n).length = n := by simp [teleCtx]; omega
  have hWθ := hargs.prefix (Nat.le_of_lt hn')
  have hΓn := teleCtx_wf hTs n
  have hAnn : ∃ u, teleCtx Ts n ⊢ teleEntry Ts n : .sort u := by
    have e := List.take_append_drop n Ts
    rw [List.drop_eq_getElem_cons hn'] at e
    have h' := hTs; rw [← e] at h'
    obtain ⟨u, hu⟩ := tele_entry h'
    exact ⟨u, by simpa [teleCtx, teleEntry, List.getElem?_eq_getElem hn'] using hu⟩
  obtain ⟨u, hAnn⟩ := hAnn
  -- the argument at the stage, at the earlier arguments
  have hθ : ∀ i < n, Subst.dflt.consList (args.take n) i = args.getD (n - 1 - i) default := by
    intro i hi
    rw [consList_getD (by simp; omega), List.length_take, Nat.min_eq_left (by omega)]
    simp [List.getD, show n - 1 - i < n by omega]
  have hagree : ∀ i < n, (Subst.dflt.consList (args.take n)).comp σ i =
      Subst.dflt.consList ((args.take n).map (·.subst σ)) i :=
    fun i hi => consList_comp_agree _ σ (by simp; omega)
  have hW0 := SubstEq.comp hΔ W hWθ
  have hW1 : SubstEq Δ ((Subst.dflt.consList (args.take n)).comp σ)
      (Subst.dflt.consList ((args.take n).map (·.subst σ))) (teleCtx Ts n) :=
    hW0.congr_right fun i hi => hagree i (by rw [hlen_n] at hi; exact hi)
  have hWm := (hW1.symm hΔ).left
  -- the earlier arguments' saturation
  have hSat : (Subst.dflt.consList (args.take n)).Saturates Δ (teleCtx Ts n) Γ σ ρ := by
    intro ρ'' hAp
    obtain ⟨xs'', hl'', hI'', hle'', hD''⟩ := ih (by omega)
      ((List.range n).map fun r => ρ'' (n - 1 - r)) (by simp) (fun r hr => by
        obtain ⟨_, hlk⟩ := exists_lookup (Γ := teleCtx Ts n) (i := n - 1 - r) (by omega)
        have := hAp hlk
        rw [hθ _ (by omega), show n - 1 - (n - 1 - r) = r by omega] at this
        simpa [List.getD, List.getElem?_range, hr] using this)
    refine ⟨Valuation.ofList xs'', fun {i A} hlk => ?_, fun {i A} hlk => ?_, ?_⟩
    · have hi := hlk.lt; rw [hlen_n] at hi
      rw [ofList_getD (by omega)]
      have := forall₂_getD (a := TShape.bot) (b := TShape.bot) hle'' (n - 1 - i) (by simp; omega)
      simpa [List.getD, List.getElem?_range, show n - 1 - i < n by omega, hl'',
        show n - 1 - (n - 1 - i) = i by omega] using this
    · have hi := hlk.lt; rw [hlen_n] at hi
      rw [ofList_getD (by omega), hθ _ hi, hl'']
      exact hI'' _ (by omega)
    · have hA := Adm.of_teleDom hΔ hTs (n := n) (by omega) (by omega) (by omega) hWm hD''
      rw [List.take_of_length_le (l := xs'') (by omega)] at hA
      exact hA.congr_stage fun i hi => (hagree i (by rw [hlen_n] at hi; exact hi)).symm
  -- the last argument, saturated, and its code moved back along the earlier arguments
  obtain ⟨m', a, hm', hle, ha, haT, hsl⟩ := hsound n hn' hAdm (hy n (by omega))
  obtain ⟨ρ', hI', hAp'⟩ := Interp.to_substTerm hΔ hΓn hAnn (hpin n hn') hΓ hWθ W hAdm hSat ha
  -- inputs for the earlier arguments, above both lower bounds
  obtain ⟨S, hS⟩ := finite_choice (α := TShape) (P := fun r s =>
      Interp Δ Γ (args.getD r default) σ ρ s ∧ (ys.getD r TShape.bot).LE Δ s ∧
        (ρ' (n - 1 - r)).LE Δ s) n (fun r hr => by
    have hty := hargs.entry (r := r) (by omega)
    obtain ⟨_, hlk⟩ := exists_lookup (Γ := teleCtx Ts n) (i := n - 1 - r) (by omega)
    have h2 := hAp' hlk
    rw [hθ _ (by omega), show n - 1 - (n - 1 - r) = r by omega] at h2
    obtain ⟨s, -, hs, h1, h2⟩ := (VEnv.IsDefEq.dir hΓ hty).1 hΔ W hwρ (hy r (by omega)) h2
    exact ⟨s, hs, h1, h2⟩)
  have hgS : ∀ r < n, ((List.range n).map S).getD r TShape.bot = S r := fun r hr => by
    simp [List.getD, hr]
  obtain ⟨xs0, hl0, hI0, hle0, hD0⟩ := ih (by omega) ((List.range n).map S) (by simp)
    (fun r hr => by rw [hgS r hr]; exact (hS r hr).1)
  have hxs_take : (xs0 ++ [m']).take n = xs0 := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hxs_get : ∀ r < n, (xs0 ++ [m']).getD r TShape.bot = xs0.getD r TShape.bot :=
    fun r hr => by simp [List.getD, List.getElem?_append_left (show r < xs0.length by omega)]
  have hxs_n : (xs0 ++ [m']).getD n TShape.bot = m' := by
    simp [List.getD, hl0]
  refine ⟨xs0 ++ [m'], by simp [hl0], fun r hr => ?_, ?_, fun r hr => ?_⟩
  · rcases Nat.lt_or_ge r n with hr' | hr'
    · rw [hxs_get r hr']; exact hI0 r hr'
    · have hrn : n = r := by omega
      subst hrn
      rw [hxs_n]; exact hm'
  · rw [show ys = ys.take n ++ [ys.getD n TShape.bot] by
      rw [← take_succ_getD (by omega), List.take_of_length_le (by omega)]]
    refine Forall₂.append' ?_ (.cons hle .nil)
    refine forall₂_of_getD (a := TShape.bot) (b := TShape.bot) (by simp [hl0]; omega)
      fun r hr => ?_
    have hr' : r < n := by simp at hr; omega
    have h1 := forall₂_getD (a := TShape.bot) (b := TShape.bot) hle0 r (by simp; omega)
    rw [hgS r hr'] at h1
    have e : (ys.take n).getD r TShape.bot = ys.getD r TShape.bot := by
      simp [List.getD, hr']
    rw [e]
    exact (hS r hr').2.1.trans hΔ h1
  · rcases Nat.lt_or_ge r n with hr' | hr'
    · obtain ⟨b, hb1, hb2, hb3⟩ := hD0 r hr'
      refine ⟨b, ?_, hb2, ?_⟩
      · rw [List.take_append_of_le_length (by omega)]; exact hb1
      · rw [hxs_get r hr']; exact hb3
    · have hrn : n = r := by omega
      subst hrn
      refine ⟨a, ?_, haT, ?_⟩
      · rw [hxs_take]
        have := hI'.stage hΔ hΓn hAnn hW1
        refine this.mono_val hΔ fun {i A} hlk => ?_
        have hi := hlk.lt; rw [hlen_n] at hi
        rw [ofList_getD (by omega), hl0]
        have h1 := forall₂_getD (a := TShape.bot) (b := TShape.bot) hle0 (n - 1 - i) (by simp; omega)
        rw [hgS _ (by omega)] at h1
        have h2 := (hS (n - 1 - i) (by omega)).2.2
        rw [show n - 1 - (n - 1 - i) = i by omega] at h2
        exact h2.trans hΔ h1
      · rw [hxs_n]
        have hcl : (teleEntry Ts n).ClosedN (teleCtx Ts n).length :=
          VEnv.IsDefEq.closedN henv hAnn (VEnv.CtxWF.closed henv hΓn)
        rw [hlen_n] at hcl
        rw [subst_subst, hcl.subst_congr hagree] at hsl
        exact hsl

/-- **Typed inputs for arguments with semantic typings at the instantiated entries**: above
approximants of the first `n` arguments there are approximants typed along the telescope. -/
theorem tele_inputs {Δ Γ : List VExpr} {σ : Subst} {ρ : Valuation} (hAdm : Adm Δ Γ σ ρ)
    {Ts args : List VExpr} (hTs : ⊢ Ts.reverse) (hargs : ArgsEq Γ Ts args args)
    (hsound : ∀ r < Ts.length, SoundTy Γ (args.getD r default)
      ((teleEntry Ts r).subst (Subst.dflt.consList (args.take r))))
    (htyped : ∀ r < Ts.length,
      TypedAt Γ ((teleEntry Ts r).subst (Subst.dflt.consList (args.take r))) .type)
    (hpin : ∀ r < Ts.length, (teleEntry Ts r).Pinned (teleCtx Ts r)) :
    ∀ n ≤ Ts.length, ∀ ys : List TShape, ys.length = n →
      (∀ r < n, Interp Δ Γ (args.getD r default) σ ρ (ys.getD r TShape.bot)) →
      ∃ xs : List TShape, xs.length = n ∧
        (∀ r < n, Interp Δ Γ (args.getD r default) σ ρ (xs.getD r TShape.bot)) ∧
        List.Forall₂ (TShape.LE Δ) ys xs ∧ ∀ r < n, TeleDom Δ Ts args σ xs r :=
  tele_inputsT hAdm hTs hargs (fun r hr => .of (hsound r hr) (htyped r hr)) hpin

end Lean4Lean.Labelled
