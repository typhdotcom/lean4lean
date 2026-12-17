import Lean4Lean.Theory.Typing.Labelled.Uniqueness
import Lean4Lean.Theory.Typing.Projection
import Lean4Lean.Theory.Typing.InductiveEnv

/-!
# Injectivity of inductive type formers

The same four steps as Π-injectivity. The probe is the label-only shape of one application,
reached by lookups through the curried graph of its head (`indProbe`); soundness moves it to the
other application; and below a curried graph every approximant of a saturated application is below
the label-only shape at its own arguments (`spine_inv`), so the order reads back the levels and
the arguments along the telescope.

Building the probe needs the arguments typed along the telescope (`spine_args`). That is an
inversion of the application's typing, by unique typing of the head spine only
(`HasTypeStrong.uniq_spine`), which meets no projection and so needs no `ProjUnique`. With
`indApp_inv` in hand, `ProjUnique` follows from `projType_congr` for a well-formed environment.
-/

namespace Lean4Lean.Labelled
set_option linter.unusedSectionVars false
open VExpr
variable [LModel]

/-- A constant applied to arguments. -/
def IsConstSpine : VExpr → Prop
  | .const .. => True
  | .app f _ => IsConstSpine f
  | _ => False

theorem isConstSpine_appN : ∀ {f : VExpr} (as : List VExpr), IsConstSpine f →
    IsConstSpine (f.appN as)
  | _, [], h => h
  | _, _ :: as, h => isConstSpine_appN as (show IsConstSpine (.app _ _) from h)

/-- The constant at its declared type. -/
theorem IndSpec.const_typed {s d t T} (hT : IndSpec s d t T) {Γ : List VExpr} {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.uvars) :
    Γ ⊢ .const s ls : T.type.instL ls :=
  .constDF hT.const hls hls hlen (forall₂_equiv_refl ls)

section
variable [LabelledSound] {Γ : List VExpr}

/-- **Two typings of a constant applied to arguments have chain-related types.** The induction
descends only into the head, so it meets no projection. -/
theorem HasTypeStrong.uniq_spine (hΓ : ⊢ Γ) {e A B : VExpr} {b₁ b₂ : Bool}
    (he : IsConstSpine e)
    (H1 : LModel.env.HasTypeStrong LModel.U Γ e A b₁)
    (H2 : LModel.env.HasTypeStrong LModel.U Γ e B b₂) : TyEq Γ A B := by
  induction H1 generalizing B b₂ with
  | const a1 _ _ _ _ a6 =>
    obtain ⟨_, H2, t⟩ := HasTypeStrong.structural hΓ H2
    let .const b1 _ _ _ _ _ := H2; cases a1.symm.trans b1
    exact (TyEq.refl a6.hasType).trans t
  | app _ _ _ _ _ _ a7 _ _ _ _ ih5 _ =>
    obtain ⟨_, H2, t⟩ := HasTypeStrong.structural hΓ H2
    let .app _ _ _ _ _ b6 _ _ := H2
    obtain ⟨-, hB⟩ := TyEq.forallE_inv hΓ (ih5 hΓ he b6)
    exact (hB.inst0 hΓ a7.hasType).trans t
  | base _ ih => exact ih hΓ he H2
  | defeq _ a2 _ _ _ _ _ ih => exact (TyEq.step a2.defeq).symm.trans (ih hΓ he H2)
  | _ => cases he

theorem IsDefEq.uniq_spine (hΓ : ⊢ Γ) {e A B : VExpr} (he : IsConstSpine e)
    (h1 : Γ ⊢ e : A) (h2 : Γ ⊢ e : B) : TyEq Γ A B :=
  HasTypeStrong.uniq_spine hΓ he (h1.strong henv hΓ).hasType'.1 (h2.strong henv hΓ).hasType'.1

variable {s : Name} {d : VInductDecl} {t : Nat} {T : VInductiveType} {ls : List VLevel}
  (hT : IndSpec s d t T) (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.uvars)
include hT hls hlen

/-- **The arguments of a typed application of a type former are typed along its telescope**, and
every type of a prefix has the approximants of the rest of the telescope. -/
theorem spine_args (hΓ : ⊢ Γ) :
    ∀ (pre : List VExpr), pre.length ≤ (indArgTys d T ls).length →
      (∃ X, Γ ⊢ .appN (.const s ls) pre : X) →
      ArgsEq Γ ((indArgTys d T ls).take pre.length) pre pre ∧
      ∀ {X}, Γ ⊢ .appN (.const s ls) pre : X →
        SoundEq Γ X ((VExpr.foralls ((indArgTys d T ls).drop pre.length)
          (.sort (d.level.inst ls))).subst (Subst.dflt.consList pre)) := by
  intro pre
  induction pre using snoc_induction with
  | nil =>
    intro _ _
    refine ⟨ArgsEq.nil, fun {X} hX => ?_⟩
    have hu := IsDefEq.uniq_spine hΓ (show IsConstSpine (.const s ls) from trivial) hX
      (hT.const_typed hls hlen)
    obtain ⟨_, hpi⟩ := hT.pi_defeq hls
    have hcl : (indPi d T ls).ClosedN := closed_of_nil hpi.hasType.2
    have h2 : SoundEq Γ (T.type.instL ls) (indPi d T ls) := ((hpi.weak0 henv).sound hΓ).eq
    show SoundEq Γ X ((indPi d T ls).subst _)
    rw [hcl.subst_eq Subst.Fixes.zero]
    exact (hu.sound hΓ).trans h2
  | snoc pre a ih =>
    intro hk ⟨X0, hX0⟩
    simp only [List.length_append, List.length_singleton] at hk ⊢
    rw [appN_append_singleton] at hX0
    obtain ⟨A, B, hF, ha⟩ := VEnv.HasType.app_inv henv hΓ hX0
    obtain ⟨hargs, htys⟩ := ih (by omega) ⟨_, hF⟩
    have hkl : pre.length < (indArgTys d T ls).length := by omega
    have hsF := htys hF
    rw [List.drop_eq_getElem_cons hkl] at hsF
    obtain ⟨_, hPi⟩ := hF.LisType hΓ
    obtain ⟨⟨_, hA⟩, ⟨_, hB⟩⟩ := hPi.forallE_regular (.inl rfl)
    have hl := SoundEq.forallE_inv hΓ hA hB hsF
    have ha' := hl.1.defeqDF ha
    have hsplit : (indArgTys d T ls).take pre.length ++
        (indArgTys d T ls)[pre.length] :: (indArgTys d T ls).drop (pre.length + 1) =
        indArgTys d T ls := by
      rw [← List.drop_eq_getElem_cons hkl, List.take_append_drop]
    obtain ⟨_, hR⟩ := tele_entry (hsplit ▸ hT.argTele hls)
    refine ⟨?_, fun {X} hX => ?_⟩
    · rw [List.take_succ_eq_append_getElem hkl]
      exact hargs.snoc hR ha'
    · rw [appN_append_singleton] at hX
      have happ : Γ ⊢ .app (.appN (.const s ls) pre) a : B.inst a := hF.appDF ha
      have hu := IsDefEq.uniq_spine hΓ
        (show IsConstSpine (.app _ a) from isConstSpine_appN pre
          (show IsConstSpine (.const s ls) from trivial)) hX happ
      have hB' := hl.2.inst0 hΓ ha
      rw [inst_lift_consList] at hB'
      exact (hu.trans hB').sound hΓ

/-- The full spine's arguments, typed along the whole telescope. -/
theorem spine_args_full (hΓ : ⊢ Γ) {args : List VExpr}
    (hargs : args.length = (indArgTys d T ls).length)
    (h : ∃ X, Γ ⊢ .appN (.const s ls) args : X) : ArgsEq Γ (indArgTys d T ls) args args := by
  have := (spine_args hT hls hlen hΓ args (by omega) h).1
  rwa [hargs, List.take_length] at this

end

/-! ## Inversion -/

section
variable [LabelledSound] {Γ : List VExpr}
variable {s : Name} {d : VInductDecl} {t : Nat} {T : VInductiveType} {ls : List VLevel}
  (hT : IndSpec s d t T) (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.uvars)
include hT hls hlen

/-- **Below a type former applied to arguments**, every approximant is below a curried shape
at the arguments read at the stage and at approximants of them, along the rest of the
telescope. -/
theorem spine_inv (_hΓ : ⊢ Γ) {Δ σ ρ} (hΔ : ⊢ Δ) (W : SubstEq Δ σ σ Γ) :
    ∀ (pre : List VExpr), pre.length ≤ (indArgTys d T ls).length →
      ArgsEq Γ ((indArgTys d T ls).take pre.length) pre pre →
      ∀ {m : TShape}, Interp Δ Γ (.appN (.const s ls) pre) σ ρ m →
        ∃ c xs, c.WF Δ ∧ (∀ x ∈ xs, x.WF Δ) ∧
          List.Forall₂ (fun a x => Interp Δ Γ a σ ρ x) pre xs ∧
          CurriedI (indOutF s d T ls) Δ (pre.map (·.subst σ)) xs
            ((indArgTys d T ls).drop pre.length) c ∧ m.LE Δ c :=
  spine_invI (indOutF_curriedOut hT hls hlen) (indOutF_compat hT hls hlen) (hT.argTele hls) hΔ W
    fun hm => by
      rcases Interp.indConst_data hT hm with hb | ⟨-, -, cs, dom, fcs, D, hle⟩
      · exact ⟨TShape.bot, TShape.WF.bot (n := 0),
          CurriedI.bot (indOutF_curriedOut hT hls hlen) (n := 0), TShape.bot_le' hb⟩
      · exact ⟨cs, D.wf, D.curriedF hT hls hlen, hle⟩

/-- Every approximant of a saturated application is below an inductive shape at the arguments
read at the stage, whose field code approximates the field telescope at approximants of the
arguments. -/
theorem le_indAtomF_of_interp (hΓ : ⊢ Γ) {Δ σ ρ} (hΔ : ⊢ Δ) (W : SubstEq Δ σ σ Γ)
    {args : List VExpr} (hargs : args.length = (indArgTys d T ls).length)
    (hall : ArgsEq Γ (indArgTys d T ls) args args) {m : TShape}
    (hm : Interp Δ Γ (.appN (.const s ls) args) σ ρ m) :
    ∃ xs fc, (∀ x ∈ xs, x.WF Δ) ∧ List.Forall₂ (fun a x => Interp Δ Γ a σ ρ x) args xs ∧
      Interp Δ (indArgTys d T ls).reverse (indFields T ls)
        (Subst.dflt.consList (args.map (·.subst σ))) (Valuation.ofList xs) fc ∧
      fc.HasType Δ .type ∧ m.LE Δ (TShape.indAtomF s ls (args.map (·.subst σ)) fc) := by
  obtain ⟨c, xs, -, hxs, hI, hc, hle⟩ := spine_inv hT hls hlen hΓ hΔ W args (by omega)
    (by rw [hargs, List.take_of_length_le (Nat.le_refl _)]; exact hall) hm
  rw [hargs, List.drop_length] at hc
  obtain ⟨fc, h1, h2, h3⟩ := hc
  exact ⟨xs, fc, hxs, hI, h1, h2, hle.trans hΔ h3⟩

/-- The probe: a typed application of a type former has its label-only shape among its
approximants, at the identity stage. -/
theorem indAtom_interp (hΓ : ⊢ Γ) {args : List VExpr}
    (hargs : args.length = (indArgTys d T ls).length)
    (h : ∃ X, Γ ⊢ .appN (.const s ls) args : X) {ρ} :
    Interp Γ Γ (.appN (.const s ls) args) .id ρ (TShape.indAtom s ls args) := by
  have hfull := spine_args_full hT hls hlen hΓ hargs h
  have hfull' : ArgsEq Γ (indArgTys d T ls) ([] ++ args) ([] ++ args) := by simpa using hfull
  have D := indProbe_data hT hls hlen hΓ hargs hfull
  have := indProbe_interp hT hls hlen hΓ (ρ := ρ) _ [] [] args rfl hargs rfl hfull'
    (D.interp (Γ := Γ) (σ := .id) (ρ := ρ) hT hls hlen (.refl D.wf))
  simpa using this

/-- Below a saturated application of a type former at the identity stage, every approximant is
below an inductive shape at its arguments. -/
theorem le_indAtom_of_interp (hΓ : ⊢ Γ) {args : List VExpr}
    (hargs : args.length = (indArgTys d T ls).length)
    (h : ∃ X, Γ ⊢ .appN (.const s ls) args : X) {m : TShape}
    (hm : Interp Γ Γ (.appN (.const s ls) args) .id .nil m) :
    ∃ fc, m.LE Γ (TShape.indAtomF s ls args fc) := by
  obtain ⟨_, fc, -, -, -, -, hle⟩ := le_indAtomF_of_interp hT hls hlen hΓ hΓ (.id hΓ) hargs
    (spine_args_full hT hls hlen hΓ hargs h) hm
  exact ⟨fc, by simpa using hle⟩

/-- **Injectivity of the type former, from soundness**: two applications with the same
approximants have equivalent levels and arguments related along the telescope. -/
theorem indLabel_of_soundEq (hΓ : ⊢ Γ) {ls₂ : List VLevel} (hls₂ : ∀ l ∈ ls₂, l.WF LModel.U)
    (hlen₂ : ls₂.length = d.uvars) {args₁ args₂ : List VExpr}
    (hargs₁ : args₁.length = (indArgTys d T ls).length)
    (hargs₂ : args₂.length = (indArgTys d T ls₂).length)
    (h1 : ∃ X, Γ ⊢ .appN (.const s ls) args₁ : X) (h2 : ∃ X, Γ ⊢ .appN (.const s ls₂) args₂ : X)
    (H : SoundEq Γ (.appN (.const s ls) args₁) (.appN (.const s ls₂) args₂)) :
    IndLabelEq Γ s ls args₁ s ls₂ args₂ := by
  have hmove := (H (Adm.bot hΓ (.id hΓ))).1 (indAtom_interp hT hls hlen hΓ hargs₁ h1)
  obtain ⟨fc, hle⟩ := le_indAtom_of_interp hT hls₂ hlen₂ hΓ hargs₂ h2 hmove
  rcases TShape.le_indAtomF hΓ hle with hb | ⟨_, _, _, _, he, hl, -⟩
  · cases hb
  · cases he; exact hl

/-- **No confusion** between an inductive application and a sort. -/
theorem indApp_sort_inv (hΓ : ⊢ Γ) {args : List VExpr}
    (hargs : args.length = (indArgTys d T ls).length)
    (h : ∃ X, Γ ⊢ .appN (.const s ls) args : X) {u : VLevel} {S : VExpr} :
    ¬ Γ ⊢ .appN (.const s ls) args ≡ .sort u : S := fun H => by
  have hm := ((H.sound hΓ).eq (Adm.bot hΓ (.id hΓ))).1 (indAtom_interp hT hls hlen hΓ hargs h)
  have := hm.le_sort.def_mp (k := 1) (Nat.le_refl _) (Nat.zero_le _)
  cases this

/-- **No confusion** between an inductive application and a Π-type. -/
theorem indApp_forallE_inv (hΓ : ⊢ Γ) {args : List VExpr}
    (hargs : args.length = (indArgTys d T ls).length)
    (h : ∃ X, Γ ⊢ .appN (.const s ls) args : X) {A B S : VExpr} :
    ¬ Γ ⊢ .appN (.const s ls) args ≡ .forallE A B : S := fun H => by
  have hm := ((H.sound hΓ).eq (Adm.bot hΓ (.id hΓ))).1 (indAtom_interp hT hls hlen hΓ hargs h)
  rcases hm.le_forallE with hb | ⟨n, _, _, hle⟩
  · cases hb
  obtain ⟨M, _, _, h2⟩ := hle.at_succ
  cases h2

/-- **No confusion** between applications of two different type formers. -/
theorem indApp_indApp_inv (hΓ : ⊢ Γ) {s' : Name} {d' t' T'} {ls' : List VLevel}
    (hT' : IndSpec s' d' t' T') (hls' : ∀ l ∈ ls', l.WF LModel.U) (hlen' : ls'.length = d'.uvars)
    (hne : s ≠ s') {args args' : List VExpr}
    (hargs : args.length = (indArgTys d T ls).length)
    (hargs' : args'.length = (indArgTys d' T' ls').length)
    (h : ∃ X, Γ ⊢ .appN (.const s ls) args : X) (h' : ∃ X, Γ ⊢ .appN (.const s' ls') args' : X)
    {S : VExpr} : ¬ Γ ⊢ .appN (.const s ls) args ≡ .appN (.const s' ls') args' : S := fun H => by
  have hm := ((H.sound hΓ).eq (Adm.bot hΓ (.id hΓ))).1 (indAtom_interp hT hls hlen hΓ hargs h)
  obtain ⟨fc, hle⟩ := le_indAtom_of_interp hT' hls' hlen' hΓ hargs' h' hm
  rcases TShape.le_indAtomF hΓ hle with hb | ⟨_, _, _, _, he, hl, -⟩
  · cases hb
  · cases he; exact hne hl.1

/-- Two applications at arguments related along the telescope are definitionally equal, at
every type of the first. -/
theorem spine_congr (hΓ : ⊢ Γ) {args args' : List VExpr}
    (hargs : args.length = (indArgTys d T ls).length)
    (h : ArgsEq Γ (indArgTys d T ls) args args') {X : VExpr}
    (hX : Γ ⊢ .appN (.const s ls) args : X) :
    Γ ⊢ .appN (.const s ls) args ≡ .appN (.const s ls) args' : X := by
  suffices key : ∀ k, k ≤ args.length → ∀ {X},
      Γ ⊢ .appN (.const s ls) (args.take k) : X →
      Γ ⊢ .appN (.const s ls) (args.take k) ≡ .appN (.const s ls) (args'.take k) : X by
    have := key args.length (Nat.le_refl _) (X := X) (by rwa [List.take_length])
    rwa [List.take_length, show args.length = args'.length by rw [hargs, h.2.1],
      List.take_length] at this
  intro k
  induction k with
  | zero => intro _ X hX; simpa using hX
  | succ k ih =>
    intro hk X hX
    have hk' : k < args.length := hk
    have hk'' : k < args'.length := by rw [h.2.1, ← hargs]; exact hk'
    have hkT : k < (indArgTys d T ls).length := by rw [← hargs]; exact hk'
    rw [List.take_succ_eq_append_getElem hk', appN_append_singleton] at hX ⊢
    rw [List.take_succ_eq_append_getElem hk'', appN_append_singleton]
    obtain ⟨A, B, hF, ha⟩ := VEnv.HasType.app_inv henv hΓ hX
    have hF' := ih (Nat.le_of_lt hk) hF
    have htys := (spine_args hT hls hlen hΓ (args.take k)
      (by rw [List.length_take, ← hargs]; exact Nat.min_le_right _ _) ⟨_, hF⟩).2 hF
    simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk')] at htys
    rw [List.drop_eq_getElem_cons hkT] at htys
    obtain ⟨_, hPi⟩ := hF.LisType hΓ
    obtain ⟨⟨_, hA⟩, ⟨_, hB⟩⟩ := hPi.forallE_regular (.inl rfl)
    have hl := SoundEq.forallE_inv hΓ hA hB htys
    have hsplit : (indArgTys d T ls) = ((indArgTys d T ls).take k ++
        [(indArgTys d T ls)[k]]) ++ (indArgTys d T ls).drop (k + 1) := by
      rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hkT,
        List.take_append_drop]
    have hsplita : args = (args.take k ++ [args[k]]) ++ args.drop (k + 1) := by
      rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hk',
        List.take_append_drop]
    have hsplita' : args' = (args'.take k ++ [args'[k]]) ++ args'.drop (k + 1) := by
      rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hk'',
        List.take_append_drop]
    have hpre : ArgsEq Γ ((indArgTys d T ls).take k ++ [(indArgTys d T ls)[k]])
        (args.take k ++ [args[k]]) (args'.take k ++ [args'[k]]) := by
      rw [hsplit, hsplita, hsplita'] at h
      exact h.take (by simp only [List.length_append, List.length_take, List.length_singleton]; omega)
        (by simp only [List.length_append, List.length_take, List.length_singleton]; omega)
    have haa := hl.1.symm.defeqDF hpre.last
    have happ := hF'.appDF haa
    have hu := IsDefEq.uniq_spine hΓ
      (show IsConstSpine (.app _ args[k]) from isConstSpine_appN (args.take k)
        (show IsConstSpine (.const s ls) from trivial)) (hF.appDF ha) hX
    exact hu.defeqDF happ

end

/-- **What the model uses of a well-formed environment about its inductive types**: the facts
`IndSpec` reads off a recorded type former, and `projType_congr`. Both follow from `VEnv.WF`
(`IndFacts.of_wf`); stating them separately keeps the classical definitions `VEnv.WF` is made of
out of the statements that only need these. -/
structure IndFacts [LModel] : Prop where
  spec : ∀ {s d t T}, LModel.env.inducts s = some (d, t) → d.types[t]? = some T →
    IndSpec s d t T
  projCongr : ∀ {Γ s d t T c k f ls ls' As As' I I' e u}, ⊢ Γ →
    LModel.env.inducts s = some (d, t) → d.types[t]? = some T → T.ctors = [c] →
    c.fields[k]? = some f → (∀ l ∈ ls, l.WF LModel.U) → ls.length = d.uvars →
    (∀ l ∈ ls', l.WF LModel.U) → List.Forall₂ (· ≈ ·) ls ls' →
    As.length = d.params.length → I.length = T.indices.length →
    As'.length = d.params.length → I'.length = T.indices.length →
    SubstEq Γ (Subst.dflt.consList As) (Subst.dflt.consList As')
      (d.params.map (·.instL ls)).reverse →
    Γ ⊢ .appN (.const s ls) (As ++ I) ≡ .appN (.const s ls) (As' ++ I') : .sort u →
    Γ ⊢ e : .appN (.const s ls) (As ++ I) → d.ProjAllowed c ls k →
    Γ ⊢ c.projType ls s k As e ≡ c.projType ls' s k As' e : .sort (f.level.inst ls)

/-- What a well-formed environment says about a type former it records. -/
theorem IndSpec.of_wf (hwf : LModel.env.WF) {s d t T} (hs : LModel.env.inducts s = some (d, t))
    (ht : d.types[t]? = some T) : IndSpec s d t T := by
  obtain ⟨env₀, envT, _, hd, hT, hle, T', hT', hname⟩ := hwf.inducts hs
  cases ht.symm.trans hT'
  have hmem : T ∈ d.types := List.mem_of_getElem? ht
  refine ⟨hs, ht, ?_, ?_, hd.level, fun {c} hc => ?_, fun {c} hc k f hf => ?_⟩
  · refine hle.constants (VEnv.addConstList_constants_of_mem hT ?_)
    exact List.mem_map.2 ⟨T, hmem, by rw [hname]⟩
  · exact VEnv.IsDefEqU.mono hle ((hd.ctors envT hT T (List.mem_append_left _ hmem)).1.defeq)
  · obtain ⟨-, hcs⟩ := hd.ctors envT hT T (List.mem_append_left _ hmem)
    obtain ⟨_, _, -, -, hFW, -, -⟩ := (hcs c (by simp [hc])).shape
    obtain ⟨hft, -⟩ := hFW.tele
    have hpt := hd.params.mono (VEnv.addConstList_le hT)
    have htAll := (hpt.append (by simpa using hft)).onCtx (Γ := []) trivial
    simp only [List.append_nil] at htAll
    exact htAll.mono fun h => h.mono hle
  · obtain ⟨-, hcs⟩ := hd.ctors envT hT T (List.mem_append_left _ hmem)
    obtain ⟨_, _, -, -, hFW, -, -⟩ := (hcs c (by simp [hc])).shape
    have key : ∀ {Γ k Ds fs}, d.FieldsWF envT Γ k Ds fs → ∀ i (f : VField), fs[i]? = some f →
        envT.HasType d.uvars (((fs.take i).map (·.type)).reverse ++ Γ) f.type (.sort f.level) ∧
        f.level.WF d.uvars := by
      intro Γ k Ds fs H
      induction H with
      | nil => simp
      | cons _ h2 h3 _ _ _ _ ih =>
        intro i f hf
        cases i with
        | zero => simp at hf; subst hf; simpa using ⟨h2, h3⟩
        | succ i =>
          have := ih i f (by simpa using hf)
          simpa [List.take_succ_cons] using this
    exact (key hFW k f hf).imp (·.mono hle) id

theorem IndFacts.of_wf (hwf : LModel.env.WF) : IndFacts :=
  ⟨IndSpec.of_wf hwf, fun hΓ hs ht hc hf hls hlen hls' heq hA hI hA' hI' W hS he hP =>
    VEnv.projType_congr henv hΓ hs (by rw [List.getOpt_eq_getElem?]; exact ht) hc
      (VEnv.WF.projFacts hwf hs (by rw [List.getOpt_eq_getElem?]; exact ht) hc) hls hlen hls' heq
      hA hI hA' hI' W hS he (by rw [List.getOpt_eq_getElem?]; exact hf) hP⟩

/-- **Projection types along a chain**, discharged: the chain is sound, so the two inductive
applications have equivalent levels and related arguments (`indLabel_of_soundEq`), and the
projection types are related by `IndFacts.projCongr`. -/
theorem ProjUnique.of_facts [LabelledSound] (hF : IndFacts) : ProjUnique where
  projTyEq := fun {Γ s d t T c k f ls ls' As As' I I' e u u'} hΓ hs ht hc hf hls hlen hls' hlen'
      hA hI hA' hI' hP _ h1 h2 he _ _ hTE => by
    have hTs := hF.spec hs ht
    have hl := indLabel_of_soundEq hTs hls hlen hΓ hls' hlen'
      (by simp [hA, hI]) (by simp [hA', hI']) ⟨_, h1⟩ ⟨_, h2⟩ (hTE.sound hΓ)
    obtain ⟨-, heq, d', t', T', hT', -, -, -, hlA, hlA', W⟩ := hl
    obtain ⟨rfl, rfl, rfl⟩ := hTs.unique hT'
    have Wp : SubstEq Γ (Subst.dflt.consList As) (Subst.dflt.consList As')
        (d.params.map (·.instL ls)).reverse := by
      have W' := W
      unfold indTele at W'
      rw [Subst.consList_append, Subst.consList_append, List.reverse_append] at W'
      exact VEnv.Ctx.SubstEq.dropList (by simp [hI]) (by simp [hI']) W'
    have hS := spine_congr hTs hls hlen hΓ (by simp [hA, hI])
      ⟨by simp [hA, hI], by simp [hA', hI'], indArgTys_reverse ▸ W⟩ h1
    exact .step (hF.projCongr hΓ hs ht hc hf hls hlen hls' heq hA hI hA' hI' Wp hS he hP)

end Lean4Lean.Labelled
