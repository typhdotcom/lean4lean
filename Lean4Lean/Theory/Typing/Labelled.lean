import Lean4Lean.Theory.Typing.Labelled.CtorInversion
import Lean4Lean.Theory.Typing.Labelled.RecIotaAuxFrom
import Lean4Lean.Theory.Typing.Labelled.QuotIota
import Lean4Lean.Theory.Typing.Labelled.ProjSpine

/-!
# The labelled model: statements

The inversion principles, with the model's data explicit: an ordered environment `env`, a level
bound `U`, an unfolding table `δ` whose entries are the constants' defining equations, and the
interface `LabelledSound` at that data. Unique typing and what rests on it, and injectivity of
inductive type formers, also take `IndFacts`: what the model uses of a well-formed environment
about its inductive types (`IndFacts.of_wf`). `VEnv.InjectiveAt` is the two fields of
`VEnv.Injective` at one environment; `injectiveAt_labelled` proves them. Nothing here assumes
`VEnv.Injective`.
-/

namespace Lean4Lean.VEnv
open Labelled

/-- The model's data, as an instance. -/
abbrev labelledModel (env : VEnv) (U : Nat) (henv : env.Ordered) (δ : Name → Option VExpr)
    (hδ : ∀ {c b}, δ c = some b → ∃ ci, env.constants c = some ci ∧
      env.IsDefEq ci.uvars [] (.const c (VLevel.params ci.uvars)) b ci.type) : LModel :=
  ⟨env, U, henv, δ, hδ⟩

theorem _root_.Lean4Lean.Labelled.TyEq.transGen [LModel] {Γ : List VExpr} {A A' : VExpr} (h : Labelled.TyEq Γ A A') :
    Relation.TransGen (fun X Y => ∃ u, LModel.env.IsDefEq LModel.U Γ X Y (.sort u)) A A' := by
  induction h with
  | step h => exact .single ⟨_, h⟩
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

section
variable {env : VEnv} {U : Nat} (henv : env.Ordered) (δ : Name → Option VExpr)
  (hδ : ∀ {c b}, δ c = some b → ∃ ci, env.constants c = some ci ∧
    env.IsDefEq ci.uvars [] (.const c (VLevel.params ci.uvars)) b ci.type)
  (hS : @LabelledSound (labelledModel env U henv δ hδ))
include hS

/-- **Π-injectivity**: the domains, and the codomains over the first domain, are related by
chains of definitional equalities at sorts. -/
theorem IsDefEq.forallE_inv_labelled {Γ : List VExpr} {A B A' B' S : VExpr}
    (hΓ : OnCtx Γ (env.IsType U)) (H : env.IsDefEq U Γ (.forallE A B) (.forallE A' B') S) :
    Relation.TransGen (fun X Y => ∃ u, env.IsDefEq U Γ X Y (.sort u)) A A' ∧
    Relation.TransGen (fun X Y => ∃ u, env.IsDefEq U (A :: Γ) X Y (.sort u)) B B' :=
  letI := labelledModel env U henv δ hδ
  have ⟨h1, h2⟩ := Labelled.forallE_inv hΓ H
  ⟨h1.transGen, h2.transGen⟩

/-- **Sort injectivity.** -/
theorem IsDefEq.sort_inv_labelled {Γ : List VExpr} {u v : VLevel} {S : VExpr}
    (hΓ : OnCtx Γ (env.IsType U)) (H : env.IsDefEq U Γ (.sort u) (.sort v) S) : u ≈ v :=
  letI := labelledModel env U henv δ hδ
  Labelled.sort_inv hΓ H

/-- **No confusion** between sorts and Π-types. -/
theorem IsDefEq.sort_forallE_inv_labelled {Γ : List VExpr} {u : VLevel} {A B S : VExpr}
    (hΓ : OnCtx Γ (env.IsType U)) : ¬env.IsDefEq U Γ (.sort u) (.forallE A B) S :=
  letI := labelledModel env U henv δ hδ
  Labelled.sort_forallE_inv hΓ

end

section
variable {env : VEnv} {U : Nat} (henv : env.Ordered) (δ : Name → Option VExpr)
  (hδ : ∀ {c b}, δ c = some b → ∃ ci, env.constants c = some ci ∧
    env.IsDefEq ci.uvars [] (.const c (VLevel.params ci.uvars)) b ci.type)
  (hS : @LabelledSound (labelledModel env U henv δ hδ))
  (hF : @IndFacts (labelledModel env U henv δ hδ))
include hS hF

/-- **Unique typing.** -/
theorem IsDefEq.uniq_labelled {Γ : List VExpr} {e₁ e₂ e₃ A B : VExpr}
    (hΓ : OnCtx Γ (env.IsType U)) (h1 : env.IsDefEq U Γ e₁ e₂ A) (h2 : env.IsDefEq U Γ e₂ e₃ B) :
    ∃ u, env.IsDefEq U Γ A B (.sort u) :=
  letI := labelledModel env U henv δ hδ
  haveI := ProjUnique.of_facts hF
  Labelled.IsDefEq.uniq hΓ h1 h2

/-- **Sort uniqueness.** -/
theorem HasType.sort_uniq_labelled {Γ : List VExpr} {X : VExpr} {u v : VLevel}
    (hΓ : OnCtx Γ (env.IsType U)) (h1 : env.HasType U Γ X (.sort u))
    (h2 : env.HasType U Γ X (.sort v)) : u ≈ v :=
  letI := labelledModel env U henv δ hδ
  haveI := ProjUnique.of_facts hF
  Labelled.sortUnique hΓ h1 h2

/-- **Π-injectivity**, as single equations: the statement of `VEnv.IsDefEqU.forallE_inv`. -/
theorem IsDefEqU.forallE_inv_labelled {Γ : List VExpr} {A B A' B' : VExpr}
    (hΓ : OnCtx Γ (env.IsType U)) (H : env.IsDefEqU U Γ (.forallE A B) (.forallE A' B')) :
    (∃ u, env.IsDefEq U Γ A A' (.sort u)) ∧ ∃ u, env.IsDefEq U (A::Γ) B B' (.sort u) :=
  letI := labelledModel env U henv δ hδ
  haveI := ProjUnique.of_facts hF
  let ⟨_, H⟩ := H; Labelled.forallE_inv_eq hΓ H

/-- The statement of `VEnv.Injective.forallE_inv_stratified`, at the model's environment. -/
theorem IsDefEqU.forallE_inv_stratified_labelled {Γ : List VExpr} {A B A' B' V V' : VExpr}
    {n n' : Nat} (hΓ : OnCtx Γ (env.IsType U))
    (h1 : env.IsDefEqU U Γ (.forallE A B) (.forallE A' B'))
    (h2 : env.HasTypeStratified U Γ (.forallE A B) V true n)
    (h3 : env.HasTypeStratified U Γ (.forallE A' B') V' true n') :
    (∃ u, env.IsDefEq U Γ A A' (.sort u) ∧ env.HasTypeStratified U Γ A (.sort u) true n) ∧
    ∃ u, env.IsDefEq U (A::Γ) B B' (.sort u) ∧
      env.HasTypeStratified U (A::Γ) B (.sort u) true n ∧
      env.HasTypeStratified U (A'::Γ) B' (.sort u) true n' :=
  letI := labelledModel env U henv δ hδ
  haveI := ProjUnique.of_facts hF
  Labelled.forallE_inv_stratified hΓ h1 h2 h3

/-- The statement of `VEnv.Injective.indApp_inv`, at the model's environment. -/
theorem IsDefEqU.indApp_inv_labelled {Γ : List VExpr} {s : Name} {d : VInductDecl} {t : Nat}
    {T : VInductiveType} {ls₁ ls₂ : List VLevel} {As₁ I₁ As₂ I₂ : List VExpr}
    (hΓ : OnCtx Γ (env.IsType U))
    (hs : env.inducts s = some (d, t)) (ht : d.types[t]? = some T)
    (hls₁ : ∀ l ∈ ls₁, l.WF U) (hlen₁ : ls₁.length = d.uvars)
    (hls₂ : ∀ l ∈ ls₂, l.WF U) (hlen₂ : ls₂.length = d.uvars)
    (hA₁ : As₁.length = d.params.length) (hI₁ : I₁.length = T.indices.length)
    (hA₂ : As₂.length = d.params.length) (hI₂ : I₂.length = T.indices.length)
    (h1 : env.IsType U Γ (.appN (.const s ls₁) (As₁ ++ I₁)))
    (h2 : env.IsType U Γ (.appN (.const s ls₂) (As₂ ++ I₂)))
    (H : env.IsDefEqU U Γ (.appN (.const s ls₁) (As₁ ++ I₁)) (.appN (.const s ls₂) (As₂ ++ I₂))) :
    List.Forall₂ (· ≈ ·) ls₁ ls₂ ∧
    Ctx.SubstEq env U Γ (VExpr.Subst.dflt.consList (As₁ ++ I₁))
      (VExpr.Subst.dflt.consList (As₂ ++ I₂))
      (d.params.map (·.instL ls₁) ++ T.indices.map (·.instL ls₁)).reverse :=
  letI := labelledModel env U henv δ hδ
  have hT := hF.spec hs ht
  have ⟨_, H⟩ := H
  have ⟨_, h1⟩ := h1
  have ⟨_, h2⟩ := h2
  have hl := indLabel_of_soundEq hT hls₁ hlen₁ hΓ hls₂ hlen₂ (by simp [hA₁, hI₁])
    (by simp [hA₂, hI₂]) ⟨_, h1⟩ ⟨_, h2⟩ (H.sound hΓ).eq
  have ⟨_, heq, _, _, _, hT', _, _, _, _, _, W⟩ := hl
  have e := hT.unique hT'
  ⟨heq, by obtain ⟨rfl, rfl, rfl⟩ := e; exact W⟩

/-- **No confusion** between an inductive application and a sort. -/
theorem IsDefEqU.indApp_sort_inv_labelled {Γ : List VExpr} {s : Name} {d : VInductDecl}
    {t : Nat} {T : VInductiveType} {ls : List VLevel} {As I : List VExpr} {u : VLevel}
    (hΓ : OnCtx Γ (env.IsType U))
    (hs : env.inducts s = some (d, t)) (ht : d.types[t]? = some T)
    (hls : ∀ l ∈ ls, l.WF U) (hlen : ls.length = d.uvars)
    (hA : As.length = d.params.length) (hI : I.length = T.indices.length)
    (h : env.IsType U Γ (.appN (.const s ls) (As ++ I))) :
    ¬env.IsDefEqU U Γ (.appN (.const s ls) (As ++ I)) (.sort u) :=
  letI := labelledModel env U henv δ hδ
  fun ⟨_, H⟩ => let ⟨_, h⟩ := h
    indApp_sort_inv (hF.spec hs ht) hls hlen hΓ (by simp [hA, hI]) ⟨_, h⟩ H

/-- **No confusion** between an inductive application and a Π-type. -/
theorem IsDefEqU.indApp_forallE_inv_labelled {Γ : List VExpr} {s : Name} {d : VInductDecl}
    {t : Nat} {T : VInductiveType} {ls : List VLevel} {As I : List VExpr} {A B : VExpr}
    (hΓ : OnCtx Γ (env.IsType U))
    (hs : env.inducts s = some (d, t)) (ht : d.types[t]? = some T)
    (hls : ∀ l ∈ ls, l.WF U) (hlen : ls.length = d.uvars)
    (hA : As.length = d.params.length) (hI : I.length = T.indices.length)
    (h : env.IsType U Γ (.appN (.const s ls) (As ++ I))) :
    ¬env.IsDefEqU U Γ (.appN (.const s ls) (As ++ I)) (.forallE A B) :=
  letI := labelledModel env U henv δ hδ
  fun ⟨_, H⟩ => let ⟨_, h⟩ := h
    indApp_forallE_inv (hF.spec hs ht) hls hlen hΓ (by simp [hA, hI]) ⟨_, h⟩ H

/-- **No confusion** between applications of two different type formers. -/
theorem IsDefEqU.indApp_indApp_inv_labelled {Γ : List VExpr} {s s' : Name}
    {d d' : VInductDecl} {t t' : Nat} {T T' : VInductiveType} {ls ls' : List VLevel}
    {As I As' I' : List VExpr} (hΓ : OnCtx Γ (env.IsType U)) (hne : s ≠ s')
    (hs : env.inducts s = some (d, t)) (ht : d.types[t]? = some T)
    (hs' : env.inducts s' = some (d', t')) (ht' : d'.types[t']? = some T')
    (hls : ∀ l ∈ ls, l.WF U) (hlen : ls.length = d.uvars)
    (hls' : ∀ l ∈ ls', l.WF U) (hlen' : ls'.length = d'.uvars)
    (hA : As.length = d.params.length) (hI : I.length = T.indices.length)
    (hA' : As'.length = d'.params.length) (hI' : I'.length = T'.indices.length)
    (h : env.IsType U Γ (.appN (.const s ls) (As ++ I)))
    (h' : env.IsType U Γ (.appN (.const s' ls') (As' ++ I'))) :
    ¬env.IsDefEqU U Γ (.appN (.const s ls) (As ++ I)) (.appN (.const s' ls') (As' ++ I')) :=
  letI := labelledModel env U henv δ hδ
  fun ⟨_, H⟩ => let ⟨_, h⟩ := h; let ⟨_, h'⟩ := h'
    indApp_indApp_inv (hF.spec hs ht) hls hlen hΓ (hF.spec hs' ht') hls'
      hlen' hne (by simp [hA, hI]) (by simp [hA', hI']) ⟨_, h⟩ ⟨_, h'⟩ H

end

/-- **The two fields of `VEnv.Injective`, at one environment and level bound**, with the
environment's well-formedness a hypothesis of the whole rather than of each field. -/
structure InjectiveAt (env : VEnv) (U : Nat) : Prop where
  forallE_inv_stratified {Γ : List VExpr} {A B A' B' V V' : VExpr} {n n' : Nat} :
    OnCtx Γ (env.IsType U) →
    env.IsDefEqU U Γ (.forallE A B) (.forallE A' B') →
    env.HasTypeStratified U Γ (.forallE A B) V true n →
    env.HasTypeStratified U Γ (.forallE A' B') V' true n' →
    (∃ u, env.IsDefEq U Γ A A' (.sort u) ∧ env.HasTypeStratified U Γ A (.sort u) true n) ∧
    ∃ u, env.IsDefEq U (A::Γ) B B' (.sort u) ∧
      env.HasTypeStratified U (A::Γ) B (.sort u) true n ∧
      env.HasTypeStratified U (A'::Γ) B' (.sort u) true n'
  indApp_inv {Γ : List VExpr} {s : Name} {d : VInductDecl} {t : Nat}
    {T : VInductiveType} {ls₁ ls₂ : List VLevel} {As₁ I₁ As₂ I₂ : List VExpr} :
    OnCtx Γ (env.IsType U) →
    env.inducts s = some (d, t) → d.types[t]? = some T →
    (∀ l ∈ ls₁, l.WF U) → ls₁.length = d.uvars →
    (∀ l ∈ ls₂, l.WF U) → ls₂.length = d.uvars →
    As₁.length = d.params.length → I₁.length = T.indices.length →
    As₂.length = d.params.length → I₂.length = T.indices.length →
    env.IsType U Γ (.appN (.const s ls₁) (As₁ ++ I₁)) →
    env.IsType U Γ (.appN (.const s ls₂) (As₂ ++ I₂)) →
    env.IsDefEqU U Γ (.appN (.const s ls₁) (As₁ ++ I₁)) (.appN (.const s ls₂) (As₂ ++ I₂)) →
    List.Forall₂ (· ≈ ·) ls₁ ls₂ ∧
    Ctx.SubstEq env U Γ (VExpr.Subst.dflt.consList (As₁ ++ I₁))
      (VExpr.Subst.dflt.consList (As₂ ++ I₂))
      (d.params.map (·.instL ls₁) ++ T.indices.map (·.instL ls₁)).reverse

/-- **Both fields of `VEnv.Injective` hold at an environment** whose labelled model satisfies
`LabelledSound` and `IndFacts`. -/
theorem injectiveAt_labelled {env : VEnv} {U : Nat} (henv : env.Ordered) (δ : Name → Option VExpr)
    (hδ : ∀ {c b}, δ c = some b → ∃ ci, env.constants c = some ci ∧
      env.IsDefEq ci.uvars [] (.const c (VLevel.params ci.uvars)) b ci.type)
    (hS : @LabelledSound (labelledModel env U henv δ hδ))
    (hF : @IndFacts (labelledModel env U henv δ hδ)) : env.InjectiveAt U where
  forallE_inv_stratified hΓ h1 h2 h3 :=
    IsDefEqU.forallE_inv_stratified_labelled henv δ hδ hS hF hΓ h1 h2 h3
  indApp_inv hΓ hs ht hls₁ hlen₁ hls₂ hlen₂ hA₁ hI₁ hA₂ hI₂ h1 h2 H :=
    IsDefEqU.indApp_inv_labelled henv δ hδ hS hF hΓ hs ht hls₁ hlen₁ hls₂ hlen₂ hA₁ hI₁ hA₂ hI₂
      h1 h2 H

/-- At a well-formed environment, `IndFacts` holds, so `LabelledSound` alone gives both fields.
`VEnv.WF` is defined with classical choice, so this corollary depends on it through its
hypothesis' statement; `injectiveAt_labelled` does not. -/
theorem injectiveAt_labelled_of_wf {env : VEnv} {U : Nat} (hwf : env.WF)
    (δ : Name → Option VExpr)
    (hδ : ∀ {c b}, δ c = some b → ∃ ci, env.constants c = some ci ∧
      env.IsDefEq ci.uvars [] (.const c (VLevel.params ci.uvars)) b ci.type)
    (hS : @LabelledSound (labelledModel env U hwf.ordered δ hδ)) : env.InjectiveAt U :=
  injectiveAt_labelled hwf.ordered δ hδ hS
    (@IndFacts.of_wf (labelledModel env U hwf.ordered δ hδ) hwf)

/-- **Definitional unfolding needs only the body's and the type's semantic typing**: a
defining equation of a constant the table reads as its body, other than a type former, is one of
`LabelledSound.extra`'s obligations, discharged. -/
theorem labelled_unfold_sound {env : VEnv} {U : Nat} (henv : env.Ordered)
    (δ : Name → Option VExpr)
    (hδ : ∀ {c b}, δ c = some b → ∃ ci, env.constants c = some ci ∧
      env.IsDefEq ci.uvars [] (.const c (VLevel.params ci.uvars)) b ci.type)
    {df : VDefEq} {c : Name} {ci : VConstant} {ls : List VLevel}
    (hδc : δ c = some df.rhs) (hi : env.inducts c = none) (hlhs : df.lhs = .const c (VLevel.params df.uvars))
    (hc : env.constants c = some ci) (huv : ci.uvars = df.uvars)
    (hls : ∀ l ∈ ls, l.WF U) (hlen : ls.length = df.uvars)
    (hb : @SoundTy (labelledModel env U henv δ hδ) [] (df.rhs.instL ls) (ci.type.instL ls))
    {u : VLevel} (hT : @SoundTy (labelledModel env U henv δ hδ) [] (ci.type.instL ls) (.sort u)) :
    @SoundEq (labelledModel env U henv δ hδ) [] (df.lhs.instL ls) (df.rhs.instL ls) :=
  letI := labelledModel env U henv δ hδ
  sound_unfold hδc hi hlhs hc huv hls hlen hb hT

end Lean4Lean.VEnv

/-- info: 'Lean4Lean.VEnv.IsDefEq.forallE_inv_labelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lean4Lean.VEnv.IsDefEq.forallE_inv_labelled
/-- info: 'Lean4Lean.VEnv.IsDefEq.sort_inv_labelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lean4Lean.VEnv.IsDefEq.sort_inv_labelled
/-- info: 'Lean4Lean.VEnv.IsDefEq.sort_forallE_inv_labelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lean4Lean.VEnv.IsDefEq.sort_forallE_inv_labelled
/--
info: 'Lean4Lean.VEnv.IsDefEqU.forallE_inv_stratified_labelled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Lean4Lean.VEnv.IsDefEqU.forallE_inv_stratified_labelled
/-- info: 'Lean4Lean.VEnv.labelled_unfold_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lean4Lean.VEnv.labelled_unfold_sound
/-- info: 'Lean4Lean.VEnv.IsDefEq.uniq_labelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lean4Lean.VEnv.IsDefEq.uniq_labelled
/-- info: 'Lean4Lean.VEnv.HasType.sort_uniq_labelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lean4Lean.VEnv.HasType.sort_uniq_labelled
/-- info: 'Lean4Lean.VEnv.IsDefEqU.forallE_inv_labelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lean4Lean.VEnv.IsDefEqU.forallE_inv_labelled
/-- info: 'Lean4Lean.VEnv.IsDefEqU.indApp_inv_labelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lean4Lean.VEnv.IsDefEqU.indApp_inv_labelled
/-- info: 'Lean4Lean.VEnv.IsDefEqU.indApp_sort_inv_labelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lean4Lean.VEnv.IsDefEqU.indApp_sort_inv_labelled
/-- info: 'Lean4Lean.VEnv.IsDefEqU.indApp_forallE_inv_labelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lean4Lean.VEnv.IsDefEqU.indApp_forallE_inv_labelled
/-- info: 'Lean4Lean.VEnv.IsDefEqU.indApp_indApp_inv_labelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lean4Lean.VEnv.IsDefEqU.indApp_indApp_inv_labelled
/-- info: 'Lean4Lean.VEnv.injectiveAt_labelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lean4Lean.VEnv.injectiveAt_labelled
/-- info: 'Lean4Lean.Labelled.ctorLabel_of_defeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lean4Lean.Labelled.ctorLabel_of_defeq
/-- info: 'Lean4Lean.Labelled.iota_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lean4Lean.Labelled.iota_from
/-- info: 'Lean4Lean.Labelled.IsC1Iota.soundEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lean4Lean.Labelled.IsC1Iota.soundEq
/-- info: 'Lean4Lean.Labelled.IsPropRule.soundEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lean4Lean.Labelled.IsPropRule.soundEq
/-- info: 'Lean4Lean.Labelled.iota_fromP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lean4Lean.Labelled.iota_fromP
/-- info: 'Lean4Lean.Labelled.tele_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lean4Lean.Labelled.tele_inputs
/-- info: 'Lean4Lean.Labelled.ctorApp_tele' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lean4Lean.Labelled.ctorApp_tele
/-- info: 'Lean4Lean.Labelled.iota_toA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lean4Lean.Labelled.iota_toA
/-- info: 'Lean4Lean.Labelled.iota_fromA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lean4Lean.Labelled.iota_fromA
/-- info: 'Lean4Lean.Labelled.IsAuxIota.soundEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lean4Lean.Labelled.IsAuxIota.soundEq
/-- info: 'Lean4Lean.Labelled.RecSpecG.etaProj_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lean4Lean.Labelled.RecSpecG.etaProj_congr
/-- info: 'Lean4Lean.Labelled.iota_to' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lean4Lean.Labelled.iota_to
/-- info: 'Lean4Lean.Labelled.iota_fromG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lean4Lean.Labelled.iota_fromG
/-- info: 'Lean4Lean.Labelled.iota_fromAG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lean4Lean.Labelled.iota_fromAG
/-- info: 'Lean4Lean.Labelled.IsEtaIota.soundEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lean4Lean.Labelled.IsEtaIota.soundEq
/-- info: 'Lean4Lean.Labelled.quot_to' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lean4Lean.Labelled.quot_to
/-- info: 'Lean4Lean.Labelled.quot_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lean4Lean.Labelled.quot_from
/-- info: 'Lean4Lean.Labelled.quot_soundEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lean4Lean.Labelled.quot_soundEq
/-- info: 'Lean4Lean.Labelled.CtorSF.app' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lean4Lean.Labelled.CtorSF.app
/-- info: 'Lean4Lean.Labelled.projIota_soundEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lean4Lean.Labelled.projIota_soundEq
/-- info: 'Lean4Lean.Labelled.projEta_soundEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lean4Lean.Labelled.projEta_soundEq
/-- info: 'Lean4Lean.Labelled.soundTy_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lean4Lean.Labelled.soundTy_proj
/-- info: 'Lean4Lean.Labelled.indApp_interpX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lean4Lean.Labelled.indApp_interpX
/-- info: 'Lean4Lean.Labelled.ctorCodeX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lean4Lean.Labelled.ctorCodeX
/-- info: 'Lean4Lean.Labelled.iota_major_dom'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lean4Lean.Labelled.iota_major_dom'
/-- info: 'Lean4Lean.Labelled.iota_major_domA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lean4Lean.Labelled.iota_major_domA
