import Lean4Lean.Theory.Typing.Labelled.EnvInd
import Lean4Lean.Theory.Typing.Labelled.EnvQuot
import Lean4Lean.Theory.Typing.Injectivity

/-!
# `VEnv.Injective` from the labelled model

`VEnv.Injective` is `VEnv.InjectiveAt` at every well-formed environment and level bound
(`VEnv.injective_iff`), which every chain's labelled model gives (`VEnv.injective`). It also
follows from each declaration step's `Obligations` (`VEnv.injective_of_steps`). Only the statement
of the class comes from `Injectivity`.
-/

namespace Lean4Lean.VEnv

theorem Injective.of_injectiveAt (h : ∀ env : VEnv, env.WF → ∀ U, env.InjectiveAt U) :
    VEnv.Injective where
  forallE_inv_stratified hwf hΓ h1 h2 h3 := (h _ hwf _).forallE_inv_stratified hΓ h1 h2 h3
  indApp_inv hwf hΓ hs ht hls₁ hlen₁ hls₂ hlen₂ hA₁ hI₁ hA₂ hI₂ h1 h2 H :=
    (h _ hwf _).indApp_inv hΓ hs ht hls₁ hlen₁ hls₂ hlen₂ hA₁ hI₁ hA₂ hI₂ h1 h2 H

theorem Injective.injectiveAt (h : VEnv.Injective) {env : VEnv} (hwf : env.WF) (U : Nat) :
    env.InjectiveAt U where
  forallE_inv_stratified hΓ h1 h2 h3 := @Injective.forallE_inv_stratified h _ _ _ _ _ _ _ _ _ _ _
    hwf hΓ h1 h2 h3
  indApp_inv hΓ hs ht hls₁ hlen₁ hls₂ hlen₂ hA₁ hI₁ hA₂ hI₂ h1 h2 H :=
    @Injective.indApp_inv h _ _ _ _ _ _ _ _ _ _ _ _ _ hwf hΓ hs ht hls₁ hlen₁ hls₂ hlen₂ hA₁ hI₁
      hA₂ hI₂ h1 h2 H

theorem injective_iff : VEnv.Injective ↔ ∀ env : VEnv, env.WF → ∀ U, env.InjectiveAt U :=
  ⟨fun h _ hwf U => h.injectiveAt hwf U, Injective.of_injectiveAt⟩

/-- **`VEnv.Injective`, given each declaration step's obligations.** -/
theorem injective_of_steps (H : StepObligations) : VEnv.Injective :=
  .of_injectiveAt fun _ hwf U => hwf.injectiveAt H U

/-- **`projIota` and `projEta` are sound at every chain's model.** -/
theorem projRules : ProjIotaSound ∧ ProjEtaSound :=
  ⟨projIotaSound quotSound, projEtaSound quotSound⟩

/-- **`VEnv.Injective`**: Π-injectivity and inductive-application injectivity at every well-formed
environment. -/
theorem injective : VEnv.Injective :=
  .of_injectiveAt fun _ hwf U => hwf.injectiveAt_of_rules quotSound U

end Lean4Lean.VEnv
