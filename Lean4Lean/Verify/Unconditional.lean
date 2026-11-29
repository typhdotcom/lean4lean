import Lean4Lean.Verify.Replay
import Lean4Lean.Theory.Typing.Labelled.Injective

/-!
The checker's soundness theorems with `VEnv.Injective` discharged by the labelled model
(`VEnv.injective`). Importing this file makes the instance available, so every `[VEnv.Injective]`
theorem applies without a hypothesis.
-/

namespace Lean4Lean

open Lean hiding Environment Exception
open Kernel

instance : VEnv.Injective := VEnv.injective

/-- `addDecl.WF` without hypotheses. -/
theorem addDecl.WF_unconditional {env : Environment} {ves : VEnvs} (wf : ves.WF env)
    (decl : Declaration) : (addDecl env decl (check := true) (fuel := {})).WF fun env' =>
      ∃ ves' : VEnvs, ves'.WF env' ∧ ∀ safety, ves.venv safety ≤ ves'.venv safety :=
  addDecl.WF wf decl

/-- `addDecls.venv_wf` without hypotheses: an environment `addDecls` returns from an empty start is
modelled at every safety level by a well-formed abstract environment. -/
theorem addDecls.venv_wf_unconditional {env env' : Environment}
    (hc : env.constants = {}) (hq : env.quotInit = false) {ds : List Declaration}
    (h : addDecls env ds = .ok env') (safety : DefinitionSafety) :
    ∃ venv : VEnv, TrEnv safety env' venv ∧ venv.WF :=
  addDecls.venv_wf hc hq h safety

end Lean4Lean
