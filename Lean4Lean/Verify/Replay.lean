import Lean4Lean.Verify.Environment

/-!
Checked addition of a list of declarations (`addDecls`), and its well-formedness: the fold of
`addDecl.WF`. An environment with no constants and no quotient is modelled by the empty abstract
environment (`VEnvs.WF.empty`), so every environment `addDecls` returns from such a start is
modelled by a well-formed one (`addDecls.venv_wf`).
-/

namespace Lean4Lean

open Lean hiding Environment Exception
open Kernel

/-- Add the declarations in order, checking each, with the default fuel. -/
def addDecls (env : Environment) : List Declaration → Except Exception Environment
  | [] => pure env
  | d :: ds => addDecl env d >>= (addDecls · ds)

theorem VEnv.HasPrimitives.empty : VEnv.empty.HasPrimitives := by
  have hc : ∀ n, ¬VEnv.empty.contains n := fun _ ⟨_, h⟩ => nomatch h
  intro p hp
  simp only [primSpecs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;>
  first
  | exact fun h => (hc _ h).elim
  | exact fun _ h => nomatch h

/-- The empty abstract environment models an environment with no constants and no quotient. -/
theorem VEnvs.WF.empty {env : Environment}
    (hc : env.constants = {}) (hq : env.quotInit = false) : VEnvs.WF env ⟨fun _ => .empty⟩ where
  tr := by unfold TrEnv; rw [hc, hq]; exact .empty
  hasPrimitives := .empty
  safePrimitives := fun h => by
    rw [Kernel.Environment.find?, hc, SMap.WF.empty.find?'_eq_find?] at h
    simp [SMap.find?] at h
  mono := fun _ => .rfl

/-- Successful checked addition of a list of declarations preserves well-formedness and extends
every safety-indexed abstract environment. -/
theorem addDecls.WF [VEnv.Injective] {env : Environment} {ves : VEnvs} (wf : ves.WF env) :
    ∀ ds : List Declaration, (addDecls env ds).WF fun env' =>
      ∃ ves' : VEnvs, ves'.WF env' ∧ ∀ safety, ves.venv safety ≤ ves'.venv safety
  | [] => .pure ⟨ves, wf, fun _ => .rfl⟩
  | d :: ds =>
    (addDecl.WF wf d).bind fun _ ⟨_, wf₁, h₁⟩ =>
      (addDecls.WF wf₁ ds).mono fun _ ⟨ves₂, wf₂, h₂⟩ =>
        ⟨ves₂, wf₂, fun s => (h₁ s).trans (h₂ s)⟩

/-- An environment that `addDecls` returns, starting from one with no constants and no quotient,
is modelled at every safety level by a well-formed abstract environment. -/
theorem addDecls.venv_wf [VEnv.Injective] {env env' : Environment}
    (hc : env.constants = {}) (hq : env.quotInit = false) {ds : List Declaration}
    (h : addDecls env ds = .ok env') (safety : DefinitionSafety) :
    ∃ venv : VEnv, TrEnv safety env' venv ∧ venv.WF :=
  have ⟨_, wf', _⟩ := addDecls.WF (VEnvs.WF.empty hc hq) ds _ h
  ⟨_, wf'.tr, wf'.tr.wf⟩

end Lean4Lean
