import Lean4Lean.Theory.Typing.Labelled.IotaProp
import Lean4Lean.Theory.Typing.Labelled.AuxSpecs

/-!
# Auxiliary recursors' specs from a well-formed environment

Under the remaining hypotheses every well-formed environment has unique typing and Π-injectivity
(`WF.typingInv_of_rules`), so the fields of `RecSpecA0` are read off the environment itself: the
recursor's telescope from its type, its iota rule's sides by λ-inversion, the arguments of the
recursor, of the earlier constructor at the head and of the earlier type former at the major
premise by inverting their applications, and the head's labels from the auxiliary constructor's
check (`AuxWF`, `FieldsWF`).
-/

namespace Lean4Lean
open VExpr Labelled

namespace VEnv

section
variable (hq : QuotSound)
include hq

/-- **`RecSpecA0` at the recursor of each auxiliary type of a recorded block that eliminates
into any sort**, given the rule hypotheses. -/
theorem WF.recSpecA0_of_rules {env : VEnv} (hwf : env.WF) {s d t j Tj}
    (hs : env.inducts s = some (d, t)) (hlarge : d.LargeElim) (hj : d.allTypes[j]? = some Tj)
    (hjt : d.types.length ≤ j) (M : LModel) (hM : M.env = env) :
    @RecSpecA0 M (d.recName j) d j Tj := by
  subst hM
  have henv : M.env.Ordered := hwf.ordered
  obtain ⟨hconst, hdfs⟩ := hwf.recBlock hs
  obtain ⟨env₀, envT, henv₀, hdW, hT, hleT, -⟩ := hwf.inducts hs
  have hle0 : env₀ ≤ M.env := (VEnv.addConstList_le hT).trans hleT
  have hcspec : ∀ {s d' t T c}, env₀.inducts s = some (d', t) → d'.types[t]? = some T →
      c ∈ T.ctors → CtorSpec c.name d' t T c := fun h1 h2 h3 =>
    hwf.ctorSpec_of_rules hq M.U (hle0.inducts h1) h2 h3 M rfl rfl
  refine RecSpecA0.of_env henv (fun U => WF.typingInv_of_rules hq hwf U)
    (fun U _ _ _ _ hΓ h1 h2 => WF.sort_uniq_of_rules hq hwf U hΓ h1 h2) .rfl henv₀ hdW hT
    hleT (hconst j Tj hj) (fun hq => ?_) (fun hq => hdfs _ (VInductDecl.iotaRule_mem hq))
    ⟨s, t, hs⟩ (fun H => hwf.rec_not_ctor hs hj H) (fun {d' j' Tj'} H => ?_)
    (hwf.allCtorNames_nodup hs) hcspec (fun h1 h2 h3 => (hcspec h1 h2 h3).1.defeq) hlarge hj hjt
    |>.1
  · obtain ⟨⟨hl, -⟩, hr, -⟩ := henv.isType.2 (hdfs _ (VInductDecl.iotaRule_mem hq))
    exact ⟨hl, hr⟩
  · obtain ⟨rfl, rfl⟩ := WF.recName_inj hwf hs H.ind.inducts hj
      (VInductDecl.allTypes_getElem?_of_types H.ind.type) H.name.symm
    have := (List.getElem?_eq_some_iff.1 H.ind.type).1
    omega

/-- **`RecSpecA` at the recursor of each auxiliary type of a recorded block that eliminates into
any sort**, given the rule hypotheses. -/
theorem WF.recSpecA_of_rules {env : VEnv} (hwf : env.WF) {s d t j Tj}
    (hs : env.inducts s = some (d, t)) (hlarge : d.LargeElim) (hj : d.allTypes[j]? = some Tj)
    (hjt : d.types.length ≤ j) (M : LModel) (hM : M.env = env) :
    @RecSpecA M (d.recName j) d j Tj := by
  refine ⟨WF.recSpecA0_of_rules hq hwf hs hlarge hj hjt M hM, fun {d' j' Tj'} H => ?_⟩
  subst hM
  obtain ⟨s', t', hs'⟩ := H.blk
  obtain ⟨rfl, rfl⟩ := WF.recName_inj hwf hs' hs H.ty hj H.name
  exact ⟨rfl, rfl, Option.some.inj (H.ty.symm.trans hj)⟩

end

end VEnv

end Lean4Lean
