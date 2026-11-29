import Lean4Lean.Theory.Typing.Labelled.EnvIota
import Lean4Lean.Theory.Typing.Labelled.QuotIota

/-!
# The quotient's rule, at every well-formed environment

A chain whose environment has the quotient's rule ran `addQuot`, and only that step adds the rule
(an iota rule's type ends in an application, the rule's in a variable). The quotient's names are
fresh when it runs, and every other step adds only fresh names, so the model reads them only
through the quotient's clauses (`WF'.quotEnv`, `QuotSpec`). The rule is then sound
(`quot_soundEq`), so `QuotSound` holds outright (`VEnv.quotSound`).
-/

namespace Lean4Lean
open VExpr Labelled

/-- A term's body under its leading Π-binders. -/
def VExpr.forallBody : VExpr → VExpr
  | .forallE _ b => b.forallBody
  | e => e

theorem VExpr.forallBody_foralls : ∀ (Bs : List VExpr) (X : VExpr),
    (VExpr.foralls Bs X).forallBody = X.forallBody
  | [], _ => rfl
  | _ :: Bs, X => forallBody_foralls Bs X

/-- No iota rule is the quotient's rule: its type ends in an application. -/
theorem iotaRule_ne_quotDefEq {d : VInductDecl} {ls : List VLevel} {v : VLevel}
    {recLs : List VLevel} {q j : Nat} {c : VConstructor} :
    d.iotaRule ls v recLs q j c ≠ quotDefEq := by
  intro h
  have := congrArg (fun df => df.type.forallBody) h
  simp only [VInductDecl.iotaRule, VExpr.forallBody_foralls, quotDefEq_eq] at this
  cases this

theorem iotaRules_ne_quotDefEq {d : VInductDecl} {df : VDefEq} (h : df ∈ d.iotaRules) :
    df ≠ quotDefEq := by
  unfold VInductDecl.iotaRules at h
  obtain ⟨⟨⟨j, c⟩, q⟩, -, rfl⟩ := List.mem_map.1 h
  exact iotaRule_ne_quotDefEq

theorem toDefEq_ne_quotDefEq {ci : VDefVal} : ci.toDefEq ≠ quotDefEq := by
  intro h
  have := congrArg VDefEq.lhs h
  simp only [VDefVal.toDefEq, quotDefEq_eq] at this
  cases this

namespace VEnv

/-- What a chain that has run `addQuot` records about the quotient's names. -/
structure QuotEnv (ds : List VDecl) (env : VEnv) : Prop where
  quotC : env.constants ``Quot = some quotConst
  mkC : env.constants ``Quot.mk = some quotMkConst
  liftC : env.constants ``Quot.lift = some quotLiftConst
  indC : env.constants ``Quot.ind = some quotIndConst
  table : ∀ n ∈ quotNames, VDecl.table ds n = none
  inducts : ∀ n ∈ quotNames, env.inducts n = none
  blocks : ∀ {s d t}, env.inducts s = some (d, t) → ∀ n ∈ quotNames,
    n ∉ (d.ctorConsts ++ d.recConsts).map (·.1)

theorem QuotEnv.const (h : QuotEnv ds env) : ∀ n ∈ quotNames, ∃ ci, env.constants n = some ci := by
  intro n hn
  simp only [quotNames, List.mem_cons, List.mem_nil_iff, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact ⟨_, h.quotC⟩
  · exact ⟨_, h.mkC⟩
  · exact ⟨_, h.liftC⟩
  · exact ⟨_, h.indC⟩

theorem addQuot_facts {E E' : VEnv} (h : E.addQuot = some E') :
    (∀ n ∈ quotNames, E.constants n = none) ∧
    E'.constants ``Quot = some quotConst ∧ E'.constants ``Quot.mk = some quotMkConst ∧
    E'.constants ``Quot.lift = some quotLiftConst ∧ E'.constants ``Quot.ind = some quotIndConst := by
  simp only [addQuot, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨E1, h1, E2, h2, E3, h3, E4, h4, h5⟩ := h
  cases Option.some.inj h5
  have l1 := addConst_le h1; have l2 := addConst_le h2; have l3 := addConst_le h3
  have l4 := addConst_le h4
  have hl : E4 ≤ E4.addDefEq quotDefEq := addDefEq_le
  have fresh {X Y : VEnv} {n : Name} (hXY : X ≤ Y) (hY : Y.constants n = none) :
      X.constants n = none := by
    cases e : X.constants n with
    | none => rfl
    | some _ => rw [hXY.constants e] at hY; cases hY
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    simp only [quotNames, List.mem_cons, List.mem_nil_iff, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact addConst_fresh h1
    · exact fresh l1 (addConst_fresh h2)
    · exact fresh (l1.trans l2) (addConst_fresh h3)
    · exact fresh (l1.trans (l2.trans l3)) (addConst_fresh h4)
  · exact (l2.trans (l3.trans (l4.trans hl))).constants (addConst_self h1)
  · exact (l3.trans (l4.trans hl)).constants (addConst_self h2)
  · exact (l4.trans hl).constants (addConst_self h3)
  · exact hl.constants (addConst_self h4)

/-- **A chain with the quotient's rule ran `addQuot`**, and no other step reads its names. -/
theorem WF'.quotEnv : ∀ {ds : List VDecl} {env : VEnv}, WF' ds env → env.defeqs quotDefEq →
    QuotEnv ds env
  | _, _, .empty, hdf => nomatch hdf
  | d :: ds, E', .decl (env := E) hd h, hdf => by
    have hwf : E.WF := ⟨_, h⟩
    -- the rule was already there: the step adds only fresh names
    have old (hE : E.defeqs quotDefEq) : QuotEnv (d :: ds) E' := by
      have ih := h.quotEnv hE
      refine ⟨hd.le.constants ih.quotC, hd.le.constants ih.mkC, hd.le.constants ih.liftC,
        hd.le.constants ih.indC, fun n hn => ?_, fun n hn => ?_, fun {s d' t} hs n hn => ?_⟩
      · obtain ⟨ci, hc⟩ := ih.const n hn
        exact (unfolds_old hd hc _).trans (ih.table n hn)
      · obtain ⟨ci, hc⟩ := ih.const n hn
        exact (inducts_old hd hc).trans (ih.inducts n hn)
      · cases h0 : E.inducts s with
        | some p =>
          cases (hd.le.inducts h0).symm.trans hs
          exact ih.blocks h0 n hn
        | none =>
          obtain ⟨dcl, rfl, rfl, -⟩ := step_block hd hs fun h' => by rw [h0] at h'; cases h'
          cases hd with | induct _ _ h1 =>
          obtain ⟨envT, envC, envR, hT, hC, hR, hB⟩ := VEnv.addInduct_cases h1
          intro hm
          have hTn : envT.constants n = none := by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
            rcases List.mem_append.1 hp with hp | hp
            · exact VEnv.addConstList_fresh hC p hp
            · cases e : envT.constants p.1 with
              | none => rfl
              | some _ =>
                have := VEnv.addConstList_fresh hR p hp
                rw [(VEnv.addConstList_le hC).constants e] at this; cases this
          obtain ⟨ci, hc⟩ := ih.const n hn
          rw [(VEnv.addConstList_le hT).constants hc] at hTn; cases hTn
    cases hd with
    | «axiom» _ h1 | «opaque» _ h1 => exact old (VEnv.addConst_defeqs h1 ▸ hdf)
    | «example» => exact old hdf
    | @«def» env₁ _ ci _ h1 =>
      rcases hdf with e | hdf
      · exact absurd e.symm toDefEq_ne_quotDefEq
      · exact old (VEnv.addConst_defeqs h1 ▸ hdf)
    | @mutualDef cis env₁ _ _ h1 _ =>
      rcases VEnv.addDefEqs_defeqs_cases hdf with ⟨ci, -, e⟩ | hdf
      · exact absurd e.symm toDefEq_ne_quotDefEq
      · exact old (VEnv.addConsts_defeqs_eq h1 ▸ hdf)
    | @induct _ _ dcl _ _ h1 =>
      obtain ⟨envT, envC, envR, hT, hC, hR, hB⟩ := VEnv.addInduct_cases h1
      rw [VEnv.addBlock_defeqs hB] at hdf
      rcases VEnv.addDefEqList_defeqs_cases hdf with hdf | hdf
      · exact absurd rfl (iotaRules_ne_quotDefEq hdf)
      · rw [VEnv.addConstList_defeqs' hR, VEnv.addConstList_defeqs' hC,
          VEnv.addConstList_defeqs' hT] at hdf
        exact old hdf
    | quot _ h1 =>
      obtain ⟨hfresh, hQ, hM, hL, hI⟩ := addQuot_facts h1
      have hin {n} (hn : n ∈ quotNames) : E.inducts n = none := by
        cases e : E.inducts n with
        | none => rfl
        | some _ =>
          obtain ⟨_, hc⟩ := hwf.inducts_constant e
          rw [hfresh n hn] at hc; cases hc
      refine ⟨hQ, hM, hL, hI, fun n hn => h.table_none (hfresh n hn), fun n hn => ?_,
        fun {s d' t} hs n hn hm => ?_⟩
      · rw [VEnv.addQuot_inducts h1]; exact hin hn
      · rw [VEnv.addQuot_inducts h1] at hs
        obtain ⟨_, hc⟩ := h.block_const hs hm
        rw [hfresh n hn] at hc; cases hc

/-- **The model of a chain with the quotient's rule reads off its quotient.** -/
theorem WF'.quotSpec {ds : List VDecl} {env : VEnv} (h : WF' ds env) (U : Nat)
    (hdf : env.defeqs quotDefEq) : @QuotSpec (chainModel h U) := by
  letI := chainModel h U
  have hQ := h.quotEnv hdf
  have hwf : env.WF := ⟨_, h⟩
  refine ⟨hQ.quotC, hQ.mkC, hQ.liftC, hQ.indC, hdf, hQ.table, hQ.inducts,
    fun n hn {d t T c} hc => ?_, fun n hn {s d t j T} hs hj e => ?_⟩
  · have hT := hc.ind
    refine hQ.blocks hT.inducts n hn (List.mem_map.2 ⟨(c.name, ⟨d.uvars, c.type⟩), ?_, hc.name⟩)
    refine List.mem_append_left _ (List.mem_map.2 ⟨(t, c), ?_, rfl⟩)
    exact VInductDecl.mem_ctors_iff.2 ⟨T, hT.type, hc.mem⟩
  · refine hQ.blocks hs n hn (List.mem_map.2 ⟨(d.recName j,
      ⟨d.recUVars, d.recType d.recLevels d.motiveLevel j T⟩), List.mem_append_right _ ?_, e⟩)
    unfold VInductDecl.recConsts
    refine List.mem_map.2 ⟨(T, j), ?_, rfl⟩
    exact List.mem_zipIdx_iff_getElem?.2 hj

/-- **The quotient's rule is sound at every chain's model.** -/
theorem quotSound : QuotSound := by
  intro ds env h U
  letI := chainModel h U
  intro ls u hdf hls hlen _ hL hR
  exact @quot_soundEq (chainModel h U) (h.quotSpec U hdf) ls hls hlen hL.pin hR.pin hR.ty

end VEnv
end Lean4Lean
