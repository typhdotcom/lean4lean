import Lean4Lean.Theory.Typing.Env
import Lean4Lean.Theory.Typing.EnvLemmas
import Lean4Lean.Theory.Typing.Projection
import Lean4Lean.Theory.Typing.Iota
import Lean4Lean.Theory.Typing.Substitution

/-!
# The unfolding table of a declaration chain

`VDecl.table ds` reads each constant a definition (`def`, `mutualDef`) in `ds` declares as its
body. Along a well-formed chain it is a valid table for `LModel` (`VEnv.WF'.table_spec`), no entry
is a type former, and every defining equation of the environment is a table entry, the
quotient's rule, or an iota rule of a recorded block (`VEnv.WF'.defeqs_cases`).
-/

namespace Lean4Lean
open VExpr

/-- The table entries one declaration adds on top of `δ`. -/
def VDecl.unfolds : VDecl → (Name → Option VExpr) → Name → Option VExpr
  | .def ci, δ, n => if ci.name = n then some ci.value else δ n
  | .mutualDef cis, δ, n => match cis.find? (fun ci => decide (ci.name = n)) with
    | some ci => some ci.value
    | none => δ n
  | _, δ, n => δ n

/-- The unfolding table of a declaration chain, latest declaration first. -/
def VDecl.table : List VDecl → Name → Option VExpr
  | [] => fun _ => none
  | d :: ds => d.unfolds (table ds)

namespace VEnv

theorem addConsts_eq_addConstList : ∀ {env : VEnv} {cis : List VDefVal},
    env.addConsts cis = env.addConstList (cis.map fun ci => (ci.name, ci.toVConstant))
  | _, [] => rfl
  | env, ci :: cis => by
    simp only [addConsts, addConstList, List.foldlM_cons, List.map_cons] at *
    cases env.addConst ci.name ci.toVConstant with
    | none => rfl
    | some e => exact addConsts_eq_addConstList (env := e) (cis := cis)

theorem addConsts_fresh {env env' : VEnv} {cis : List VDefVal} (h : env.addConsts cis = some env') :
    ∀ ci ∈ cis, env.constants ci.name = none := fun ci hci => by
  rw [addConsts_eq_addConstList] at h
  exact addConstList_fresh h (ci.name, ci.toVConstant) (List.mem_map_of_mem hci)

theorem addConsts_nodup {env env' : VEnv} {cis : List VDefVal} (h : env.addConsts cis = some env') :
    (cis.map (·.name)).Nodup := by
  rw [addConsts_eq_addConstList] at h
  simpa [Function.comp_def] using addConstList_nodup h

theorem addConsts_defeqs_eq {env env' : VEnv} {cis : List VDefVal} (h : env.addConsts cis = some env') :
    env'.defeqs = env.defeqs := by
  rw [addConsts_eq_addConstList] at h; exact addConstList_defeqs' h

theorem addDefEqs_defeqs_cases : ∀ {env : VEnv} {cis : List VDefVal} {df},
    (env.addDefEqs cis).defeqs df → (∃ ci ∈ cis, df = ci.toDefEq) ∨ env.defeqs df
  | _, [], _, h => .inr h
  | env, ci :: cis, df, h => by
    rcases addDefEqs_defeqs_cases (env := env.addDefEq ci.toDefEq) (cis := cis) h with
      ⟨ci', hci', rfl⟩ | h | h
    · exact .inl ⟨ci', .tail _ hci', rfl⟩
    · exact .inl ⟨ci, .head _, h⟩
    · exact .inr h

theorem addDefEqs_defeqs_of_mem : ∀ {env : VEnv} {cis : List VDefVal} {ci},
    ci ∈ cis → (env.addDefEqs cis).defeqs ci.toDefEq
  | env, ci' :: cis, ci, h => by
    show ((env.addDefEq ci'.toDefEq).addDefEqs cis).defeqs _
    rcases List.mem_cons.1 h with rfl | h
    · exact addDefEqs_le.defeqs addDefEq_self
    · exact addDefEqs_defeqs_of_mem h

theorem addDefEqs_constants_eq : ∀ {env : VEnv} {cis : List VDefVal},
    (env.addDefEqs cis).constants = env.constants
  | _, [] => rfl
  | _, _ :: _ => addDefEqs_constants_eq (env := addDefEq ..)

theorem addDefEqList_defeqs_cases : ∀ {env : VEnv} {dfs : List VDefEq} {df},
    (env.addDefEqList dfs).defeqs df → df ∈ dfs ∨ env.defeqs df
  | _, [], _, h => .inr h
  | env, d :: dfs, df, h => by
    rcases addDefEqList_defeqs_cases (env := env.addDefEq d) (dfs := dfs) h with h | h | h
    · exact .inl (.tail _ h)
    · exact .inl (h ▸ .head _)
    · exact .inr h

/-- A recorded block is recorded under its first type. -/
theorem addBlock_inducts_first {env env' : VEnv} {d : VInductDecl} {T : VInductiveType}
    {Ts : List VInductiveType} (hT : d.types = T :: Ts) (h : env.addBlock d = some env') :
    env'.inducts T.name = some (d, 0) := by
  unfold addBlock at h; split at h <;> cases h
  simp [hT, List.findIdx?_cons]

theorem addQuot_cases {env env' : VEnv} (h : env.addQuot = some env') :
    env ≤ env' ∧ env'.inducts = env.inducts ∧
      ∀ df, env'.defeqs df → df = quotDefEq ∨ env.defeqs df := by
  refine ⟨?_, addQuot_inducts h, ?_⟩
  · simp [addQuot, Option.bind_eq_some_iff] at h
    obtain ⟨_, h1, _, h2, _, h3, _, h4, rfl⟩ := h
    exact (addConst_le h1).trans <| (addConst_le h2).trans <| (addConst_le h3).trans <|
      (addConst_le h4).trans addDefEq_le
  · simp [addQuot, Option.bind_eq_some_iff] at h
    obtain ⟨_, h1, _, h2, _, h3, _, h4, rfl⟩ := h
    rintro df (rfl | hdf)
    · exact .inl rfl
    · rw [addConst_defeqs h4, addConst_defeqs h3, addConst_defeqs h2, addConst_defeqs h1] at hdf
      exact .inr hdf

/-- What `addInduct` does, in pieces. -/
theorem addInduct_cases {env env' : VEnv} {d : VInductDecl} (h : env.addInduct d = some env') :
    ∃ envT envC envR, env.addConstList d.typeConsts = some envT ∧
      envT.addConstList d.ctorConsts = some envC ∧ envC.addConstList d.recConsts = some envR ∧
      (envR.addDefEqList d.iotaRules).addBlock d = some env' := by
  simp only [addInduct, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨envT, hT, envC, hC, envR, hR, hB⟩ := h
  exact ⟨envT, envC, envR, hT, hC, hR, hB⟩

end VEnv

theorem List.find?_name_of_nodup {n : Name} :
    ∀ {cis : List VDefVal}, (cis.map (·.name)).Nodup → ∀ ci ∈ cis, ci.name = n →
      cis.find? (fun ci => decide (ci.name = n)) = some ci
  | ci' :: cis, hnd, ci, hci, rfl => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hci with rfl | hci
    · simp
    · have hne : ci'.name ≠ ci.name := fun e => hnd.1 (e ▸ List.mem_map_of_mem hci)
      rw [List.find?_cons, decide_eq_false hne]
      exact List.find?_name_of_nodup hnd.2 ci hci rfl

theorem List.find?_name_none {n : Name} {cis : List VDefVal} (h : ∀ ci ∈ cis, ci.name ≠ n) :
    cis.find? (fun ci => decide (ci.name = n)) = none :=
  List.find?_eq_none.2 fun ci hci => by simpa using h ci hci

namespace VEnv.WF'
variable {ds : List VDecl} {env : VEnv}

/-- **The table along a well-formed chain**: every entry is a constant's body, the constant
unfolds to it, and it is not a type former. -/
theorem table_spec (H : VEnv.WF' ds env) :
    ∀ {c b}, VDecl.table ds c = some b → ∃ ci, env.constants c = some ci ∧
      env.IsDefEq ci.uvars [] (.const c (VLevel.params ci.uvars)) b ci.type ∧
      env.inducts c = none := by
  induction H with
  | empty => intro _ _ h; cases h
  | @decl d env' ds env hd hw ih =>
    have hord : env.Ordered := VEnv.WF.ordered ⟨_, hw⟩
    -- an old entry carries over along `env ≤ env'` when `env'` records no new block for it
    have old : ∀ {c b}, VDecl.table ds c = some b → env ≤ env' → env'.inducts c = env.inducts c →
        ∃ ci, env'.constants c = some ci ∧
          env'.IsDefEq ci.uvars [] (.const c (VLevel.params ci.uvars)) b ci.type ∧
          env'.inducts c = none := fun h hle hi =>
      let ⟨ci, h1, h2, h3⟩ := ih h
      ⟨ci, hle.constants h1, h2.mono hle, hi.trans h3⟩
    have hle := hd.le
    intro c b h
    cases hd with
    | «axiom» _ h1 | «opaque» _ h1 =>
      exact old h hle (by rw [VEnv.addConst_inducts h1])
    | «example» => exact ih h
    | quot _ h1 => exact old h hle (by rw [VEnv.addQuot_inducts h1])
    | @«def» env₁ _ ci hci h1 =>
      simp only [VDecl.table, VDecl.unfolds] at h
      split at h
      · rename_i e; subst e; cases h
        have hc : (env₁.addDefEq ci.toDefEq).constants ci.name = some ci.toVConstant :=
          VEnv.addDefEq_le.constants (VEnv.addConst_self h1)
        refine ⟨_, hc, ?_, by
          show env₁.inducts ci.name = none
          rw [VEnv.addConst_inducts h1]
          cases hi : env.inducts ci.name with
          | none => rfl
          | some _ =>
            obtain ⟨ci', hc'⟩ := VEnv.WF.constants_of_inducts ⟨_, hw⟩ hi
            unfold VEnv.addConst at h1; rw [hc'] at h1; cases h1⟩
        have hwf : ci.toDefEq.WF (env₁.addDefEq ci.toDefEq) := by
          refine ⟨?_, hci.mono ((VEnv.addConst_le h1).trans VEnv.addDefEq_le)⟩
          exact VEnv.HasType.const0 hc ((VEnv.IsDefEq.isType hord (Γ := []) trivial hci).mono
            ((VEnv.addConst_le h1).trans VEnv.addDefEq_le))
        exact VEnv.IsDefEq.extra0 VEnv.addDefEq_self hwf
      · exact old h hle (by show env₁.inducts c = _; rw [VEnv.addConst_inducts h1])
    | @mutualDef cis env₁ _ h0 h1 h2 =>
      simp only [VDecl.table, VDecl.unfolds] at h
      split at h
      · rename_i ci hf; cases h
        have hmem := List.mem_of_find?_eq_some hf
        have hname : ci.name = c := by simpa using List.find?_some hf
        subst hname
        have hc : (env₁.addDefEqs cis).constants ci.name = some ci.toVConstant := by
          rw [VEnv.addDefEqs_constants_eq]; exact VEnv.addConsts_constants h1 ci hmem
        refine ⟨_, hc, ?_, by
          show (env₁.addDefEqs cis).inducts ci.name = none
          rw [VEnv.addDefEqs_inducts, VEnv.addConsts_inducts h1]
          cases hi : env.inducts ci.name with
          | none => rfl
          | some _ =>
            obtain ⟨ci', hc'⟩ := VEnv.WF.constants_of_inducts ⟨_, hw⟩ hi
            rw [VEnv.addConsts_fresh h1 ci hmem] at hc'; cases hc'⟩
        have hle' : env₁ ≤ env₁.addDefEqs cis := VEnv.addDefEqs_le
        have hdf : (env₁.addDefEqs cis).defeqs ci.toDefEq := VEnv.addDefEqs_defeqs_of_mem hmem
        have hwf : ci.toDefEq.WF (env₁.addDefEqs cis) :=
          ⟨VEnv.HasType.const0 hc (((h0 ci hmem).mono (VEnv.addConsts_le h1)).mono hle'),
            (h2 ci hmem).mono hle'⟩
        exact VEnv.IsDefEq.extra0 hdf hwf
      · exact old h hle (by
          show (env₁.addDefEqs cis).inducts c = _
          rw [VEnv.addDefEqs_inducts, VEnv.addConsts_inducts h1])
    | @induct _ _ dcl hdW _ h1 =>
      obtain ⟨ci, hc, hu, hi⟩ := ih h
      refine ⟨ci, hle.constants hc, hu.mono hle, ?_⟩
      obtain ⟨envT, envC, envR, hT, hC, hR, hB⟩ := VEnv.addInduct_cases h1
      cases hi' : env'.inducts c with
      | none => rfl
      | some p =>
        rcases VEnv.addBlock_inducts hB hi' with h' | ⟨-, T, hT', rfl⟩
        · rw [VEnv.addDefEqList_inducts, VEnv.addConstList_inducts hR,
            VEnv.addConstList_inducts hC, VEnv.addConstList_inducts hT, hi] at h'
          cases h'
        · have := VEnv.addConstList_fresh hT (T.name, ⟨dcl.uvars, T.type⟩)
            (List.mem_map.2 ⟨T, List.mem_of_getElem? hT', rfl⟩)
          rw [hc] at this; cases this

/-- **Every defining equation of a well-formed chain** is a table entry's, the quotient's rule,
or an iota rule of a block the environment records. -/
theorem defeqs_cases (H : VEnv.WF' ds env) :
    ∀ {df}, env.defeqs df →
      (∃ c ci, VDecl.table ds c = some df.rhs ∧ df.lhs = .const c (VLevel.params df.uvars) ∧
        env.constants c = some ci ∧ ci.uvars = df.uvars) ∨
      df = quotDefEq ∨ ∃ s d t, env.inducts s = some (d, t) ∧ df ∈ d.iotaRules := by
  induction H with
  | empty => intro _ h; cases h
  | @decl d env' ds env hd hw ih =>
    have hle := hd.le
    -- an old equation carries over when the table does not change at its constant
    have old : ∀ {df}, env.defeqs df →
        (∀ c, env.constants c ≠ none → d.unfolds (VDecl.table ds) c = VDecl.table ds c) →
        (∃ c ci, (d :: ds |> VDecl.table) c = some df.rhs ∧
          df.lhs = .const c (VLevel.params df.uvars) ∧
          env'.constants c = some ci ∧ ci.uvars = df.uvars) ∨
        df = quotDefEq ∨ ∃ s d t, env'.inducts s = some (d, t) ∧ df ∈ d.iotaRules :=
      fun hdf hu => match ih hdf with
        | .inl ⟨c, ci, h1, h2, h3, h4⟩ =>
          .inl ⟨c, ci, by simp only [VDecl.table]; rw [hu c (by simp [h3])]; exact h1, h2,
            hle.constants h3, h4⟩
        | .inr (.inl h) => .inr (.inl h)
        | .inr (.inr ⟨s, d, t, h1, h2⟩) => .inr (.inr ⟨s, d, t, hle.inducts h1, h2⟩)
    intro df hdf
    cases hd with
    | «axiom» _ h1 | «opaque» _ h1 =>
      exact old (VEnv.addConst_defeqs h1 ▸ hdf) (fun _ _ => rfl)
    | «example» => exact ih hdf
    | quot _ h1 =>
      rcases (VEnv.addQuot_cases h1).2.2 df hdf with rfl | hdf
      · exact .inr (.inl rfl)
      · exact old hdf (fun _ _ => rfl)
    | @«def» env₁ _ ci hci h1 =>
      have hu : ∀ c, env.constants c ≠ none →
          (VDecl.def ci).unfolds (VDecl.table ds) c = VDecl.table ds c := fun c hc => by
        simp only [VDecl.unfolds]
        rw [ite_eq_right]
        rintro rfl
        unfold VEnv.addConst at h1; split at h1
        · cases h1
        · exact hc ‹_›
      rcases hdf with rfl | hdf
      · refine .inl ⟨ci.name, ci.toVConstant, ?_, rfl,
          VEnv.addDefEq_le.constants (VEnv.addConst_self h1), rfl⟩
        simp [VDecl.table, VDecl.unfolds, VDefVal.toDefEq]
      · exact old (VEnv.addConst_defeqs h1 ▸ hdf) hu
    | @mutualDef cis env₁ _ h0 h1 h2 =>
      have hu : ∀ c, env.constants c ≠ none →
          (VDecl.mutualDef cis).unfolds (VDecl.table ds) c = VDecl.table ds c := fun c hc => by
        simp only [VDecl.unfolds]
        rw [List.find?_name_none (n := c) fun ci hci e => hc (e ▸ VEnv.addConsts_fresh h1 ci hci)]
      rcases VEnv.addDefEqs_defeqs_cases hdf with ⟨ci, hci, rfl⟩ | hdf
      · refine .inl ⟨ci.name, ci.toVConstant, ?_, rfl, by
          rw [VEnv.addDefEqs_constants_eq]; exact VEnv.addConsts_constants h1 ci hci, rfl⟩
        simp only [VDecl.table, VDecl.unfolds]
        rw [List.find?_name_of_nodup (VEnv.addConsts_nodup h1) ci hci rfl]; rfl
      · exact old (VEnv.addConsts_defeqs_eq h1 ▸ hdf) hu
    | @induct _ _ dcl hdW _ h1 =>
      obtain ⟨envT, envC, envR, hT, hC, hR, hB⟩ := VEnv.addInduct_cases h1
      rw [VEnv.addBlock_defeqs hB] at hdf
      rcases VEnv.addDefEqList_defeqs_cases hdf with hdf | hdf
      · obtain ⟨T, Ts, hTs⟩ : ∃ T Ts, dcl.types = T :: Ts := by
          cases e : dcl.types with
          | nil => exact absurd e hdW.nonempty
          | cons T Ts => exact ⟨T, Ts, rfl⟩
        exact .inr (.inr ⟨T.name, dcl, 0, VEnv.addBlock_inducts_first hTs hB, hdf⟩)
      · rw [VEnv.addConstList_defeqs' hR, VEnv.addConstList_defeqs' hC,
          VEnv.addConstList_defeqs' hT] at hdf
        exact old hdf (fun _ _ => rfl)

end VEnv.WF'
end Lean4Lean
