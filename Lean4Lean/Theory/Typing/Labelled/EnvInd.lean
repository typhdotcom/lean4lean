import Lean4Lean.Theory.Typing.Labelled.Specs
import Lean4Lean.Theory.Typing.Labelled.EnvTable

/-!
# Along the environment

The labelled model at a well-formed chain `ds` takes the chain's unfolding table `VDecl.table ds`
(`VEnv.chainModel`), which needs no hypothesis (`VEnv.WF'.table_spec`). Its interface reduces
to `Obligations`: `LabelledSound` with the unfolding family of `extra` discharged, since every
other defining equation of a well-formed environment is the quotient's rule or an iota rule
(`VEnv.WF'.defeqs_cases`).

`Good env` collects what one environment's model gives at every level bound: unique typing and
Π-injectivity (`VEnv.TypingInv`), both fields of `VEnv.Injective` (`VEnv.InjectiveAt`), and
`CtorSpec0` for every recorded constructor (`VEnv.CtorFacts`). It holds along every chain whose
steps discharge their `Obligations` (`VEnv.WF'.good`): a constructor's spec is read in its block's
`envT`, the earlier environment extended by axioms, whose `Good` comes from the same induction.
Constructor names are unique in a well-formed environment (`VEnv.WF'.ctor_unique`), so these specs
are `CtorSpec` (`VEnv.WF.ctorSpec`).

The semantic obligations are stated at the whole environment `env'` of each step, not at its new
declaration: `Interp` at `env'` reads stages that mention `env'`'s new constants, so no field
of `LabelledSound` at `env` constrains the same field at `env'`.
-/

namespace Lean4Lean
open VExpr Labelled

namespace VEnv

/-- The labelled model at a well-formed chain, with the chain's unfolding table. -/
theorem WF'.table_unfold {ds : List VDecl} {env : VEnv} (h : VEnv.WF' ds env) {c b}
    (hb : VDecl.table ds c = some b) : ∃ ci, env.constants c = some ci ∧
      env.IsDefEq ci.uvars [] (.const c (VLevel.params ci.uvars)) b ci.type :=
  let ⟨ci, h1, h2, _⟩ := h.table_spec hb; ⟨ci, h1, h2⟩

abbrev chainModel {ds : List VDecl} {env : VEnv} (h : VEnv.WF' ds env) (U : Nat) : LModel :=
  labelledModel env U (VEnv.WF.ordered ⟨ds, h⟩) (VDecl.table ds) h.table_unfold

/-- `CtorSpec0` for every constructor `env` records, in every model of `env` at `U`. -/
def CtorFacts (env : VEnv) (U : Nat) : Prop :=
  ∀ {s d t T c}, env.inducts s = some (d, t) → d.types[t]? = some T → c ∈ T.ctors →
    ∀ M : LModel, M.env = env → M.U = U → @CtorSpec0 M c.name d t T c

end VEnv

namespace Labelled

/-- **What a chain's model still asks**: `LabelledSound` without the unfolding family of
`extra`, which `VEnv.WF'.defeqs_cases` reduces to the quotient's rule and the iota rules. -/
class Obligations [LModel] : Prop where
  body_ty : ∀ {c b ci} {ls : List VLevel}, LModel.δ c = some b →
    LModel.env.constants c = some ci → (∀ l ∈ ls, l.WF LModel.U) → ls.length = ci.uvars →
    SoundTy [] (b.instL ls) (ci.type.instL ls)
  /-- The types of the table's constants, which their unfolding rules need. -/
  type_ty : ∀ {c b ci} {ls : List VLevel}, LModel.δ c = some b →
    LModel.env.constants c = some ci → (∀ l ∈ ls, l.WF LModel.U) → ls.length = ci.uvars →
    ∃ u, SoundTy [] (ci.type.instL ls) (.sort u)
  body_levels : ∀ {c b ci} {ls ls' : List VLevel}, LModel.δ c = some b →
    LModel.env.constants c = some ci → (∀ l ∈ ls, l.WF LModel.U) →
    (∀ l ∈ ls', l.WF LModel.U) → ls.length = ci.uvars → List.Forall₂ (· ≈ ·) ls ls' →
    SoundEq [] (b.instL ls) (b.instL ls')
  ind_type : ∀ {s d t T} {ls : List VLevel}, IndSpec s d t T → (∀ l ∈ ls, l.WF LModel.U) →
    ls.length = d.uvars →
    T.type = .foralls (d.params ++ T.indices) (.sort d.level) ∨
      SoundEq [] (T.type.instL ls) (indPi d T ls) ∧ CodeAt [] (T.type.instL ls)
  ctor_type : ∀ {cn d t T c} {ls : List VLevel}, CtorSpec cn d t T c →
    (∀ l ∈ ls, l.WF LModel.U) → ls.length = d.uvars →
    c.type.instL ls = ctorPi d T c ls ∨
      SoundEq [] (c.type.instL ls) (ctorPi d T c ls) ∧ CodeAt [] (c.type.instL ls)
  /-- `Quot.lift f h (Quot.mk r a) ≡ f a`. -/
  quot : LModel.env.defeqs quotDefEq → ∀ {ls : List VLevel}, (∀ l ∈ ls, l.WF LModel.U) →
    ls.length = quotDefEq.uvars → SoundEq [] (quotDefEq.lhs.instL ls) (quotDefEq.rhs.instL ls)
  /-- The iota rules of every recorded block. -/
  iota : ∀ {s d t df} {ls : List VLevel}, LModel.env.inducts s = some (d, t) →
    df ∈ d.iotaRules → LModel.env.defeqs df → (∀ l ∈ ls, l.WF LModel.U) →
    ls.length = df.uvars → SoundEq [] (df.lhs.instL ls) (df.rhs.instL ls)
  projIota : ∀ {Γ s d t T c k f fs a ls As I}, ⊢ Γ →
    LModel.env.inducts s = some (d, t) → d.types[t]? = some T → T.ctors = [c] →
    c.fields[k]? = some f → fs[k]? = some a → (∀ l ∈ ls, l.WF LModel.U) →
    ls.length = d.uvars → As.length = d.params.length → fs.length = c.fields.length →
    I.length = T.indices.length →
    Γ ⊢ .appN (.const c.name ls) (As ++ fs) : .appN (.const s ls) (As ++ I) →
    d.ProjAllowed c ls k →
    Γ ⊢ c.projType ls s k As (.appN (.const c.name ls) (As ++ fs)) : .sort (f.level.inst ls) →
    Γ ⊢ a : c.projType ls s k As (.appN (.const c.name ls) (As ++ fs)) →
    SoundEq Γ (.proj s k (.appN (.const c.name ls) (As ++ fs))) a
  projEta : ∀ {Γ s d t T c ls As e}, ⊢ Γ →
    LModel.env.inducts s = some (d, t) → d.types[t]? = some T → T.ctors = [c] →
    T.indices = [] → d.isRec = false → (∀ l ∈ ls, l.WF LModel.U) → ls.length = d.uvars →
    As.length = d.params.length → (∀ k < c.fields.length, d.ProjAllowed c ls k) →
    Γ ⊢ e : .appN (.const s ls) As →
    Γ ⊢ .appN (.const c.name ls) (As ++ VExpr.projs s c.fields.length e) :
      .appN (.const s ls) As →
    SoundEq Γ e (.appN (.const c.name ls) (As ++ VExpr.projs s c.fields.length e))

end Labelled

namespace VEnv
variable {ds : List VDecl} {env : VEnv}

/-- **A chain's model is sound given its obligations.** -/
theorem WF'.labelledSound (h : VEnv.WF' ds env) (U : Nat)
    (hO : @Obligations (chainModel h U)) : @LabelledSound (chainModel h U) :=
  letI := chainModel h U
  LabelledSound.of_families hO.body_ty hO.type_ty hO.body_levels hO.ind_type hO.ctor_type
    (fun {df} {ls} hdf hls hlen => by
      rcases h.defeqs_cases hdf with ⟨c, ci, h1, h2, h3, h4⟩ | rfl | ⟨s, d, t, hs, hdf'⟩
      · obtain ⟨_, _, _, hi⟩ := h.table_spec h1
        exact .inl ⟨c, ci, h1, hi, h2, h3, h4⟩
      · exact .inr (.inr (.inr (hO.quot hdf hls hlen)))
      · exact .inr (.inr (.inr (hO.iota hs hdf' hdf hls hlen))))
    (fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 =>
      .inr (hO.projIota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15))
    (fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
      .inr (hO.projEta h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12))

theorem WF'.typingInv (h : VEnv.WF' ds env) (U : Nat) (hO : @Obligations (chainModel h U)) :
    env.TypingInv U :=
  typingInv_labelled (VEnv.WF.ordered ⟨ds, h⟩) (VDecl.table ds) h.table_unfold
    (h.labelledSound U hO)
    (@IndFacts.of_wf (chainModel h U) ⟨ds, h⟩)

theorem WF'.injectiveAt (h : VEnv.WF' ds env) (U : Nat) (hO : @Obligations (chainModel h U)) :
    env.InjectiveAt U :=
  injectiveAt_labelled (VEnv.WF.ordered ⟨ds, h⟩) (VDecl.table ds) h.table_unfold
    (h.labelledSound U hO) (@IndFacts.of_wf (chainModel h U) ⟨ds, h⟩)

theorem empty_inducts {s p} (h : VEnv.empty.inducts s = some p) : False := nomatch h

/-- The empty environment's obligations are vacuous. -/
theorem obligations_empty (U : Nat) : @Obligations (chainModel .empty U) := by
  letI := chainModel .empty U
  exact {
    body_ty := fun h => nomatch h
    type_ty := fun h => nomatch h
    body_levels := fun h => nomatch h
    ind_type := fun hT => (empty_inducts hT.inducts).elim
    ctor_type := fun hc => (empty_inducts hc.1.ind.inducts).elim
    quot := fun h => nomatch h
    iota := fun h => nomatch h
    projIota := fun _ h => nomatch h
    projEta := fun _ h => nomatch h }

/-! ## Constructor specs along the environment -/

theorem IndSpec.mono {env env' : VEnv} {U U' : Nat} {o o' δ δ' hδ hδ'} (hle : env ≤ env')
    {s d t T} (h : @IndSpec ⟨env, U, o, δ, hδ⟩ s d t T) :
    @IndSpec ⟨env', U', o', δ', hδ'⟩ s d t T := by
  cases h with
  | mk h1 h2 h3 h4 h5 h6 h7 =>
    exact @IndSpec.mk ⟨env', U', o', δ', hδ'⟩ _ _ _ _ (hle.inducts h1) h2 (hle.constants h3)
      (h4.mono hle) h5 (fun hc => (h6 hc).mono fun h => h.mono hle)
      fun hc k f hf => (h7 hc k f hf).imp (·.mono hle) id

theorem CtorSpec0.mono {env env' : VEnv} {U : Nat} {o o' δ δ' hδ hδ'} (hle : env ≤ env')
    {cn d t T c} (h : @CtorSpec0 ⟨env, U, o, δ, hδ⟩ cn d t T c) :
    @CtorSpec0 ⟨env', U, o', δ', hδ'⟩ cn d t T c := by
  cases h with
  | mk h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    exact @CtorSpec0.mk ⟨env', U, o', δ', hδ'⟩ _ _ _ _ _ (IndSpec.mono hle h1) h2 h3
      (hle.constants h4) (h5.mono fun h => h.mono hle) h6 (h7.mono hle)
      (fun hls hlen => (h8 hls hlen).mono hle)
      (fun hls hlen => let ⟨u, h⟩ := h9 hls hlen; ⟨u, h.mono hle⟩)
      (fun hls hlen => let ⟨u, h⟩ := h10 hls hlen; ⟨u, h.mono hle⟩)

/-- A table-free model of a well-formed environment, to read `CtorFacts` in. -/
abbrev plainModel (hwf : env.WF) (U : Nat) : LModel :=
  labelledModel env U hwf.ordered (fun _ => none) fun h => nomatch h

theorem CtorFacts.mono {env' : VEnv} {U : Nat} (hwf : env.WF) (hle : env ≤ env')
    (H : env.CtorFacts U) {s d t T c} (hs : env.inducts s = some (d, t))
    (ht : d.types[t]? = some T) (hc : c ∈ T.ctors) (M : LModel) (hM : M.env = env')
    (hU : M.U = U) : @CtorSpec0 M c.name d t T c := by
  obtain ⟨_, _, _, _, _⟩ := M
  cases hM; cases hU
  exact CtorSpec0.mono hle (H hs ht hc (plainModel hwf _) rfl rfl)

theorem _root_.Lean4Lean.List.eq_of_nodup_map {α β} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {a b}, a ∈ l → b ∈ l → f a = f b → a = b
  | x :: l, hnd, a, b, ha, hb, e => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 ha with ha' | ha' <;> rcases List.mem_cons.1 hb with hb' | hb'
    · exact ha'.trans hb'.symm
    · subst ha'; exact absurd (e ▸ List.mem_map_of_mem hb') hnd.1
    · subst hb'; exact absurd (e.symm ▸ List.mem_map_of_mem ha') hnd.1
    · exact List.eq_of_nodup_map hnd.2 ha' hb' e

/-- **Constructor names are unique** across the blocks a well-formed environment records. -/
theorem WF'.ctor_unique (h : VEnv.WF' ds env) :
    ∀ {s d t T c s' d' t' T' c'}, env.inducts s = some (d, t) → d.types[t]? = some T →
      c ∈ T.ctors → env.inducts s' = some (d', t') → d'.types[t']? = some T' → c' ∈ T'.ctors →
      c.name = c'.name → d = d' ∧ t = t' ∧ T = T' ∧ c = c' := by
  induction h with
  | empty => intro _ _ _ _ _ _ _ _ _ _ hs; exact (empty_inducts hs).elim
  | @decl dc env' ds env hd hw ih =>
    intro s d t T c s' d' t' T' c' hs ht hc hs' ht' hc' hn
    have keep : env'.inducts = env.inducts → d = d' ∧ t = t' ∧ T = T' ∧ c = c' := fun e =>
      ih (e ▸ hs) ht hc (e ▸ hs') ht' hc' hn
    cases hd with
    | «axiom» _ h1 | «opaque» _ h1 => exact keep (VEnv.addConst_inducts h1)
    | «def» _ h1 => exact keep (by rw [← VEnv.addConst_inducts h1]; rfl)
    | «example» => exact ih hs ht hc hs' ht' hc' hn
    | mutualDef _ h1 _ => exact keep (VEnv.addDefEqs_inducts.trans (VEnv.addConsts_inducts h1))
    | quot _ h1 => exact keep (VEnv.addQuot_inducts h1)
    | @induct _ _ dcl hdW hgW h1 =>
      obtain ⟨envT, envC, envR, hT, hC, hR, hB⟩ := VEnv.addInduct_cases h1
      have old : ∀ {s p}, (envR.addDefEqList dcl.iotaRules).inducts s = some p →
          env.inducts s = some p := fun h => by
        rwa [VEnv.addDefEqList_inducts, VEnv.addConstList_inducts hR,
          VEnv.addConstList_inducts hC, VEnv.addConstList_inducts hT] at h
      have hwf : env.WF := ⟨_, hw⟩
      have hleT : env ≤ envT := VEnv.addConstList_le hT
      -- a constructor of an earlier block is a constant before the new block's are added
      have fresh : ∀ {s₀ d₀ t₀ T₀ c₀ j c₁}, env.inducts s₀ = some (d₀, t₀) →
          d₀.types[t₀]? = some T₀ → c₀ ∈ T₀.ctors → (j, c₁) ∈ dcl.ctors → c₀.name ≠ c₁.name :=
        fun hs ht hc hc' e => by
          have h1 := hleT.constants
            (hwf.ctor_constant hs (VInductDecl.mem_ctors_iff.2 ⟨_, ht, hc⟩))
          have h2 := VEnv.addConstList_fresh hC (_, _) (List.mem_map.2 ⟨_, hc', rfl⟩)
          simp only at h2
          rw [e] at h1; rw [h1] at h2; cases h2
      rcases VEnv.addBlock_inducts hB hs with hs | ⟨e1, -⟩ <;>
        rcases VEnv.addBlock_inducts hB hs' with hs' | ⟨e2, -⟩
      · exact ih (old hs) ht hc (old hs') ht' hc' hn
      · simp only at e2; subst d'
        exact absurd hn (fresh (old hs) ht hc (VInductDecl.mem_ctors_iff.2 ⟨_, ht', hc'⟩))
      · simp only at e1; subst d
        exact absurd hn.symm (fresh (old hs') ht' hc' (VInductDecl.mem_ctors_iff.2 ⟨_, ht, hc⟩))
      · simp only at e1 e2; subst d d'
        have hnd : (dcl.ctors.map (·.2.name)).Nodup := by
          have := VEnv.addConstList_nodup hC
          simpa [VInductDecl.ctorConsts, Function.comp_def] using this
        have e := List.eq_of_nodup_map hnd (VInductDecl.mem_ctors_iff.2 ⟨_, ht, hc⟩)
          (VInductDecl.mem_ctors_iff.2 ⟨_, ht', hc'⟩) hn
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨rfl, rfl, Option.some.inj (ht.symm.trans ht'), rfl⟩

/-- `CtorSpec0` at a well-formed environment's recorded constructor is `CtorSpec`. -/
theorem WF'.ctorSpec (h : VEnv.WF' ds env) [M : LModel] (hM : M.env = env) {s d t T c}
    (hs : env.inducts s = some (d, t)) (ht : d.types[t]? = some T) (hc : c ∈ T.ctors)
    (H : CtorSpec0 c.name d t T c) : CtorSpec c.name d t T c := by
  refine ⟨H, fun {d' t' T' c'} H' => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := h.ctor_unique (hM ▸ H'.ind.inducts) H'.ind.type H'.mem hs ht hc
    (H'.name.trans H.name.symm)
  exact ⟨e1, e2, e3, e4⟩

/-- Everything one environment's model gives, at every level bound. -/
def Good (env : VEnv) : Prop :=
  ∀ U, env.TypingInv U ∧ env.InjectiveAt U ∧ env.CtorFacts U

theorem WF'.good_of (h : VEnv.WF' ds env) (hC : ∀ U, env.CtorFacts U)
    (hO : ∀ U, @Obligations (chainModel h U)) : env.Good :=
  fun U => ⟨h.typingInv U (hO U), h.injectiveAt U (hO U), hC U⟩

theorem good_empty : VEnv.empty.Good :=
  WF'.empty.good_of (fun _ _ _ _ _ _ hs => (empty_inducts hs).elim) obligations_empty

/-- The hypothesis the induction takes: each step's obligations, at the step's environment, given
everything the earlier environment's model gives and the constructor specs of the new one. -/
def StepObligations : Prop :=
  ∀ {ds env d env'} (h : VEnv.WF' ds env) (hd : VDecl.WF env d env'), env.Good →
    ∀ U, env'.CtorFacts U → @Obligations (chainModel (.decl hd h) U)

section
variable (H : StepObligations)
include H

/-- A step that records no block. -/
theorem WF'.good_step_of_inducts {d : VDecl} {env' : VEnv} (h : VEnv.WF' ds env)
    (hd : VDecl.WF env d env') (hg : env.Good) (hi : env'.inducts = env.inducts) : env'.Good := by
  refine (WF'.decl hd h).good_of (fun U {s d' t T c} hs ht hc M hM hU => ?_)
    (H h hd hg · ?_)
  · exact CtorFacts.mono ⟨_, h⟩ hd.le (hg U).2.2 (hi ▸ hs) ht hc M hM hU
  · exact fun {s d' t T c} hs ht hc M hM hU => CtorFacts.mono ⟨_, h⟩ hd.le (hg _).2.2 (hi ▸ hs) ht hc M hM hU

/-- Axioms one after another. -/
theorem WF'.good_addConstList : ∀ {cs : List (Name × VConstant)} {ds env envT},
    VEnv.WF' ds env → env.Good → (∀ p ∈ cs, p.2.WF env) → env.addConstList cs = some envT →
    ∃ ds', VEnv.WF' ds' envT ∧ envT.Good
  | [], _, _, _, h, hg, _, e => by cases e; exact ⟨_, h, hg⟩
  | (n, ci) :: cs, ds, env, envT, h, hg, hw, e => by
    simp only [VEnv.addConstList, List.foldlM_cons] at e
    obtain ⟨env₁, h1, h2⟩ := Option.bind_eq_some_iff.1 e
    have hd : VDecl.WF env (.axiom { ci with name := n }) env₁ := .axiom (hw _ (.head _)) h1
    have hg₁ := h.good_step_of_inducts H hd hg (VEnv.addConst_inducts h1)
    exact WF'.good_addConstList (.decl hd h) hg₁
      (fun p hp => (hw p (.tail _ hp)).mono (VEnv.addConst_le h1)) h2

/-- **Every step of a chain keeps `Good`.** A new block's constructor specs are read in its
`envT`, which is `Good` by the same steps, for axioms. -/
theorem WF'.good_step {d : VDecl} {env' : VEnv} (h : VEnv.WF' ds env)
    (hd : VDecl.WF env d env') (hg : env.Good) : env'.Good := by
  have hd₀ := hd
  cases hd with
  | «axiom» _ h1 | «opaque» _ h1 =>
    exact h.good_step_of_inducts H hd₀ hg (VEnv.addConst_inducts h1)
  | «def» _ h1 =>
    exact h.good_step_of_inducts H hd₀ hg (by rw [← VEnv.addConst_inducts h1]; rfl)
  | «example» => exact hg
  | mutualDef _ h1 _ =>
    exact h.good_step_of_inducts H hd₀ hg
      (VEnv.addDefEqs_inducts.trans (VEnv.addConsts_inducts h1))
  | quot _ h1 => exact h.good_step_of_inducts H hd₀ hg (VEnv.addQuot_inducts h1)
  | @induct _ _ dcl hdW hgW h1 =>
    have hd : VDecl.WF env (.induct dcl) env' := .induct hdW hgW h1
    have h' := WF'.decl hd h
    obtain ⟨envT, envC, envR, hT, hC, hR, hB⟩ := VEnv.addInduct_cases h1
    obtain ⟨_, hTc, hgT⟩ := h.good_addConstList H hg (fun p hp => by
      obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hp
      exact (hdW.types T hT).1) hT
    have hleT : envT ≤ env' := (VEnv.addConstList_le hC).trans <| (VEnv.addConstList_le hR).trans <|
      VEnv.addDefEqList_le.trans (VEnv.addBlock_le hB)
    have hC' : ∀ U, env'.CtorFacts U := fun U {s d' t T c} hs ht hc M hM hU => by
      rcases VEnv.addBlock_inducts hB hs with hs' | ⟨rfl, T', hT', -⟩
      · rw [VEnv.addDefEqList_inducts, VEnv.addConstList_inducts hR,
          VEnv.addConstList_inducts hC, VEnv.addConstList_inducts hT] at hs'
        exact CtorFacts.mono ⟨_, h⟩ hd.le (hg U).2.2 hs' ht hc M hM hU
      · subst hM hU
        have hwf : M.env.WF := ⟨_, h'⟩
        obtain ⟨hname, -⟩ := hwf.type_constant hs ht
        subst hname
        exact CtorSpec0.of_block hdW hT (VEnv.WF.ordered ⟨_, hTc⟩) (fun U => (hgT U).1) hleT
          (IndSpec.of_wf hwf hs ht) hc (hwf.ctor_constant hs (VInductDecl.mem_ctors_iff.2 ⟨_, ht, hc⟩))
    exact h'.good_of hC' fun U => H h hd hg U (hC' U)

/-- **`Good` holds along every chain whose steps discharge their obligations.** -/
theorem WF'.good (h : VEnv.WF' ds env) : env.Good := by
  induction h with
  | empty => exact good_empty
  | decl hd h ih => exact h.good_step H hd ih

/-- **Both fields of `VEnv.Injective`, at every well-formed environment**, given each step's
obligations. -/
theorem WF.injectiveAt (hwf : env.WF) (U : Nat) : env.InjectiveAt U :=
  let ⟨_, h⟩ := hwf; (h.good H U).2.1

/-- And `CtorSpec` for every constructor a well-formed environment records. -/
theorem WF.ctorSpec (hwf : env.WF) (U : Nat) {s d t T c} (hs : env.inducts s = some (d, t))
    (ht : d.types[t]? = some T) (hc : c ∈ T.ctors) (M : LModel) (hM : M.env = env)
    (hU : M.U = U) : @CtorSpec M c.name d t T c :=
  let ⟨_, h⟩ := hwf; h.ctorSpec hM hs ht hc ((h.good H U).2.2 hs ht hc M hM hU)

end

end VEnv
end Lean4Lean
