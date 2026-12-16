import Lean4Lean.Theory.Typing.Labelled.EnvSound

/-!
# Every well-formed environment, given the quotient's rule

The hypothesis `QuotSound`, the quotient's rule at the model of every well-formed chain at every
level bound (`Families`), is a theorem (`VEnv.quotSound`, `EnvQuot`).

Under it every chain's model is `LabelledSound` (`GoodChain.labelledSound`), by induction along
the chain (`WF'.goodChain`): an `induct` step reads its constructors in `envT`, the earlier
environment extended by axioms, whose model the same induction covers. So every well-formed
environment has unique typing, Π-injectivity and `VEnv.InjectiveAt` (`WF.injectiveAt_of_rules`),
`CtorSpec` at each recorded constructor (`WF.ctorSpec_of_rules`), and `RecSpec` at each recursor
of a block's own type, when the block eliminates into every sort (`WF.recSpec_of_rules`).
`projIota` and `projEta` are sound at every chain's model (`projIotaSound`, `projEtaSound`): their
derivations are sound by `soundOn`, whose induction proves those rules.
-/

namespace Lean4Lean
open VExpr Labelled

namespace VEnv

def QuotSound : Prop := ∀ {ds env} (h : WF' ds env) (U : Nat), @QuotRule (chainModel h U)
def ProjIotaSound : Prop := ∀ {ds env} (h : WF' ds env) (U : Nat), @ProjIotaRule (chainModel h U)
def ProjEtaSound : Prop := ∀ {ds env} (h : WF' ds env) (U : Nat), @ProjEtaRule (chainModel h U)

theorem WF'.addConstList : ∀ {cs : List (Name × VConstant)} {ds env envT},
    WF' ds env → (∀ p ∈ cs, p.2.WF env) → env.addConstList cs = some envT →
    ∃ ds', WF' ds' envT
  | [], _, _, _, h, _, e => by cases e; exact ⟨_, h⟩
  | (n, ci) :: cs, ds, env, envT, h, hw, e => by
    simp only [VEnv.addConstList, List.foldlM_cons] at e
    obtain ⟨env₁, h1, h2⟩ := Option.bind_eq_some_iff.1 e
    have hd : VDecl.WF env (.axiom { ci with name := n }) env₁ := .axiom (hw _ (.head _)) h1
    exact WF'.addConstList (.decl hd h)
      (fun p hp => (hw p (.tail _ hp)).mono (VEnv.addConst_le h1)) h2

theorem GoodChain.addConstList : ∀ {cs : List (Name × VConstant)} {ds env envT},
    GoodChain ds env → (∀ p ∈ cs, p.2.WF env) → env.addConstList cs = some envT →
    ∃ ds', GoodChain ds' envT
  | [], _, _, _, h, _, e => by cases e; exact ⟨_, h⟩
  | (n, ci) :: cs, ds, env, envT, h, hw, e => by
    simp only [VEnv.addConstList, List.foldlM_cons] at e
    obtain ⟨env₁, h1, h2⟩ := Option.bind_eq_some_iff.1 e
    have hd : VDecl.WF env (.axiom { ci with name := n }) env₁ := .axiom (hw _ (.head _)) h1
    exact GoodChain.addConstList (.decl hd h (fun e => nomatch e) (fun e => nomatch e))
      (fun p hp => (hw p (.tail _ hp)).mono (VEnv.addConst_le h1)) h2

/-- The chain's model agrees with the chain. -/
theorem WF'.agree {ds : List VDecl} {env : VEnv} (h : WF' ds env) (U : Nat) :
    @Agree (chainModel h U) ds env :=
  @Agree.mk (chainModel h U) _ _ .rfl (fun _ => rfl) (fun _ => rfl) (fun hs _ _ _ => hs)

section
variable (hq : QuotSound)
include hq

theorem WF'.families {ds : List VDecl} {env : VEnv} (h : WF' ds env) (U : Nat) :
    @Families (chainModel h U) :=
  @Families.mk (chainModel h U) (hq h U)

/-- **A chain's model is sound.** -/
theorem GoodChain.labelledSound {ds : List VDecl} {env : VEnv} (hg : GoodChain ds env)
    (U : Nat) : @LabelledSound (chainModel hg.wf' U) := by
  letI := chainModel hg.wf' U
  have hF := hg.wf'.families hq U
  have hA := hg.wf'.agree U
  have hD := hg.facts hF ⟨_, hg.wf'⟩ hA
  exact LabelledSound.of_soundOn (SoundOn.of_facts hg.wf' hA hD hF) hD

theorem GoodChain.typingInv {ds : List VDecl} {env : VEnv} (hg : GoodChain ds env) (U : Nat) :
    env.TypingInv U :=
  typingInv_labelled (VEnv.WF.ordered ⟨ds, hg.wf'⟩) (VDecl.table ds) hg.wf'.table_unfold
    (hg.labelledSound hq U) (@IndFacts.of_wf (chainModel hg.wf' U) ⟨ds, hg.wf'⟩)

theorem GoodChain.injectiveAt {ds : List VDecl} {env : VEnv} (hg : GoodChain ds env)
    (U : Nat) : env.InjectiveAt U :=
  injectiveAt_labelled (VEnv.WF.ordered ⟨ds, hg.wf'⟩) (VDecl.table ds) hg.wf'.table_unfold
    (hg.labelledSound hq U) (@IndFacts.of_wf (chainModel hg.wf' U) ⟨ds, hg.wf'⟩)

theorem GoodChain.sortUniq {ds : List VDecl} {env : VEnv} (hg : GoodChain ds env) (U : Nat) :
    SortUniq env U := fun hΓ h1 h2 =>
  HasType.sort_uniq_labelled (VEnv.WF.ordered ⟨ds, hg.wf'⟩) _ hg.wf'.table_unfold
    (hg.labelledSound hq U) (@IndFacts.of_wf (chainModel hg.wf' U) ⟨ds, hg.wf'⟩) hΓ h1 h2

/-- **Every well-formed chain is a `GoodChain`**: a block's `envT` is the earlier environment
extended by axioms, a chain the induction hypothesis covers. -/
theorem WF'.goodChain : ∀ {ds : List VDecl} {env : VEnv}, WF' ds env → GoodChain ds env
  | _, _, .empty => .empty
  | _, _, .decl hd h => by
    have hg := h.goodChain
    refine .decl hd hg (fun {dcl envT} e hT => ?_) fun {dcl envT envC envR} e hT hC hR => ?_
    · subst e
      cases hd with | induct hdW _ _ =>
      obtain ⟨_, hgT⟩ := hg.addConstList (fun p hp => by
        obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hp
        exact (hdW.types T hT).1) hT
      exact ⟨VEnv.WF.ordered ⟨_, hgT.wf'⟩, hgT.typingInv hq⟩
    · subst e
      cases hd with | induct hdW hgW _ =>
      obtain ⟨_, hgT⟩ := hg.addConstList (fun p hp => by
        obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hp
        exact (hdW.types T hT).1) hT
      obtain ⟨_, hgC⟩ := hgT.addConstList (fun p hp => by
        obtain ⟨⟨j', c⟩, hjc, rfl⟩ := List.mem_map.1 hp
        obtain ⟨T, hT', hc'⟩ := VInductDecl.mem_ctors_iff.1 hjc
        exact ((hdW.ctors envT hT T (List.mem_append_left _ (List.mem_of_getElem? hT'))).2 c
          hc').type) hC
      obtain ⟨_, hgR⟩ := hgC.addConstList (hgW envT envC envR hT hC hR).1 hR
      exact ⟨VEnv.WF.ordered ⟨_, hgR.wf'⟩, hgR.typingInv hq,
        hgR.sortUniq hq⟩

theorem WF.typingInv_of_rules {env : VEnv} (hwf : env.WF) (U : Nat) : env.TypingInv U :=
  let ⟨_, h⟩ := hwf; (h.goodChain hq).typingInv hq U

/-- **Both fields of `VEnv.Injective`, at every well-formed environment.** -/
theorem WF.injectiveAt_of_rules {env : VEnv} (hwf : env.WF) (U : Nat) : env.InjectiveAt U :=
  let ⟨_, h⟩ := hwf; (h.goodChain hq).injectiveAt hq U

/-- `CtorSpec0` at every constructor a well-formed chain records. -/
theorem WF'.ctorFacts_of_rules : ∀ {ds : List VDecl} {env : VEnv}, WF' ds env →
    ∀ U {s d t T c}, env.inducts s = some (d, t) → d.types[t]? = some T → c ∈ T.ctors →
      ∀ M : LModel, M.env = env → M.U = U → @CtorSpec0 M c.name d t T c
  | _, _, .empty, _, _, _, _, _, _, hs, _, _, _, _, _ => nomatch hs
  | _, _, .decl (env := E) hd h, U, s, d', t, T, c, hs, ht, hc, M, hM, hU => by
    cases h0 : E.inducts s with
    | some p =>
      cases (hd.le.inducts h0).symm.trans hs
      exact CtorFacts.mono ⟨_, h⟩ hd.le (fun hs ht hc M hM hU => h.ctorFacts_of_rules U hs ht hc M hM hU)
        h0 ht hc M hM hU
    | none =>
      obtain ⟨dcl, rfl, rfl, -⟩ := step_block hd hs fun h' => by rw [h0] at h'; cases h'
      have h' := WF'.decl hd h
      cases hd with | induct hdW _ h1 =>
      obtain ⟨envT, envC, envR, hT, hC, hR, hB⟩ := VEnv.addInduct_cases h1
      obtain ⟨_, hTc⟩ := h.addConstList (fun p hp => by
        obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hp
        exact (hdW.types T hT).1) hT
      have hleT : envT ≤ _ := (VEnv.addConstList_le hC).trans <| (VEnv.addConstList_le hR).trans <|
        VEnv.addDefEqList_le.trans (VEnv.addBlock_le hB)
      subst hM hU
      have hwf : M.env.WF := ⟨_, h'⟩
      obtain ⟨hname, -⟩ := hwf.type_constant hs ht
      subst hname
      exact CtorSpec0.of_block hdW hT (VEnv.WF.ordered ⟨_, hTc⟩)
        (fun U => WF.typingInv_of_rules hq ⟨_, hTc⟩ U) hleT
        (IndSpec.of_wf hwf hs ht) hc
        (hwf.ctor_constant hs (VInductDecl.mem_ctors_iff.2 ⟨_, ht, hc⟩))

/-- **`CtorSpec` at every constructor a well-formed environment records.** -/
theorem WF.ctorSpec_of_rules {env : VEnv} (hwf : env.WF) (U : Nat) {s d t T c}
    (hs : env.inducts s = some (d, t)) (ht : d.types[t]? = some T) (hc : c ∈ T.ctors)
    (M : LModel) (hM : M.env = env) (hU : M.U = U) : @CtorSpec M c.name d t T c :=
  let ⟨_, h⟩ := hwf
  h.ctorSpec hM hs ht hc (h.ctorFacts_of_rules hq U hs ht hc M hM hU)

/-- A chain model's constructors are specified and read by their own clause. -/
theorem WF'.ctor_of_rules {ds : List VDecl} {env : VEnv} (h : WF' ds env) (U : Nat) {s d t T c}
    (hs : env.inducts s = some (d, t)) (ht : d.types[t]? = some T) (hc : c ∈ T.ctors) :
    @CtorSpec (chainModel h U) c.name d t T c ∧ VDecl.table ds c.name = none ∧
      env.inducts c.name = none := by
  have hn : c.name ∈ (d.ctorConsts ++ d.recConsts).map (·.1) :=
    List.mem_map.2 ⟨_, List.mem_append_left _
      (List.mem_map.2 ⟨_, VInductDecl.mem_ctors_iff.2 ⟨_, ht, hc⟩, rfl⟩), rfl⟩
  obtain ⟨hi', ht'⟩ := h.block_names hs hn
  exact ⟨WF.ctorSpec_of_rules hq ⟨_, h⟩ U hs ht hc _ rfl rfl, ht', hi'⟩

/-- **`RecSpec` at the recursor of each of a recorded block's own types, when the block eliminates
into every sort.** -/
theorem WF.recSpec_of_rules {env : VEnv} (hwf : env.WF) {s d t j Tj}
    (hs : env.inducts s = some (d, t)) (hlarge : d.LargeElim)
    (hj : d.types[j]? = some Tj) (M : LModel) (hM : M.env = env) :
    @RecSpec M (d.recName j) d j Tj := by
  subst hM
  obtain ⟨_, h⟩ := hwf
  obtain ⟨ds₀, env₀, env₂, h₀, hdW, hgW, hadd, hle⟩ := h.inducts_gen hs
  obtain ⟨envT, envC, envR, hT, hC, hR, hB⟩ := VEnv.addInduct_cases hadd
  obtain ⟨_, hTc⟩ := h₀.addConstList (fun p hp => by
    obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hp
    exact (hdW.types T hT).1) hT
  obtain ⟨_, hCc⟩ := hTc.addConstList (fun p hp => by
    obtain ⟨⟨j', c⟩, hjc, rfl⟩ := List.mem_map.1 hp
    obtain ⟨T, hT', hc'⟩ := VInductDecl.mem_ctors_iff.1 hjc
    exact ((hdW.ctors envT hT T (List.mem_append_left _ (List.mem_of_getElem? hT'))).2 c hc').type)
    hC
  obtain ⟨_, hRc⟩ := hCc.addConstList (hgW envT envC envR hT hC hR).1 hR
  have hleB := VEnv.addBlock_le hB |>.trans hle
  have hj' : d.allTypes[j]? = some Tj := VInductDecl.allTypes_getElem?_of_types hj
  have hwf : M.env.WF := ⟨_, h⟩
  refine RecSpec.of_spec0 (RecSpec0.of_block hdW hgW hT hC hR (VEnv.WF.ordered ⟨_, hTc⟩)
    (WF.typingInv_of_rules hq ⟨_, hTc⟩) (VEnv.WF.ordered ⟨_, hRc⟩)
    (WF.typingInv_of_rules hq ⟨_, hRc⟩) (VEnv.addDefEqList_le.trans hleB)
    (fun df hdf => hleB.defeqs (VEnv.addDefEqList_defeqs_of_mem hdf)) hlarge
    (IndSpec.of_wf hwf (hwf.inducts_getElem hs hj) hj) (fun {q c} hq' => ?_)
    (fun H => hwf.rec_not_ctor hs hj' H))
  have hq'' := VInductDecl.ctors_getElem?_of_allCtors hq' (List.getElem?_eq_some_iff.1 hj).1
  obtain ⟨T, hT', hc'⟩ := VInductDecl.mem_ctors_iff.1 (List.mem_of_getElem? hq'')
  cases hj.symm.trans hT'
  exact hwf.ctorSpec_of_rules hq _ (hwf.inducts_getElem hs hj) hj hc' M rfl rfl

/-- A chain's model is `SoundOn` the chain's environment. -/
theorem WF'.soundOn_of_rules {ds : List VDecl} {env : VEnv} (h : WF' ds env) (U : Nat) :
    @SoundOn (chainModel h U) env := by
  letI := chainModel h U
  have hF := h.families hq U
  have hA := h.agree U
  exact SoundOn.of_facts h hA ((h.goodChain hq).facts hF ⟨_, h⟩ hA) hF

/-- **`projIota` is sound at every chain's model**: its derivation is sound by `soundOn`. -/
theorem projIotaSound : ProjIotaSound := by
  intro ds env h U Γ s d t T c k f fs a ls As I hΓ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 _
  letI := chainModel h U
  exact (VEnv.IsDefEq.projIota h1 (by rwa [List.getOpt_eq_getElem?]) h3
    (by rwa [List.getOpt_eq_getElem?]) (by rwa [List.getOpt_eq_getElem?])
    h6 h7 h8 h9 h10 h11 h12 h13 h14 |>.soundOn
    (h.soundOn_of_rules hq U) (VEnv.WF.ordered ⟨_, h⟩) hΓ hΓ).eq

/-- **`projEta` is sound at every chain's model.** -/
theorem projEtaSound : ProjEtaSound := by
  intro ds env h U Γ s d t T c ls As e u hΓ h1 h2 h3 h4 h5 h6 h7 h8 h9 _ _ he hr _ _ _ _
  letI := chainModel h U
  exact (VEnv.IsDefEq.projEta h1 (by rwa [List.getOpt_eq_getElem?]) h3 h4 h5 h6 h7 h8 h9 he hr |>.soundOn
    (h.soundOn_of_rules hq U) (VEnv.WF.ordered ⟨_, h⟩) hΓ hΓ).eq

end

end VEnv
end Lean4Lean
