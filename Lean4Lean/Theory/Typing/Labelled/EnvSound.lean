import Lean4Lean.Theory.Typing.Labelled.SoundOn
import Lean4Lean.Theory.Typing.Labelled.RecSpecs
import Lean4Lean.Theory.Typing.Labelled.RecIotaAuxFrom
import Lean4Lean.Theory.Typing.Labelled.BlockSpecs

/-!
# The model of a chain, declaration by declaration

A fixed model is sound at a chain's declarations one after another (`GoodChain.facts`): a body
added at step `k` is typed in the prefix `E` before it, and `SoundOn E`, which the earlier steps
give, makes that derivation sound in the model (`IsDefEq.soundOn`). The model's table may hold
later bodies; `Agree ds E` says it holds `E`'s at `E`'s constants.

`Families` is the quotient's rule given its premises' soundness, which `VEnv.quotSound` proves at
every chain's model. Every iota rule is sound at its block's step (`blockIota`). The bodies of a `mutualDef` block are typed with the block's own constants,
which their clause types outright, so they are sound given `SoundOn` the environment before the
block (`mutual_bodies`).

A type former's declared type is semantically its telescope because it is definitionally so in
the environment before its block (`VInductDecl.WF.typeDefEq`).
-/

namespace Lean4Lean
open VExpr Labelled

namespace Labelled
variable [LModel]

/-- What a chain's declarations give the model: its bodies' and their types' semantic typing,
which the unfolding rules ask, and `SoundOn`'s fields at its blocks. -/
structure DeclFacts (E : VEnv) : Prop where
  body_ty : ∀ {c b ci} {ls : List VLevel}, E.constants c = some ci → LModel.δ c = some b →
    (∀ l ∈ ls, l.WF LModel.U) → ls.length = ci.uvars →
    SoundTy [] (b.instL ls) (ci.type.instL ls)
  type_ty : ∀ {c b ci} {ls : List VLevel}, E.constants c = some ci → LModel.δ c = some b →
    (∀ l ∈ ls, l.WF LModel.U) → ls.length = ci.uvars →
    ∃ u, SoundTy [] (ci.type.instL ls) (.sort u)
  ind_type : ∀ {s ci d t T} {ls : List VLevel}, E.constants s = some ci → IndSpec s d t T →
    (∀ l ∈ ls, l.WF LModel.U) → ls.length = d.uvars →
    SoundEq [] (T.type.instL ls) (indPi d T ls) ∧ CodeAt [] (T.type.instL ls)
  ctor_type : ∀ {cn ci d t T c} {ls : List VLevel}, E.constants cn = some ci →
    CtorSpec cn d t T c → (∀ l ∈ ls, l.WF LModel.U) → ls.length = d.uvars →
    c.type.instL ls = ctorPi d T c ls ∨
      SoundEq [] (c.type.instL ls) (ctorPi d T c ls) ∧ CodeAt [] (c.type.instL ls)
  /-- The constructors of `E`'s blocks have their specs. -/
  ctorSpec : ∀ {s d t T c}, E.inducts s = some (d, t) → d.types[t]? = some T → c ∈ T.ctors →
    CtorSpec c.name d t T c
  /-- And their declared types are their telescopes. -/
  ctorDef : ∀ {s d t T c}, E.inducts s = some (d, t) → d.types[t]? = some T → c ∈ T.ctors →
    E.IsDefEqU d.uvars [] c.type
      (.foralls (d.params ++ c.fields.map (·.type))
        (.appN (.const T.name (VLevel.params d.uvars))
          (VExpr.bvars d.params.length c.fields.length ++ c.indices)))
  /-- And those telescopes are pinned. -/
  ctor_pin : ∀ {s d t T c} {ls : List VLevel}, E.inducts s = some (d, t) → d.types[t]? = some T →
    c ∈ T.ctors → (∀ l ∈ ls, l.WF LModel.U) → ls.length = d.uvars → (ctorPi d T c ls).Pinned []
  /-- The iota rules of `E`'s blocks, at every level, are sound given their sides' soundness
  (`blockIota`). -/
  iota : ∀ {s d t df} {ls : List VLevel}, E.inducts s = some (d, t) → df ∈ d.iotaRules →
    (∀ l ∈ ls, l.WF LModel.U) → ls.length = df.uvars →
    Sound [] (df.lhs.instL ls) (df.lhs.instL ls) (df.type.instL ls) →
    Sound [] (df.rhs.instL ls) (df.rhs.instL ls) (df.type.instL ls) →
    SoundEq [] (df.lhs.instL ls) (df.rhs.instL ls)

/-- `LabelledSound` from `SoundOn` the whole environment and its declarations' facts: `extra`
gets its sides' soundness from the derivations the environment records for them. -/
theorem LabelledSound.of_soundOn (hS : SoundOn LModel.env) (hD : DeclFacts LModel.env) :
    LabelledSound where
  body_ty hδ hc hls hlen := hD.body_ty hc hδ hls hlen
  body_levels hδ hc hls hls' hlen heq := body_levels_of hδ hc hls hls' hlen heq
  ind_type hT hls hlen := hS.ind_type hT.const hT hls hlen
  ctor_type hc hls hlen := hS.ctor_type hc.1.const hc hls hlen
  extra {df ls} hdf hls hlen := by
    obtain ⟨⟨hl, u, hT⟩, hr, -⟩ := henv.isType.2 hdf
    have s := fun {e A} (h : LModel.env.IsDefEq df.uvars [] e e A) =>
      (h.instL hls).soundOn hS henv (Γ := []) trivial trivial
    have hu : (u.inst ls).WF LModel.U := VLevel.WF.inst hls
    exact .inr (.inr (hS.extra hdf hls hlen hu (hT.instL hls) (s hT) (s hl) (s hr)))
  projIota hΓ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 := .inr
    (VEnv.IsDefEq.projIota h1 (by rwa [List.getOpt_eq_getElem?]) h3
      (by rwa [List.getOpt_eq_getElem?]) (by rwa [List.getOpt_eq_getElem?])
      h6 h7 h8 h9 h10 h11 h12 h13 h14 |>.soundOn hS henv hΓ hΓ).eq
  projEta hΓ h1 h2 h3 h4 h5 h6 h7 h8 h9 he hr := .inr
    (VEnv.IsDefEq.projEta h1 (by rwa [List.getOpt_eq_getElem?]) h3 h4 h5 h6 h7 h8 h9 he hr
      |>.soundOn hS henv hΓ hΓ).eq

/-- The quotient's rule, given its sides' and its type's soundness. -/
def QuotRule : Prop :=
  ∀ {ls : List VLevel} {u : VLevel}, LModel.env.defeqs quotDefEq →
    (∀ l ∈ ls, l.WF LModel.U) → ls.length = quotDefEq.uvars →
    Sound [] (quotDefEq.type.instL ls) (quotDefEq.type.instL ls) (.sort u) →
    Sound [] (quotDefEq.lhs.instL ls) (quotDefEq.lhs.instL ls) (quotDefEq.type.instL ls) →
    Sound [] (quotDefEq.rhs.instL ls) (quotDefEq.rhs.instL ls) (quotDefEq.type.instL ls) →
    SoundEq [] (quotDefEq.lhs.instL ls) (quotDefEq.rhs.instL ls)

/-- The iota rules the model proves sound (`IotaCovered.soundEq`). -/
def IotaCovered (df : VDefEq) (ls : List VLevel) : Prop :=
  IsC1Iota df ls ∨ IsPropRule df ls ∨ IsAuxIota df ls ∨ IsEtaIota df ls

theorem IotaCovered.soundEq {df : VDefEq} {ls : List VLevel} {u : VLevel}
    (h : IotaCovered df ls) (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = df.uvars)
    (hu : u.WF LModel.U) (hT : [] ⊢ df.type.instL ls : .sort u)
    (ihT : Sound [] (df.type.instL ls) (df.type.instL ls) (.sort u))
    (ihL : Sound [] (df.lhs.instL ls) (df.lhs.instL ls) (df.type.instL ls))
    (ihR : Sound [] (df.rhs.instL ls) (df.rhs.instL ls) (df.type.instL ls)) :
    SoundEq [] (df.lhs.instL ls) (df.rhs.instL ls) :=
  h.elim (fun hc => hc.soundEq hls hlen ihL.pin ihR.pin ihR.ty) fun h =>
    h.elim (fun hc => hc.soundEq hu hT ihT.ty ihL.ty ihR.ty) fun h =>
      h.elim (fun hc => hc.soundEq hls hlen ihL.pin ihR.pin ihR.ty)
        (fun hc => hc.soundEq hls hlen ihL.pin ihR.pin ihR.ty)

/-- `LabelledSound.projIota` at a field that is not a proof (at a proof, `sound_of_proof`). -/
def ProjIotaRule : Prop :=
  ∀ {Γ s d t T c k f fs a ls As I}, ⊢ Γ →
    LModel.env.inducts s = some (d, t) → d.types[t]? = some T → T.ctors = [c] →
    c.fields[k]? = some f → fs[k]? = some a → (∀ l ∈ ls, l.WF LModel.U) →
    ls.length = d.uvars → As.length = d.params.length → fs.length = c.fields.length →
    I.length = T.indices.length →
    Γ ⊢ .appN (.const c.name ls) (As ++ fs) : .appN (.const s ls) (As ++ I) →
    d.ProjAllowed c ls k →
    Γ ⊢ c.projType ls s k As (.appN (.const c.name ls) (As ++ fs)) : .sort (f.level.inst ls) →
    Γ ⊢ a : c.projType ls s k As (.appN (.const c.name ls) (As ++ fs)) →
    ¬f.level.inst ls ≈ .zero →
    SoundEq Γ (.proj s k (.appN (.const c.name ls) (As ++ fs))) a

/-- `LabelledSound.projEta` at a structure that is not a proposition, at a sort `u` not `≈ zero`
(at a proposition, `sound_of_proofs`), given the soundness of the typings. -/
def ProjEtaRule : Prop :=
  ∀ {Γ s d t T c ls As e} {u : VLevel}, ⊢ Γ →
    LModel.env.inducts s = some (d, t) → d.types[t]? = some T → T.ctors = [c] →
    T.indices = [] → d.isRec = false → (∀ l ∈ ls, l.WF LModel.U) → ls.length = d.uvars →
    As.length = d.params.length → (∀ k < c.fields.length, d.ProjAllowed c ls k) →
    u.WF LModel.U → Γ ⊢ .appN (.const s ls) As : .sort u →
    Γ ⊢ e : .appN (.const s ls) As →
    Γ ⊢ .appN (.const c.name ls) (As ++ VExpr.projs s c.fields.length e) :
      .appN (.const s ls) As →
    ¬u ≈ .zero →
    Sound Γ (.appN (.const s ls) As) (.appN (.const s ls) As) (.sort u) →
    Sound Γ e e (.appN (.const s ls) As) →
    Sound Γ (.appN (.const c.name ls) (As ++ VExpr.projs s c.fields.length e))
      (.appN (.const c.name ls) (As ++ VExpr.projs s c.fields.length e)) (.appN (.const s ls) As) →
    SoundEq Γ e (.appN (.const c.name ls) (As ++ VExpr.projs s c.fields.length e))

/-- **What is still asked of a model**: the rule families with no clause yet. -/
structure Families : Prop where
  quot : QuotRule

end Labelled

namespace VEnv

/-- **A type former's declared type is its telescope already before its block**, which is how
the kernel checks it. -/
def IndTypeConservative : Prop :=
  ∀ {ds E} {d : VInductDecl} {envT}, VEnv.WF' ds E → d.WF E →
    E.addConstList d.typeConsts = some envT → ∀ T ∈ d.types,
      E.IsDefEqU d.uvars [] T.type (.foralls (d.params ++ T.indices) (.sort d.level))

theorem indTypeConservative : IndTypeConservative := fun _ hd _ T hT => hd.typeDefEq T hT

/-- How a chain prefix `(ds, E)` sits in a model: below it, with `E`'s bodies at `E`'s
constants, the same type formers there, and `E`'s constructors only in `E`'s blocks. -/
structure Agree [LModel] (ds : List VDecl) (E : VEnv) : Prop where
  le : E ≤ LModel.env
  table : ∀ {c ci}, E.constants c = some ci → LModel.δ c = VDecl.table ds c
  inducts : ∀ {s ci}, E.constants s = some ci → LModel.env.inducts s = E.inducts s
  ctor : ∀ {s d t T c ci}, LModel.env.inducts s = some (d, t) → d.types[t]? = some T →
    c ∈ T.ctors → E.constants c.name = some ci → E.inducts s = some (d, t)

theorem addConst_fresh {env env' : VEnv} {n ci} (h : env.addConst n ci = some env') :
    env.constants n = none := by
  unfold VEnv.addConst at h; split at h <;> simp_all

/-- A declaration leaves the table at the earlier constants alone. -/
theorem unfolds_old {E E' : VEnv} {d : VDecl} (hd : VDecl.WF E d E') {c ci}
    (hc : E.constants c = some ci) (δ : Name → Option VExpr) : d.unfolds δ c = δ c := by
  cases hd with
  | @«def» _ _ ci' _ h1 =>
    have hne : ¬ ci'.name = c := fun e => by
      have := addConst_fresh h1; rw [e, hc] at this; cases this
    simp [VDecl.unfolds, hne]
  | mutualDef _ h1 _ =>
    simp only [VDecl.unfolds]
    rw [List.find?_name_none fun ci' hci' e => by
      have := addConsts_fresh h1 ci' hci'; rw [e, hc] at this; cases this]
  | _ => rfl

/-- A declaration records no block at the earlier constants. -/
theorem inducts_old {E E' : VEnv} {d : VDecl} (hd : VDecl.WF E d E') {s ci}
    (hc : E.constants s = some ci) : E'.inducts s = E.inducts s := by
  cases hd with
  | «axiom» _ h1 | «opaque» _ h1 => rw [VEnv.addConst_inducts h1]
  | «def» _ h1 => show (VEnv.addDefEq _ _).inducts s = _; rw [← VEnv.addConst_inducts h1]; rfl
  | «example» => rfl
  | mutualDef _ h1 _ => rw [VEnv.addDefEqs_inducts, VEnv.addConsts_inducts h1]
  | quot _ h1 => rw [VEnv.addQuot_inducts h1]
  | @induct _ _ dcl _ _ h1 =>
    obtain ⟨envT, envC, envR, hT, hC, hR, hB⟩ := VEnv.addInduct_cases h1
    have old : (envR.addDefEqList dcl.iotaRules).inducts = E.inducts := by
      rw [VEnv.addDefEqList_inducts, VEnv.addConstList_inducts hR,
        VEnv.addConstList_inducts hC, VEnv.addConstList_inducts hT]
    have hle := (VEnv.addConstList_le hT).trans <| (VEnv.addConstList_le hC).trans <|
      (VEnv.addConstList_le hR).trans <| VEnv.addDefEqList_le.trans (VEnv.addBlock_le hB)
    cases h' : E'.inducts s with
    | none =>
      cases h0 : E.inducts s with
      | none => rfl
      | some p => rw [hle.inducts h0] at h'; cases h'
    | some p =>
      rcases VEnv.addBlock_inducts hB h' with h | ⟨-, T, hT', rfl⟩
      · rw [old] at h; exact h.symm
      · have := VEnv.addConstList_fresh hT _ (List.mem_map.2 ⟨T, List.mem_of_getElem? hT', rfl⟩)
        simp only at this; rw [hc] at this; cases this

/-- A constructor of the block an `induct` step records is new. -/
theorem induct_ctor_fresh {E E' : VEnv} {dcl : VInductDecl} (h1 : E.addInduct dcl = some E')
    {t : Nat} {T : VInductiveType} {c : VConstructor} (ht : dcl.types[t]? = some T) (hc : c ∈ T.ctors) : E.constants c.name = none := by
  obtain ⟨envT, envC, envR, hT, hC, hR, hB⟩ := VEnv.addInduct_cases h1
  have := VEnv.addConstList_fresh hC _
    (List.mem_map.2 ⟨(t, c), VInductDecl.mem_ctors_iff.2 ⟨T, ht, hc⟩, rfl⟩)
  simp only at this
  cases h : E.constants c.name with
  | none => rfl
  | some _ => rw [(VEnv.addConstList_le hT).constants h] at this; cases this

theorem Agree.back [LModel] {ds : List VDecl} {E E' : VEnv} {d : VDecl}
    (hd : VDecl.WF E d E') (hA : Agree (d :: ds) E') : Agree ds E where
  le := hd.le.trans hA.le
  table hc := (hA.table (hd.le.constants hc)).trans (unfolds_old hd hc _)
  inducts hc := (hA.inducts (hd.le.constants hc)).trans (inducts_old hd hc)
  ctor {s d' t T c ci} hs ht hcm hc := by
    have h := hA.ctor hs ht hcm (hd.le.constants hc)
    cases hd with
    | «axiom» _ h1 | «opaque» _ h1 => rwa [VEnv.addConst_inducts h1] at h
    | «def» _ h1 => rw [← VEnv.addConst_inducts h1]; exact h
    | «example» => exact h
    | mutualDef _ h1 _ => rwa [VEnv.addDefEqs_inducts, VEnv.addConsts_inducts h1] at h
    | quot _ h1 => rwa [VEnv.addQuot_inducts h1] at h
    | @induct _ _ dcl _ _ h1 =>
      obtain ⟨envT, envC, envR, hT, hC, hR, hB⟩ := VEnv.addInduct_cases h1
      rcases VEnv.addBlock_inducts hB h with h | ⟨e, -⟩
      · rwa [VEnv.addDefEqList_inducts, VEnv.addConstList_inducts hR,
          VEnv.addConstList_inducts hC, VEnv.addConstList_inducts hT] at h
      · simp only at e; subst e
        rw [induct_ctor_fresh h1 ht hcm] at hc; cases hc

/-- A well-formed chain, with unique typing and Π-injectivity in each block's `envT`, and those
and unique sorts in its `envR`, the environment with its types, constructors and recursors. -/
inductive GoodChain : List VDecl → VEnv → Prop
  | empty : GoodChain [] .empty
  | decl {env env' : VEnv} {d : VDecl} {ds : List VDecl} : VDecl.WF env d env' →
    GoodChain ds env →
    (∀ {dcl envT}, d = .induct dcl → env.addConstList dcl.typeConsts = some envT →
      envT.Ordered ∧ ∀ U, envT.TypingInv U) →
    (∀ {dcl envT envC envR}, d = .induct dcl → env.addConstList dcl.typeConsts = some envT →
      envT.addConstList dcl.ctorConsts = some envC → envC.addConstList dcl.recConsts = some envR →
      envR.Ordered ∧ (∀ U, envR.TypingInv U) ∧ ∀ U, SortUniq envR U) →
    GoodChain (d :: ds) env'

theorem GoodChain.wf' {ds : List VDecl} {E : VEnv} : GoodChain ds E → WF' ds E
  | .empty => .empty
  | .decl hd h _ _ => .decl hd h.wf'

section

theorem WF'.table_none {ds : List VDecl} {E : VEnv} (h : WF' ds E) {c : Name}
    (hc : E.constants c = none) : VDecl.table ds c = none := by
  cases ht : VDecl.table ds c with
  | none => rfl
  | some b => obtain ⟨_, h1, -⟩ := h.table_spec ht; rw [hc] at h1; cases h1

/-- A recorded block's type is a constant. -/
theorem WF.inducts_constant {E : VEnv} (hwf : E.WF) {s p} (hs : E.inducts s = some p) :
    ∃ ci, E.constants s = some ci := by
  obtain ⟨d, t⟩ := p
  obtain ⟨_, _, _, _, _, _, T, hT, -⟩ := hwf.inducts hs
  exact ⟨_, (hwf.type_constant hs hT).2⟩

/-- The block a new type former or constructor of a step belongs to is the step's. -/
theorem step_block {E E' : VEnv} {d : VDecl} (hd : VDecl.WF E d E') {s d₂ t}
    (hs : E'.inducts s = some (d₂, t)) (hold : E.inducts s = some (d₂, t) → False) :
    ∃ dcl, d = .induct dcl ∧ d₂ = dcl ∧ ∃ T, dcl.types[t]? = some T ∧ T.name = s := by
  have keep : E'.inducts = E.inducts → False := fun e => hold (e ▸ hs)
  cases hd with
  | «axiom» _ h1 | «opaque» _ h1 => exact (keep (VEnv.addConst_inducts h1)).elim
  | «def» _ h1 => exact (keep (by rw [← VEnv.addConst_inducts h1]; rfl)).elim
  | «example» => exact (keep rfl).elim
  | mutualDef _ h1 _ =>
    exact (keep (VEnv.addDefEqs_inducts.trans (VEnv.addConsts_inducts h1))).elim
  | quot _ h1 => exact (keep (VEnv.addQuot_inducts h1)).elim
  | @induct _ _ dcl _ _ h1 =>
    obtain ⟨envT, envC, envR, hT, hC, hR, hB⟩ := VEnv.addInduct_cases h1
    rcases VEnv.addBlock_inducts hB hs with h | ⟨e, T, hT', hn⟩
    · rw [VEnv.addDefEqList_inducts, VEnv.addConstList_inducts hR,
        VEnv.addConstList_inducts hC, VEnv.addConstList_inducts hT] at h
      exact (hold h).elim
    · exact ⟨dcl, rfl, e, T, hT', hn⟩

/-- A recorded block was added by a well-formed step to a well-formed chain. -/
theorem WF'.inducts_gen : ∀ {ds : List VDecl} {env : VEnv}, WF' ds env →
    ∀ {s d t}, env.inducts s = some (d, t) →
    ∃ ds₀ env₀ env₂, WF' ds₀ env₀ ∧ d.WF env₀ ∧ d.GeneratedWF env₀ ∧
      env₀.addInduct d = some env₂ ∧ env₂ ≤ env
  | _, _, .empty, _, _, _, hs => nomatch hs
  | _, _, .decl (env := E) hd h, s, d, t, hs => by
    cases h0 : E.inducts s with
    | some p =>
      cases (hd.le.inducts h0).symm.trans hs
      obtain ⟨ds₀, env₀, env₂, h1, h2, h3, h4, h5⟩ := h.inducts_gen h0
      exact ⟨ds₀, env₀, env₂, h1, h2, h3, h4, h5.trans hd.le⟩
    | none =>
      obtain ⟨dcl, rfl, rfl, -⟩ := step_block hd hs fun h' => by rw [h0] at h'; cases h'
      cases hd with | induct hdW hgW h1 => exact ⟨_, E, _, h, hdW, hgW, h1, .rfl⟩

/-- A recorded block's constructors and recursors are constants. -/
theorem WF'.block_const {ds : List VDecl} {env : VEnv} (h : WF' ds env) {s d t}
    (hs : env.inducts s = some (d, t)) {n : Name}
    (hn : n ∈ (d.ctorConsts ++ d.recConsts).map (·.1)) : ∃ ci, env.constants n = some ci := by
  obtain ⟨_, _, env₂, _, _, _, hadd, hle⟩ := h.inducts_gen hs
  obtain ⟨envT, envC, envR, _, hC, hR, hB⟩ := VEnv.addInduct_cases hadd
  have hleR : envR ≤ env := VEnv.addDefEqList_le.trans ((VEnv.addBlock_le hB).trans hle)
  obtain ⟨⟨n', ci⟩, hm, rfl⟩ := List.mem_map.1 hn
  rcases List.mem_append.1 hm with hm | hm
  · exact ⟨ci, hleR.constants ((VEnv.addConstList_le hR).constants
      (VEnv.addConstList_constants_of_mem hC hm))⟩
  · exact ⟨ci, hleR.constants (VEnv.addConstList_constants_of_mem hR hm)⟩

/-- **A recorded block's constructors and recursors are no type formers and have no table
entry**: they are fresh when their block is added, and later steps add only fresh names. -/
theorem WF'.block_names : ∀ {ds : List VDecl} {env : VEnv}, WF' ds env →
    ∀ {s d t}, env.inducts s = some (d, t) → ∀ {n : Name},
      n ∈ (d.ctorConsts ++ d.recConsts).map (·.1) →
      env.inducts n = none ∧ VDecl.table ds n = none
  | _, _, .empty, _, _, _, hs, _, _ => nomatch hs
  | _ :: ds, E', .decl (env := E) hd h, s, d, t, hs, n, hn => by
    have hwf : E.WF := ⟨_, h⟩
    cases h0 : E.inducts s with
    | some p =>
      cases (hd.le.inducts h0).symm.trans hs
      obtain ⟨ih1, ih2⟩ := h.block_names h0 hn
      obtain ⟨ci, hc⟩ := h.block_const h0 hn
      exact ⟨(inducts_old hd hc).trans ih1, (unfolds_old hd hc _).trans ih2⟩
    | none =>
      obtain ⟨dcl, rfl, rfl, -⟩ := step_block hd hs fun h' => by rw [h0] at h'; cases h'
      cases hd with | induct _ _ h1 =>
      obtain ⟨envT, envC, envR, hT, hC, hR, hB⟩ := VEnv.addInduct_cases h1
      have hTn : envT.constants n = none := by
        obtain ⟨p, hm, rfl⟩ := List.mem_map.1 hn
        rcases List.mem_append.1 hm with hm | hm
        · exact VEnv.addConstList_fresh hC p hm
        · cases e : envT.constants p.1 with
          | none => rfl
          | some _ =>
            have := VEnv.addConstList_fresh hR p hm
            rw [(VEnv.addConstList_le hC).constants e] at this; cases this
      have hE0 : E.constants n = none := by
        cases e : E.constants n with
        | none => rfl
        | some _ => rw [(VEnv.addConstList_le hT).constants e] at hTn; cases hTn
      refine ⟨?_, h.table_none hE0⟩
      cases hi : E'.inducts n with
      | none => rfl
      | some b =>
        rcases VEnv.addBlock_inducts hB hi with h2 | ⟨-, T, hT', hTn'⟩
        · rw [VEnv.addDefEqList_inducts, VEnv.addConstList_inducts hR,
            VEnv.addConstList_inducts hC, VEnv.addConstList_inducts hT] at h2
          obtain ⟨_, hc'⟩ := hwf.inducts_constant h2
          rw [hE0] at hc'; cases hc'
        · have := VEnv.addConstList_constants_of_mem hT
            (List.mem_map.2 ⟨T, List.mem_of_getElem? hT', rfl⟩)
          rw [hTn', hTn] at this; cases this

theorem indPi_eq {d : VInductDecl} {T : VInductiveType} {ls : List VLevel} :
    indPi d T ls = (VExpr.foralls (d.params ++ T.indices) (.sort d.level)).instL ls := by
  simp [indPi, indArgTys, instL_foralls, VExpr.instL]

theorem ctorPi_eq {d : VInductDecl} {T : VInductiveType} {c : VConstructor} {ls : List VLevel}
    (hlen : ls.length = d.uvars) :
    ctorPi d T c ls = (VExpr.foralls (d.params ++ c.fields.map (·.type))
      (.appN (.const T.name (VLevel.params d.uvars))
        (VExpr.bvars d.params.length c.fields.length ++ c.indices))).instL ls := by
  simp [ctorPi, ctorArgTys, ctorResArgs, instL_foralls, VExpr.instL_appN, VExpr.instL_bvars,
    VExpr.instL, VLevel.inst_map_id hlen]

variable [LModel]

/-- **A mutual block's bodies are sound**, though typed with the block's own constants: those
are typed by their clause (`soundTy_delta`), so the bodies' derivations in the environment with
the constants and without their equations are sound given `SoundOn` the environment before. -/
theorem mutual_bodies {ds : List VDecl} {E E₁ : VEnv} {cis : List VDefVal}
    (hw : WF' ds E) (h0 : ∀ ci ∈ cis, ci.toVConstant.WF E) (h1 : E.addConsts cis = some E₁)
    (h2 : ∀ ci ∈ cis, ci.WF E₁) (hA' : Agree (.mutualDef cis :: ds) (E₁.addDefEqs cis))
    (hS : SoundOn E) : ∀ ci ∈ cis, ∀ {ls : List VLevel}, (∀ l ∈ ls, l.WF LModel.U) →
      ls.length = ci.uvars → SoundTy [] (ci.value.instL ls) (ci.type.instL ls) := by
  have hwf : E.WF := ⟨_, hw⟩
  have hE₁ : E₁.Ordered := VEnv.addConsts_ordered hwf.ordered h0 h1
  have hle₁ : E₁ ≤ E₁.addDefEqs cis := VEnv.addDefEqs_le
  have hin : (E₁.addDefEqs cis).inducts = E.inducts :=
    VEnv.addDefEqs_inducts.trans (VEnv.addConsts_inducts h1)
  have hS₁ : SoundOn E₁ := {
    le := hle₁.trans hA'.le
    ind_type := fun {s ci d t T ls} hc hT hls hlen => by
      cases h0' : E.constants s with
      | some _ => exact hS.ind_type h0' hT hls hlen
      | none =>
        have := (hA'.inducts (hle₁.constants hc)).symm.trans hT.inducts
        rw [hin] at this
        obtain ⟨_, h'⟩ := hwf.inducts_constant this; rw [h0'] at h'; cases h'
    ctor_type := fun {cn ci d t T c ls} hc hcs hls hlen => by
      cases h0' : E.constants cn with
      | some _ => exact hS.ctor_type h0' hcs hls hlen
      | none =>
        have hs' := hA'.ctor hcs.1.ind.inducts hcs.1.ind.type hcs.1.mem
          (hcs.1.name ▸ hle₁.constants hc)
        rw [hin] at hs'
        have := hwf.ctor_constant hs' (VInductDecl.mem_ctors_iff.2 ⟨_, hcs.1.ind.type, hcs.1.mem⟩)
        rw [hcs.1.name, h0'] at this; cases this
    extra := fun hdf => hS.extra (by rwa [addConsts_defeqs_eq h1] at hdf)
    ctor := fun hs => hS.ctor (by rwa [VEnv.addConsts_inducts h1] at hs) }
  intro ci hci ls hls _
  exact (((h2 ci hci).instL hls).soundOn hS₁ hE₁ (Γ := []) trivial trivial).ty

omit [LModel] in
/-- **`SoundOn` a block's `envT` and `envR`**, from `SoundOn` the environment before it and its
new type formers' semantic types: the new constructors are typed by their telescope in `envT`, and
`envR` adds only recursors, no rules. -/
theorem soundOn_block [LModel] {ds : List VDecl} {E E' envT envC envR : VEnv} {dcl : VInductDecl}
    (hw : WF' ds E) (hS : SoundOn E) (hd : VDecl.WF E (.induct dcl) E') (hdW : dcl.WF E)
    (hA' : Agree (.induct dcl :: ds) E') (hTc : E.addConstList dcl.typeConsts = some envT)
    (hCc : envT.addConstList dcl.ctorConsts = some envC)
    (hRc : envC.addConstList dcl.recConsts = some envR)
    (hB : (envR.addDefEqList dcl.iotaRules).addBlock dcl = some E')
    (henvT : envT.Ordered) (hTIT : ∀ U, envT.TypingInv U) (_henvR : envR.Ordered)
    (hind : ∀ {s ci d₂ t T} {ls : List VLevel}, E'.constants s = some ci →
      E.constants s = none → IndSpec s d₂ t T → (∀ l ∈ ls, l.WF LModel.U) →
      ls.length = d₂.uvars →
      SoundEq [] (T.type.instL ls) (indPi d₂ T ls) ∧ CodeAt [] (T.type.instL ls)) :
    SoundOn envT ∧ SoundOn envR := by
  have hwf : E.WF := ⟨_, hw⟩
  have hET := VEnv.addConstList_le hTc
  have hTC := VEnv.addConstList_le hCc
  have hCR := VEnv.addConstList_le hRc
  have hleR : envR ≤ E' := VEnv.addDefEqList_le.trans (VEnv.addBlock_le hB)
  have hleT : envT ≤ E' := hTC.trans (hCR.trans hleR)
  have old {x ci₀ ci'} {F : VEnv} (hF : E ≤ F) (h0' : E.constants x = some ci₀)
      (hc' : F.constants x = some ci') : ci₀ = ci' :=
    Option.some.inj ((hF.constants h0').symm.trans hc')
  have hST : SoundOn envT := {
    le := hleT.trans hA'.le
    ind_type := fun {s ci d t T ls} hc' hT hls hlen => by
      cases h0' : E.constants s with
      | some ci₀ => cases old hET h0' hc'; exact hS.ind_type h0' hT hls hlen
      | none => exact hind (hleT.constants hc') h0' hT hls hlen
    ctor_type := fun {cn' ci d t T c ls} hc' hcs' hls hlen => by
      cases h0' : E.constants cn' with
      | some ci₀ => cases old hET h0' hc'; exact hS.ctor_type h0' hcs' hls hlen
      | none =>
        exfalso
        have hs' := hA'.ctor hcs'.1.ind.inducts hcs'.1.ind.type hcs'.1.mem
          (hcs'.1.name ▸ hleT.constants hc')
        rcases VEnv.addBlock_inducts hB hs' with h | ⟨e, -⟩
        · rw [VEnv.addDefEqList_inducts, VEnv.addConstList_inducts hRc,
            VEnv.addConstList_inducts hCc, VEnv.addConstList_inducts hTc] at h
          have := hwf.ctor_constant h
            (VInductDecl.mem_ctors_iff.2 ⟨_, hcs'.1.ind.type, hcs'.1.mem⟩)
          rw [hcs'.1.name, h0'] at this; cases this
        · simp only at e; subst e
          have := VEnv.addConstList_fresh hCc _ (List.mem_map.2 ⟨(_, c),
            VInductDecl.mem_ctors_iff.2 ⟨_, hcs'.1.ind.type, hcs'.1.mem⟩, rfl⟩)
          simp only at this
          rw [hcs'.1.name, hc'] at this; cases this
    extra := fun hdf => hS.extra (by rwa [VEnv.addConstList_defeqs' hTc] at hdf)
    ctor := fun hs => hS.ctor (by rwa [VEnv.addConstList_inducts hTc] at hs) }
  have hER : E ≤ envR := hET.trans (hTC.trans hCR)
  refine ⟨hST, {
    le := hleR.trans hA'.le
    ind_type := fun {s ci d t T ls} hc' hT hls hlen => by
      cases h0' : E.constants s with
      | some ci₀ => cases old hER h0' hc'; exact hS.ind_type h0' hT hls hlen
      | none => exact hind (hleR.constants hc') h0' hT hls hlen
    ctor_type := fun {cn ci d₂ t T c ls} hc hcs hls hlen => by
      cases h0 : E.constants cn with
      | some ci₀ => cases old hER h0 hc; exact hS.ctor_type h0 hcs hls hlen
      | none =>
      have hs : E'.inducts T.name = some (d₂, t) :=
        hA'.ctor hcs.1.ind.inducts hcs.1.ind.type hcs.1.mem (hcs.1.name ▸ hleR.constants hc)
      obtain ⟨dcl', e, rfl, T', hT', -⟩ := step_block hd hs fun h => by
        have := hwf.ctor_constant h (VInductDecl.mem_ctors_iff.2 ⟨_, hcs.1.ind.type, hcs.1.mem⟩)
        rw [hcs.1.name, h0] at this; cases this
      cases e
      cases hcs.1.ind.type.symm.trans hT'
      obtain ⟨-, u, hdef⟩ := ctor_defeq_of_block hdW hTc henvT (hTIT _)
        (List.mem_of_getElem? hT') hcs.1.mem
      refine .inr ?_
      rw [ctorPi_eq hlen]
      exact ⟨((hdef.instL hls).soundOn hST henvT (Γ := []) trivial trivial).eq,
        ((hdef.hasType.1.instL hls).soundOn hST henvT (Γ := []) trivial trivial).ty.codeAt⟩
    extra := fun hdf => hS.extra (by
      rwa [VEnv.addConstList_defeqs' hRc, VEnv.addConstList_defeqs' hCc,
        VEnv.addConstList_defeqs' hTc] at hdf)
    ctor := fun hs => hS.ctor (by
      rwa [VEnv.addConstList_inducts hRc, VEnv.addConstList_inducts hCc,
        VEnv.addConstList_inducts hTc] at hs) }⟩

theorem _root_.Lean4Lean.Labelled.SoundOn.of_facts {ds : List VDecl} {E : VEnv} (h : WF' ds E)
    (hA : Agree ds E) (hD : DeclFacts E) (hF : Families) : SoundOn E where
  le := hA.le
  ind_type := hD.ind_type
  ctor_type := hD.ctor_type
  extra {df ls u} hdf hls hlen hu hTy hT hl hr := by
    rcases h.defeqs_cases hdf with ⟨c, ci, h1, h2, h3, h4⟩ | rfl | ⟨s, d, t, hs, hdf'⟩
    · obtain ⟨_, h5, _, hi⟩ := h.table_spec h1
      cases h3.symm.trans h5
      have hδ : LModel.δ c = some df.rhs := (hA.table h3).trans h1
      have hi' : LModel.env.inducts c = none := (hA.inducts h3).trans hi
      have hlen' := hlen.trans h4.symm
      obtain ⟨_, hT⟩ := hD.type_ty h3 hδ hls hlen'
      exact sound_unfold hδ hi' h2 (hA.le.constants h3) h4 hls hlen (hD.body_ty h3 hδ hls hlen') hT
    · exact hF.quot (hA.le.defeqs hdf) hls hlen hT hl hr
    · exact hD.iota hs hdf' hls hlen hl hr
  ctor {s d t T c} hs ht hc := by
    have hn : c.name ∈ (d.ctorConsts ++ d.recConsts).map (·.1) :=
      List.mem_map.2 ⟨_, List.mem_append_left _
        (List.mem_map.2 ⟨_, VInductDecl.mem_ctors_iff.2 ⟨_, ht, hc⟩, rfl⟩), rfl⟩
    obtain ⟨hi, htb⟩ := h.block_names hs hn
    obtain ⟨ci, hcE⟩ := h.block_const hs hn
    exact ⟨hD.ctorSpec hs ht hc, (hA.table hcE).trans htb, (hA.inducts hcE).trans hi,
      fun hls hlen => hD.ctor_pin hs ht hc hls hlen⟩

variable (hF : Families) (hfin : ∃ dsF, WF' dsF LModel.env)
include hF hfin

/-- **Every declaration of a chain is sound in a model the chain agrees with.** -/
theorem GoodChain.facts : ∀ {ds : List VDecl} {E : VEnv}, GoodChain ds E → Agree ds E →
    DeclFacts E
  | _, _, .empty, _ => ⟨(nomatch ·), (nomatch ·), (nomatch ·), (nomatch ·), (nomatch ·),
      (nomatch ·), (nomatch ·), (nomatch ·)⟩
  | d :: ds, E', @GoodChain.decl E _ _ _ hd hg hTI hRI, hA' => by
    have hw := hg.wf'
    have hwf : E.WF := ⟨_, hw⟩
    have hE := hwf.ordered
    have hA := hA'.back hd
    have hD := hg.facts hA
    obtain ⟨dsF, hFin⟩ := hfin
    have hwfM : LModel.env.WF := ⟨_, hFin⟩
    have hS := SoundOn.of_facts hw hA hD hF
    -- the table at a new constant is the step's own
    have hδnew : ∀ {c ci}, E'.constants c = some ci → E.constants c = none →
        LModel.δ c = d.unfolds (fun _ => none) c := fun {c ci} hc h0 => by
      rw [hA'.table hc]
      show d.unfolds (VDecl.table ds) c = _
      have := hw.table_none h0
      cases d <;> simp [VDecl.unfolds, this]
    -- a new type former is its block's, whose declared type is its telescope before the block
    have hind : ∀ {s ci d₂ t T} {ls : List VLevel}, E'.constants s = some ci →
        E.constants s = none → IndSpec s d₂ t T → (∀ l ∈ ls, l.WF LModel.U) →
        ls.length = d₂.uvars →
        SoundEq [] (T.type.instL ls) (indPi d₂ T ls) ∧ CodeAt [] (T.type.instL ls) := by
      intro s ci d₂ t T ls hc h0 hT hls hlen
      have hs : E'.inducts s = some (d₂, t) := (hA'.inducts hc).symm.trans hT.inducts
      obtain ⟨dcl, rfl, rfl, T', hT', -⟩ := step_block hd hs fun h => by
        obtain ⟨_, h'⟩ := hwf.inducts_constant h; rw [h0] at h'; cases h'
      cases hT.type.symm.trans hT'
      cases hd with | induct hdW _ h1 =>
      obtain ⟨envT, -, -, hTc, -⟩ := VEnv.addInduct_cases h1
      have hTmem := List.mem_of_getElem? hT.type
      obtain ⟨_, hdef⟩ := indTypeConservative hw hdW hTc T hTmem
      obtain ⟨u, hty⟩ := (hdW.types T hTmem).1
      rw [indPi_eq]
      exact ⟨((hdef.instL hls).soundOn hS hE (Γ := []) trivial trivial).eq,
        ((hty.instL hls).soundOn hS hE (Γ := []) trivial trivial).ty.codeAt⟩
    -- the block a step records, with its environments
    have hstep : ∀ {s d₂ t}, E'.inducts s = some (d₂, t) → E.inducts s = none →
        ∃ dcl, d = .induct dcl ∧ d₂ = dcl := fun {s d₂ t} hs h0 => by
      obtain ⟨dcl, rfl, rfl, -⟩ := step_block hd hs fun h => by rw [h0] at h; cases h
      exact ⟨_, rfl, rfl⟩
    refine ⟨fun {c b ci ls} hc hδ hls hlen => ?_, fun {c b ci ls} hc hδ hls hlen => ?_,
      fun {s ci d₂ t T ls} hc hT hls hlen => ?_, fun {cn ci d₂ t T c ls} hc hcs hls hlen => ?_,
      fun {s d₂ t T c} hs ht hc => ?_, fun {s d₂ t T c} hs ht hc => ?_,
      fun {s d₂ t T c ls} hs ht hc hls hlen => ?_, fun {s d₂ t df ls} hs hdf hls hlen hl hr => ?_⟩
    · cases h0 : E.constants c with
      | some ci₀ =>
        cases (hd.le.constants h0).symm.trans hc
        exact hD.body_ty h0 hδ hls hlen
      | none =>
      rw [hδnew hc h0] at hδ
      cases hd with
      | @«def» _ _ ci' hdW h1 =>
        simp only [VDecl.unfolds] at hδ
        split at hδ
        · rename_i e; subst e; cases hδ
          cases (VEnv.addConst_self h1).symm.trans hc
          exact ((hdW.instL hls).soundOn hS hE (Γ := []) trivial trivial).ty
        · cases hδ
      | mutualDef h0' h1 h2 =>
        rw [VEnv.addDefEqs_constants_eq] at hc
        simp only [VDecl.unfolds] at hδ
        split at hδ
        · rename_i ci'' hf
          cases hδ
          have hmem := List.mem_of_find?_eq_some hf
          have hn : ci''.name = c := by simpa using List.find?_some hf
          subst hn
          have hc' := VEnv.addConsts_constants h1 ci'' hmem
          cases hc'.symm.trans hc
          exact mutual_bodies hw h0' h1 h2 hA' hS ci'' hmem hls hlen
        · cases hδ
      | _ => simp [VDecl.unfolds] at hδ
    · -- the types: a new constant's is typed before its step
      cases h0 : E.constants c with
      | some ci₀ =>
        cases (hd.le.constants h0).symm.trans hc
        exact hD.type_ty h0 hδ hls hlen
      | none =>
      rw [hδnew hc h0] at hδ
      cases hd with
      | @«def» _ _ ci' hdW h1 =>
        simp only [VDecl.unfolds] at hδ
        split at hδ
        · rename_i e; subst e
          cases (VEnv.addConst_self h1).symm.trans hc
          obtain ⟨_, hT⟩ := VEnv.IsDefEq.isType hE (Γ := []) trivial hdW
          exact ⟨_, ((hT.instL hls).soundOn hS hE (Γ := []) trivial trivial).ty⟩
        · cases hδ
      | mutualDef h0' h1 h2 =>
        rw [VEnv.addDefEqs_constants_eq] at hc
        simp only [VDecl.unfolds] at hδ
        split at hδ
        · rename_i ci'' hf
          have hmem := List.mem_of_find?_eq_some hf
          have hn : ci''.name = c := by simpa using List.find?_some hf
          subst hn
          cases (VEnv.addConsts_constants h1 ci'' hmem).symm.trans hc
          obtain ⟨_, hT⟩ := h0' ci'' hmem
          exact ⟨_, ((hT.instL hls).soundOn hS hE (Γ := []) trivial trivial).ty⟩
        · cases hδ
      | _ => simp [VDecl.unfolds] at hδ
    · cases h0 : E.constants s with
      | some ci₀ => cases (hd.le.constants h0).symm.trans hc; exact hD.ind_type h0 hT hls hlen
      | none => exact hind hc h0 hT hls hlen
    · cases h0 : E.constants cn with
      | some ci₀ => cases (hd.le.constants h0).symm.trans hc; exact hD.ctor_type h0 hcs hls hlen
      | none =>
      have hs : E'.inducts T.name = some (d₂, t) :=
        hA'.ctor hcs.1.ind.inducts hcs.1.ind.type hcs.1.mem (hcs.1.name ▸ hc)
      obtain ⟨dcl, rfl, rfl, T', hT', -⟩ := step_block hd hs fun h => by
        have := hwf.ctor_constant h (VInductDecl.mem_ctors_iff.2 ⟨_, hcs.1.ind.type, hcs.1.mem⟩)
        rw [hcs.1.name, h0] at this; cases this
      cases hcs.1.ind.type.symm.trans hT'
      cases hd with | induct hdW hgW h1 =>
      obtain ⟨envT, envC, envR, hTc, hCc, hRc, hB⟩ := VEnv.addInduct_cases h1
      obtain ⟨henvT, hTIT⟩ := hTI rfl hTc
      have hET := VEnv.addConstList_le hTc
      have hleT : envT ≤ E' := (VEnv.addConstList_le hCc).trans <| (VEnv.addConstList_le hRc).trans <|
        VEnv.addDefEqList_le.trans (VEnv.addBlock_le hB)
      have old {x ci₀ ci'} (h0' : E.constants x = some ci₀) (hc' : envT.constants x = some ci') :
          ci₀ = ci' := Option.some.inj ((hET.constants h0').symm.trans hc')
      have hST : SoundOn envT := {
        le := hleT.trans hA'.le
        ind_type := fun {s ci d t T ls} hc' hT hls hlen => by
          cases h0' : E.constants s with
          | some ci₀ => cases old h0' hc'; exact hS.ind_type h0' hT hls hlen
          | none => exact hind (hleT.constants hc') h0' hT hls hlen
        ctor_type := fun {cn' ci d t T c ls} hc' hcs' hls hlen => by
          cases h0' : E.constants cn' with
          | some ci₀ => cases old h0' hc'; exact hS.ctor_type h0' hcs' hls hlen
          | none =>
            exfalso
            have hs' := hA'.ctor hcs'.1.ind.inducts hcs'.1.ind.type hcs'.1.mem
              (hcs'.1.name ▸ hleT.constants hc')
            rcases VEnv.addBlock_inducts hB hs' with h | ⟨e, -⟩
            · rw [VEnv.addDefEqList_inducts, VEnv.addConstList_inducts hRc,
                VEnv.addConstList_inducts hCc, VEnv.addConstList_inducts hTc] at h
              have := hwf.ctor_constant h
                (VInductDecl.mem_ctors_iff.2 ⟨_, hcs'.1.ind.type, hcs'.1.mem⟩)
              rw [hcs'.1.name, h0'] at this; cases this
            · simp only at e; subst e
              have := VEnv.addConstList_fresh hCc _ (List.mem_map.2 ⟨(_, c),
                VInductDecl.mem_ctors_iff.2 ⟨_, hcs'.1.ind.type, hcs'.1.mem⟩, rfl⟩)
              simp only at this
              rw [hcs'.1.name, hc'] at this; cases this
        extra := fun hdf => hS.extra (by rwa [VEnv.addConstList_defeqs' hTc] at hdf)
        ctor := fun hs => hS.ctor (by rwa [VEnv.addConstList_inducts hTc] at hs) }
      obtain ⟨-, u, hdef⟩ := ctor_defeq_of_block hdW hTc henvT (hTIT _)
        (List.mem_of_getElem? hT') hcs.1.mem
      refine .inr ?_
      rw [ctorPi_eq hlen]
      exact ⟨((hdef.instL hls).soundOn hST henvT (Γ := []) trivial trivial).eq,
        ((hdef.hasType.1.instL hls).soundOn hST henvT (Γ := []) trivial trivial).ty.codeAt⟩

    · -- the new constructors' specs
      cases h0 : E.inducts s with
      | some p =>
        cases (hd.le.inducts h0).symm.trans hs
        exact hD.ctorSpec h0 ht hc
      | none =>
      obtain ⟨dcl, rfl, rfl⟩ := hstep hs h0
      cases hd with | induct hdW hgW h1 =>
      obtain ⟨envT, envC, envR, hTc, hCc, hRc, hB⟩ := VEnv.addInduct_cases h1
      obtain ⟨henvT, hTIT⟩ := hTI rfl hTc
      have hleT : envT ≤ E' := (VEnv.addConstList_le hCc).trans <| (VEnv.addConstList_le hRc).trans <|
        VEnv.addDefEqList_le.trans (VEnv.addBlock_le hB)
      have hsM := hA'.le.inducts hs
      have hsT := hwfM.inducts_getElem hsM ht
      have hconst := hwfM.ctor_constant hsM (VInductDecl.mem_ctors_iff.2 ⟨_, ht, hc⟩)
      exact hFin.ctorSpec rfl hsT ht hc (CtorSpec0.of_block hdW hTc henvT hTIT
        (hleT.trans hA'.le) (IndSpec.of_wf hwfM hsT ht) hc hconst)
    · -- the new constructors' declared types
      cases h0 : E.inducts s with
      | some p =>
        cases (hd.le.inducts h0).symm.trans hs
        exact (hD.ctorDef h0 ht hc).mono hd.le
      | none =>
      obtain ⟨dcl, rfl, rfl⟩ := hstep hs h0
      cases hd with | induct hdW hgW h1 =>
      obtain ⟨envT, envC, envR, hTc, hCc, hRc, hB⟩ := VEnv.addInduct_cases h1
      obtain ⟨henvT, hTIT⟩ := hTI rfl hTc
      have hleT : envT ≤ E' := (VEnv.addConstList_le hCc).trans <| (VEnv.addConstList_le hRc).trans <|
        VEnv.addDefEqList_le.trans (VEnv.addBlock_le hB)
      obtain ⟨-, u, hdef⟩ := ctor_defeq_of_block hdW hTc henvT (hTIT _) (List.mem_of_getElem? ht) hc
      exact ⟨_, hdef.mono hleT⟩
    · -- the new constructors' telescopes are pinned
      cases h0 : E.inducts s with
      | some p =>
        cases (hd.le.inducts h0).symm.trans hs
        exact hD.ctor_pin h0 ht hc hls hlen
      | none =>
      obtain ⟨dcl, rfl, rfl⟩ := hstep hs h0
      cases hd with | induct hdW hgW h1 =>
      obtain ⟨envT, envC, envR, hTc, hCc, hRc, hB⟩ := VEnv.addInduct_cases h1
      obtain ⟨henvT, hTIT⟩ := hTI rfl hTc
      obtain ⟨henvR, -, -⟩ := hRI rfl hTc hCc hRc
      have hST := (soundOn_block hw hS (.induct hdW hgW h1) hdW hA' hTc hCc hRc hB henvT hTIT
        henvR hind).1
      obtain ⟨-, u, hdef⟩ := ctor_defeq_of_block hdW hTc henvT (hTIT _) (List.mem_of_getElem? ht) hc
      rw [ctorPi_eq hlen]
      exact ((hdef.instL hls).soundOn hST henvT (Γ := []) trivial trivial).pin'
    · -- the new block's iota rules
      cases h0 : E.inducts s with
      | some p =>
        cases (hd.le.inducts h0).symm.trans hs
        exact hD.iota h0 hdf hls hlen hl hr
      | none =>
      obtain ⟨dcl, rfl, rfl⟩ := hstep hs h0
      have hw' : WF' (.induct _ :: ds) E' := .decl hd hw
      cases hd with | induct hdW hgW h1 =>
      obtain ⟨envT, envC, envR, hTc, hCc, hRc, hB⟩ := VEnv.addInduct_cases h1
      obtain ⟨henvT, hTIT⟩ := hTI rfl hTc
      obtain ⟨henvR, hinvR, hsuR⟩ := hRI rfl hTc hCc hRc
      have hSR := (soundOn_block hw hS (.induct hdW hgW h1) hdW hA' hTc hCc hRc hB henvT hTIT
        henvR hind).2
      refine blockIota hw hdW hgW hTc hCc hRc hB henvT hTIT henvR hinvR hsuR hA'.le ⟨_, hFin⟩ hSR
        (fun n hn => ?_) (fun {s' d' t' T' c'} hs' ht' hc' => ?_) hD.ctorSpec hD.ctorDef hs hdf hls
        hlen hl hr
      · obtain ⟨hi, ht⟩ := hw'.block_names hs hn
        obtain ⟨ci, hc⟩ := hw'.block_const hs hn
        exact ⟨(hA'.table hc).trans ht, (hA'.inducts hc).trans hi⟩
      · have hn : c'.name ∈ (d'.ctorConsts ++ d'.recConsts).map (·.1) :=
          List.mem_map.2 ⟨_, List.mem_append_left _
            (List.mem_map.2 ⟨_, VInductDecl.mem_ctors_iff.2 ⟨_, ht', hc'⟩, rfl⟩), rfl⟩
        obtain ⟨hi, ht⟩ := hw.block_names hs' hn
        obtain ⟨ci, hc⟩ := hw.block_const hs' hn
        exact ⟨(hA.table hc).trans ht, (hA.inducts hc).trans hi⟩
end

end VEnv
end Lean4Lean
