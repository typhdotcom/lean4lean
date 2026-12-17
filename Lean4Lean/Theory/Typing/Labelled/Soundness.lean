import Lean4Lean.Theory.Typing.Labelled.RecIotaSound
import Lean4Lean.Theory.Typing.Labelled.QuotConst
import Lean4Lean.Theory.Typing.Labelled.ProjSound

/-!
# Soundness of the core, against an interface for the rest

`IsDefEqStrong.sound` proves `Sound` for every derivation, by induction on the
presupposition-carrying judgment. The core rules are proved outright, and so is `constDF` at a
type former (`soundTy_indConst`). What the core cannot prove is collected in `LabelledSound`: the
semantic facts about the unfolding table's bodies and about a type former's declared type (which
are other derivations, not subderivations), and the rules that compare terms whose
interpretation the core does not yet see (`extra`, `projIota`, `projEta`). Each field asks only
for `SoundEq` of the rule's two sides, or for the bodies' own soundness: the typing, pinning and
directedness of the sides come from the derivation's presuppositions.

`projDF` is not a field: a projection reads its subject's field, which `soundTy_proj` types.
-/

namespace Lean4Lean.Labelled
set_option linter.unusedSectionVars false
open VExpr
variable [LModel]

/-! ## Closed terms

A term typed in the empty context has the same approximants in every context, at every stage
and valuation. -/

theorem lift_of_nil : ∀ Γ : List VExpr, ∃ l, Ctx.Lift' l [] Γ
  | [] => ⟨_, .refl⟩
  | _ :: Γ => let ⟨_, h⟩ := lift_of_nil Γ; ⟨_, .skip h⟩

theorem closed_of_nil {t T : VExpr} (h : [] ⊢ t : T) : t.ClosedN 0 :=
  VEnv.IsDefEq.closedN henv h trivial

theorem Adm.nil {Δ : List VExpr} (hΔ : ⊢ Δ) {σ ρ} : Adm Δ [] σ ρ :=
  ⟨hΔ, .nil, fun h => nomatch h⟩

theorem Interp.of_nil {Δ Γ : List VExpr} (hΔ : ⊢ Δ) {t T : VExpr} (ht : [] ⊢ t : T)
    {σ₀ ρ₀ σ ρ m} (H : Interp Δ [] t σ₀ ρ₀ m) : Interp Δ Γ t σ ρ m := by
  obtain ⟨l, hl⟩ := lift_of_nil Γ
  have H' := H.nil_stage (σ' := σ.lift_l l) (ρ' := fun i => ρ (l.liftVar i)) hΔ ht
  have := Interp.weak' (show ⊢ ([] : List VExpr) from trivial) H' hl (fun _ => rfl)
  rwa [(closed_of_nil ht).lift'_eq trivial] at this

theorem Interp.to_nil {Δ Γ : List VExpr} (hΔ : ⊢ Δ) {t T : VExpr} (ht : [] ⊢ t : T)
    {σ ρ m} (W : SubstEq Δ σ σ Γ) {σ₀ ρ₀} (H : Interp Δ Γ t σ ρ m) : Interp Δ [] t σ₀ ρ₀ m := by
  obtain ⟨l, hl⟩ := lift_of_nil Γ
  rw [← (closed_of_nil ht).lift'_eq (ρ := l) trivial] at H
  have := H.unweak (ρ := fun i => ρ (l.liftVar i)) hΔ (show ⊢ ([] : List VExpr) from trivial)
    ht hl W (fun _ => rfl)
  exact this.nil_stage hΔ ht

theorem SoundEq.of_nil {Γ : List VExpr} {t t' T T' : VExpr} (ht : [] ⊢ t : T) (ht' : [] ⊢ t' : T')
    (H : SoundEq [] t t') : SoundEq Γ t t' := by
  intro Δ σ ρ hAdm m
  have hΔ := hAdm.ctx
  have h0 := H (Adm.nil hΔ (σ := σ) (ρ := ρ)) (m := m)
  exact ⟨fun h => (h0.1 (h.to_nil hΔ ht hAdm.stage)).of_nil hΔ ht',
    fun h => (h0.2 (h.to_nil hΔ ht' hAdm.stage)).of_nil hΔ ht⟩

theorem SoundTy.of_nil {Γ : List VExpr} {t T : VExpr} {u : VLevel} (ht : [] ⊢ t : T)
    (hT : [] ⊢ T : .sort u) (H : SoundTy [] t T) : SoundTy Γ t T := by
  intro Δ σ ρ hAdm m hm
  have hΔ := hAdm.ctx
  obtain ⟨m', a, hm', hle, ha, hslot⟩ :=
    H (Adm.nil hΔ (σ := σ) (ρ := ρ)) (hm.to_nil hΔ ht hAdm.stage)
  exact ⟨m', a, hm'.of_nil hΔ ht, hle, ha.of_nil hΔ hT, hslot⟩

/-! ## Unfolding

A constant in the table has approximants below its body's typed approximants: this is the
`Interp.const` clause, read in the empty context. So the constant is semantically typed outright
(`soundTy_delta`), and has its body's approximants once the body is semantically typed
(`sound_delta`). -/

/-- A constant in the table is semantically typed by its clause alone. -/
theorem soundTy_delta {Γ : List VExpr} {c : Name} {b : VExpr} {ls : List VLevel} {ci : VConstant}
    (hδ : LModel.δ c = some b) (hi : LModel.env.inducts c = none)
    (hc : LModel.env.constants c = some ci)
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = ci.uvars) :
    SoundTy Γ (.const c ls) (ci.type.instL ls) := by
  obtain ⟨_, hTt⟩ := VEnv.IsDefEq.isType henv (Γ := []) trivial (LModel.δ_typed' hδ hc hls hlen)
  intro Δ σ ρ hAdm m hm
  have hΔ := hAdm.ctx
  cases hm with
  | bot => exact ⟨_, .bot, .bot, .refl TShape.WF.bot, .bot,
      TShape.Named.bot (.bot (.bot (.sort rfl))), Shape.WF.bot_mem⟩
  | const hδ' hi' hb hc' ha hat hs hle =>
    cases hc.symm.trans hc'
    refine ⟨_, _, .const hδ' hi' hb hc ha hat hs (.refl hb.wf), hle, ha.of_nil hΔ hTt, ?_⟩
    rw [LModel.constType_subst hc]; exact hs
  | indConst hT => cases hi.symm.trans hT.inducts
  | ctorConst _ hδ' => cases hδ.symm.trans hδ'
  | recConst _ hδ' => cases hδ.symm.trans hδ'
  | quotConst hq => exact (hq.not_δ quot_mem hδ).elim
  | mkConst hq => exact (hq.not_δ quotMk_mem hδ).elim
  | liftConst hq => exact (hq.not_δ quotLift_mem hδ).elim

theorem sound_delta {Γ : List VExpr} {c : Name} {b : VExpr} {ls : List VLevel} {ci : VConstant}
    {u : VLevel} (hδ : LModel.δ c = some b) (hi : LModel.env.inducts c = none)
    (hc : LModel.env.constants c = some ci)
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = ci.uvars)
    (hty : SoundTy [] (b.instL ls) (ci.type.instL ls))
    (hT : SoundTy [] (ci.type.instL ls) (.sort u)) :
    SoundEq Γ (.const c ls) (b.instL ls) := by
  have hb := LModel.δ_typed' hδ hc hls hlen
  intro Δ σ ρ hAdm m
  have hΔ := hAdm.ctx
  refine ⟨fun h => ?_, fun h => ?_⟩
  · cases h with
    | bot => exact .bot
    | const hδ' _ h _ _ _ _ hle => cases hδ.symm.trans hδ'; exact (h.of_nil hΔ hb).mono hΔ hle
    | indConst hT => cases hi.symm.trans hT.inducts
    | ctorConst _ hδ' => cases hδ.symm.trans hδ'
    | recConst _ hδ' => cases hδ.symm.trans hδ'
    | quotConst hq => exact (hq.not_δ quot_mem hδ).elim
    | mkConst hq => exact (hq.not_δ quotMk_mem hδ).elim
    | liftConst hq => exact (hq.not_δ quotLift_mem hδ).elim
  · have hA := Adm.nil hΔ (σ := σ) (ρ := ρ)
    obtain ⟨m', a, hm', hle, ha, hs⟩ := hty hA (h.to_nil hΔ hb hAdm.stage)
    rw [LModel.constType_subst hc, (closed_of_nil hb).subst_eq Subst.Fixes.zero] at hs
    exact .const hδ hi hm' hc ha (hT.isType hA ha)
      (hs.defeq hΔ ((LModel.δ_unfold' hδ hc hls hlen).symm.weak0 henv)) hle

theorem Interp.const_bot {Δ Γ : List VExpr} {c : Name} {ls : List VLevel} {σ ρ m}
    (hδ : LModel.δ c = none) (hi : LModel.env.inducts c = none)
    (hc : ∀ {d t T c'}, ¬ CtorSpec c d t T c') (hr : ∀ {d j Tj}, ¬ RecSpecG c d j Tj)
    (hq : c ≠ ``Quot ∧ c ≠ ``Quot.mk ∧ c ≠ ``Quot.lift)
    (H : Interp Δ Γ (.const c ls) σ ρ m) : m.2 = .bot := by
  cases H with
  | bot => rfl
  | const hδ' => cases hδ.symm.trans hδ'
  | indConst hT => cases hi.symm.trans hT.inducts
  | ctorConst hs => cases hc hs
  | recConst hs => cases hr hs
  | quotConst => exact absurd rfl hq.1
  | mkConst => exact absurd rfl hq.2.1
  | liftConst => exact absurd rfl hq.2.2

/-- **Definitional unfolding is sound once the body and the type are semantically typed.** A
defining equation `c.{params} ≡ b` of a constant the table reads as `b` equates two terms with
the same approximants. -/
theorem sound_unfold {df : VDefEq} {c : Name} {ci : VConstant} {ls : List VLevel} {u : VLevel}
    (hδ : LModel.δ c = some df.rhs) (hi : LModel.env.inducts c = none)
    (hlhs : df.lhs = .const c (VLevel.params df.uvars))
    (hc : LModel.env.constants c = some ci) (huv : ci.uvars = df.uvars)
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = df.uvars)
    (hty : SoundTy [] (df.rhs.instL ls) (ci.type.instL ls))
    (hT : SoundTy [] (ci.type.instL ls) (.sort u)) :
    SoundEq [] (df.lhs.instL ls) (df.rhs.instL ls) := by
  rw [hlhs]
  simp only [VExpr.instL, VLevel.inst_map_id hlen]
  exact sound_delta hδ hi hc hls (hlen.trans huv.symm) hty hT

/-! ## The iota rules the model proves -/

/-- An iota rule at levels `ls` that the model proves sound (`iota_soundEq`): of a recursor that
eliminates into every sort (`RecSpec`), at a constructor of an informative instance that is not a
structure's with η, or at the only constructor of an instance that is a proposition, whose fields
are proofs or indices (`PropIotaClass`: `Eq`, `HEq`, `True`, `PUnit.{0}`, `And`, `Acc`). -/
def IsC1Iota (df : VDefEq) (ls : List VLevel) : Prop :=
  ∃ rn d j Tj q c, RecSpec rn d j Tj ∧ d.allCtors[q]? = some (j, c) ∧
    df = d.iotaRule d.recLevels d.motiveLevel (VLevel.params d.recUVars) q j c ∧
    LModel.δ rn = none ∧ LModel.env.inducts rn = none ∧ LModel.δ c.name = none ∧
    LModel.env.inducts c.name = none ∧
    ((Univ.mk (d.level.inst (d.recLevels.map (·.inst ls)))).rel = true ∧ ¬IsEtaCtor c.name ∨
      PropIotaClass d j Tj ls c)

theorem IsC1Iota.soundEq {df : VDefEq} {ls : List VLevel} (h : IsC1Iota df ls)
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = df.uvars)
    (hpL : (df.lhs.instL ls).Pinned []) (hpR : (df.rhs.instL ls).Pinned [])
    (htyR : SoundTy [] (df.rhs.instL ls) (df.type.instL ls)) :
    SoundEq [] (df.lhs.instL ls) (df.rhs.instL ls) := by
  obtain ⟨rn, d, j, Tj, q, c, hr, hq, rfl, hδ, hi, hcδ, hci, hcase⟩ := h
  rw [hr.iotaRule_eq] at hlen hpL hpR htyR ⊢
  simp only [instL_lams, instL_foralls', instL_appN, VExpr.instL] at hpL hpR htyR ⊢
  rw [VLevel.inst_map_id hlen] at hpL ⊢
  exact iota_soundEq hr hls hlen hδ hi hq hcδ hci (hcase.imp (fun h => ⟨h.1, .inl h.2⟩) id)
    hpL hpR htyR

/-- A rule whose type is a proposition at levels `ls`, whatever sort it is derived at: both sides
are proofs, so both have only `⊥` (`IsPropRule.soundEq`). The iota rules of a recursor that
eliminates only into `Prop`, and of any recursor at a motive into `Prop`, are such rules. -/
def IsPropRule (df : VDefEq) (ls : List VLevel) : Prop :=
  ∀ u, [] ⊢ df.type.instL ls : .sort u → u ≈ .zero

theorem IsPropRule.soundEq {df : VDefEq} {ls : List VLevel} {u : VLevel} (h : IsPropRule df ls)
    (hu : u.WF LModel.U) (hT : [] ⊢ df.type.instL ls : .sort u)
    (ihT : SoundTy [] (df.type.instL ls) (.sort u))
    (ihL : SoundTy [] (df.lhs.instL ls) (df.type.instL ls))
    (ihR : SoundTy [] (df.rhs.instL ls) (df.type.instL ls)) :
    SoundEq [] (df.lhs.instL ls) (df.rhs.instL ls) := by
  have h0 := h u hT
  have hs : [] ⊢ VExpr.sort u ≡ .sort .zero : .sort (.succ u) := .sortDF hu trivial h0
  have he : SoundEq [] (.sort u) (.sort .zero) := by
    have := Univ.sound h0
    exact fun _ _ _ _ _ => ⟨fun hm => .sort (this ▸ hm.le_sort), fun hm => .sort (this ▸ hm.le_sort)⟩
  have hp := ihT.of_tyEq hs he
  exact (sound_of_bot_at (A := df.type.instL ls) ihL.typedAt
    (fun hAdm _ hm => hm.eq_bot_of_prop hp ihL hAdm)
    (fun hAdm _ hm => hm.eq_bot_of_prop hp ihR hAdm)).1

/-- Two terms typed at a type that is a proposition have only `⊥`. -/
theorem sound_of_proofs {Γ : List VExpr} {t t' T : VExpr} {u : VLevel} (hu : u.WF LModel.U)
    (h0 : u ≈ .zero) (_hT : Γ ⊢ T : .sort u) (ihT : SoundTy Γ T (.sort u))
    (iht : SoundTy Γ t T) (iht' : SoundTy Γ t' T) : SoundEq Γ t t' := by
  have hs : Γ ⊢ VExpr.sort u ≡ .sort .zero : .sort (.succ u) := .sortDF hu trivial h0
  have he : SoundEq Γ (.sort u) (.sort .zero) := by
    have := Univ.sound h0
    exact fun _ _ _ _ _ => ⟨fun hm => .sort (this ▸ hm.le_sort), fun hm => .sort (this ▸ hm.le_sort)⟩
  have hp := ihT.of_tyEq hs he
  exact (sound_of_bot_at (A := T) iht.typedAt
    (fun hAdm _ hm => hm.eq_bot_of_prop hp iht hAdm)
    (fun hAdm _ hm => hm.eq_bot_of_prop hp iht' hAdm)).1

/-- A term with only `⊥` and a proof have the same approximants. -/
theorem sound_of_proof {Γ : List VExpr} {t a T : VExpr} {u : VLevel} (hu : u.WF LModel.U)
    (h0 : u ≈ .zero) (hT : Γ ⊢ T : .sort u) (ihT : SoundTy Γ T (.sort u))
    (ht : ∀ {Δ σ ρ m}, Interp Δ Γ t σ ρ m → m.2 = .bot) (iha : SoundTy Γ a T) :
    SoundEq Γ t a :=
  sound_of_proofs hu h0 hT ihT (.of_bot fun _ _ hm => ht hm) iha

/-! ## The interface -/

/-- **What the core does not prove.** The bodies the unfolding table reads constants as must be
sound as terms of their constants' types (semantically typed, and invariant under equivalent
levels), the declared type of a type former must be semantically its telescope, and
the environment-dependent rules must equate the approximants of their two sides. -/
class LabelledSound [LModel] : Prop where
  body_ty : LModel.δ c = some b → LModel.env.constants c = some ci →
    (∀ l ∈ ls, l.WF LModel.U) → ls.length = ci.uvars →
    SoundTy [] (b.instL ls) (ci.type.instL ls)
  body_levels : LModel.δ c = some b → LModel.env.constants c = some ci →
    (∀ l ∈ ls, l.WF LModel.U) → (∀ l ∈ ls', l.WF LModel.U) → ls.length = ci.uvars →
    List.Forall₂ (· ≈ ·) ls ls' → SoundEq [] (b.instL ls) (b.instL ls')
  /-- A type former's declared type has the approximants of its telescope (`indPi`), and they
  name it: the semantic content of `IndSpec.defeq` and of the type's own typing, which are
  derivations of the environment rather than subderivations. -/
  ind_type : IndSpec s d t T → (∀ l ∈ ls, l.WF LModel.U) → ls.length = d.uvars →
    SoundEq [] (T.type.instL ls) (indPi d T ls) ∧ CodeAt [] (T.type.instL ls)
  /-- A constructor's declared type is its telescope (`ctorPi`), literally or semantically: the
  constructor's counterpart of `ind_type`. -/
  ctor_type : CtorSpec cn d t T c → (∀ l ∈ ls, l.WF LModel.U) → ls.length = d.uvars →
    c.type.instL ls = ctorPi d T c ls ∨
      SoundEq [] (c.type.instL ls) (ctorPi d T c ls) ∧ CodeAt [] (c.type.instL ls)
  /-- `VEnv.IsDefEq.extra`, except the iota rules the model proves. -/
  extra : LModel.env.defeqs df → (∀ l ∈ ls, l.WF LModel.U) → ls.length = df.uvars →
    IsC1Iota df ls ∨ IsPropRule df ls ∨ SoundEq [] (df.lhs.instL ls) (df.rhs.instL ls)
  /-- `VEnv.IsDefEq.projIota`, at a well-formed context. -/
  projIota : ⊢ Γ →
    LModel.env.inducts s = some (d, t) → d.types[t]? = some T → T.ctors = [c] →
    c.fields[k]? = some f → fs[k]? = some a → (∀ l ∈ ls, l.WF LModel.U) → ls.length = d.uvars →
    As.length = d.params.length → fs.length = c.fields.length → I.length = T.indices.length →
    Γ ⊢ .appN (.const c.name ls) (As ++ fs) : .appN (.const s ls) (As ++ I) →
    d.ProjAllowed c ls k →
    Γ ⊢ c.projType ls s k As (.appN (.const c.name ls) (As ++ fs)) : .sort (f.level.inst ls) →
    Γ ⊢ a : c.projType ls s k As (.appN (.const c.name ls) (As ++ fs)) →
    f.level.inst ls ≈ .zero ∨ SoundEq Γ (.proj s k (.appN (.const c.name ls) (As ++ fs))) a
  /-- `VEnv.IsDefEq.projEta`, at a well-formed context. -/
  projEta : ⊢ Γ →
    LModel.env.inducts s = some (d, t) → d.types[t]? = some T → T.ctors = [c] →
    T.indices = [] → d.isRec = false → (∀ l ∈ ls, l.WF LModel.U) → ls.length = d.uvars →
    As.length = d.params.length → (∀ k < c.fields.length, d.ProjAllowed c ls k) →
    Γ ⊢ e : .appN (.const s ls) As →
    Γ ⊢ .appN (.const c.name ls) (As ++ VExpr.projs s c.fields.length e) : .appN (.const s ls) As →
    (∀ u, Γ ⊢ .appN (.const s ls) As : .sort u → u ≈ .zero) ∨
      SoundEq Γ e (.appN (.const c.name ls) (As ++ VExpr.projs s c.fields.length e))

/-- A type former whose declared type is literally its telescope discharges `ind_type`. -/
theorem ind_type_of_eq {s d t T} (hT : IndSpec s d t T) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF LModel.U)
    (h : T.type = .foralls (d.params ++ T.indices) (.sort d.level)) :
    SoundEq [] (T.type.instL ls) (indPi d T ls) ∧ CodeAt [] (T.type.instL ls) := by
  have e : T.type.instL ls = indPi d T ls := by rw [h, instL_foralls']; rfl
  rw [e]
  refine ⟨fun _ _ _ _ _ => .rfl, ?_⟩
  obtain ⟨_, hpi⟩ := hT.pi_defeq hls
  have hty := hpi.hasType.2
  unfold indPi at hty ⊢
  intro Δ σ ρ hAdm m hm
  cases hR : indArgTys d T ls with
  | nil =>
    rw [hR] at hm
    exact TShape.WF.mono hAdm.ctx hm.le_sort ((TShape.WF.sort_iff (k := 0)).2
      ⟨_, rfl, .refl (VEnv.HasType.sort (VLevel.WF.inst hls))⟩)
  | cons R Rs =>
    rw [hR] at hty hm
    obtain ⟨⟨_, hA⟩, ⟨_, hB⟩⟩ := hty.forallE_regular (.inl rfl)
    cases hm with | bot => exact .bot | forallE _ _ hwf _ _ hle
    exact TShape.WF.mono hAdm.ctx hle ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
      .step ((VEnv.IsDefEq.forallEDF hA hB).Lsubst hAdm.ctx hAdm.stage)⟩

/-- A defeq is a **table unfolding** when it is a constant's defining equation and the table reads
that constant as its right side. -/
def IsUnfold (df : VDefEq) : Prop :=
  ∃ c ci, LModel.δ c = some df.rhs ∧ LModel.env.inducts c = none ∧
    df.lhs = .const c (VLevel.params df.uvars) ∧
    LModel.env.constants c = some ci ∧ ci.uvars = df.uvars

/-- `LabelledSound` with the unfolding family of `extra` discharged: a defeq is a table unfolding
or else has to be sound by itself; and a type former's declared type is literally its telescope
or else has to be semantically one. -/
theorem LabelledSound.of_families
    (body_ty : ∀ {c b ci} {ls : List VLevel}, LModel.δ c = some b →
      LModel.env.constants c = some ci → (∀ l ∈ ls, l.WF LModel.U) → ls.length = ci.uvars →
      SoundTy [] (b.instL ls) (ci.type.instL ls))
    (type_ty : ∀ {c b ci} {ls : List VLevel}, LModel.δ c = some b →
      LModel.env.constants c = some ci → (∀ l ∈ ls, l.WF LModel.U) → ls.length = ci.uvars →
      ∃ u, SoundTy [] (ci.type.instL ls) (.sort u))
    (body_levels : ∀ {c b ci} {ls ls' : List VLevel}, LModel.δ c = some b →
      LModel.env.constants c = some ci → (∀ l ∈ ls, l.WF LModel.U) →
      (∀ l ∈ ls', l.WF LModel.U) → ls.length = ci.uvars → List.Forall₂ (· ≈ ·) ls ls' →
      SoundEq [] (b.instL ls) (b.instL ls'))
    (ind_type : ∀ {s d t T} {ls : List VLevel}, IndSpec s d t T → (∀ l ∈ ls, l.WF LModel.U) →
      ls.length = d.uvars →
      T.type = .foralls (d.params ++ T.indices) (.sort d.level) ∨
        SoundEq [] (T.type.instL ls) (indPi d T ls) ∧ CodeAt [] (T.type.instL ls))
    (ctor_type : ∀ {cn d t T c} {ls : List VLevel}, CtorSpec cn d t T c →
      (∀ l ∈ ls, l.WF LModel.U) → ls.length = d.uvars →
      c.type.instL ls = ctorPi d T c ls ∨
        SoundEq [] (c.type.instL ls) (ctorPi d T c ls) ∧ CodeAt [] (c.type.instL ls))
    (extra : ∀ {df} {ls : List VLevel}, LModel.env.defeqs df →
      (∀ l ∈ ls, l.WF LModel.U) → ls.length = df.uvars →
      IsUnfold df ∨ IsC1Iota df ls ∨ IsPropRule df ls ∨
        SoundEq [] (df.lhs.instL ls) (df.rhs.instL ls))
    (projIota : ∀ {Γ s d t T c k f fs a ls As I}, ⊢ Γ →
      LModel.env.inducts s = some (d, t) → d.types[t]? = some T → T.ctors = [c] →
      c.fields[k]? = some f → fs[k]? = some a → (∀ l ∈ ls, l.WF LModel.U) →
      ls.length = d.uvars → As.length = d.params.length → fs.length = c.fields.length →
      I.length = T.indices.length →
      Γ ⊢ .appN (.const c.name ls) (As ++ fs) : .appN (.const s ls) (As ++ I) →
      d.ProjAllowed c ls k →
      Γ ⊢ c.projType ls s k As (.appN (.const c.name ls) (As ++ fs)) : .sort (f.level.inst ls) →
      Γ ⊢ a : c.projType ls s k As (.appN (.const c.name ls) (As ++ fs)) →
      f.level.inst ls ≈ .zero ∨ SoundEq Γ (.proj s k (.appN (.const c.name ls) (As ++ fs))) a)
    (projEta : ∀ {Γ s d t T c ls As e}, ⊢ Γ →
      LModel.env.inducts s = some (d, t) → d.types[t]? = some T → T.ctors = [c] →
      T.indices = [] → d.isRec = false → (∀ l ∈ ls, l.WF LModel.U) → ls.length = d.uvars →
      As.length = d.params.length → (∀ k < c.fields.length, d.ProjAllowed c ls k) →
      Γ ⊢ e : .appN (.const s ls) As →
      Γ ⊢ .appN (.const c.name ls) (As ++ VExpr.projs s c.fields.length e) :
        .appN (.const s ls) As →
      (∀ u, Γ ⊢ .appN (.const s ls) As : .sort u → u ≈ .zero) ∨
        SoundEq Γ e (.appN (.const c.name ls) (As ++ VExpr.projs s c.fields.length e))) :
    LabelledSound where
  body_ty := body_ty
  body_levels := body_levels
  ind_type hT hls hlen := (ind_type hT hls hlen).elim (ind_type_of_eq hT hls) id
  ctor_type := ctor_type
  extra hdf hls hlen := by
    rcases extra hdf hls hlen with ⟨_, _, hδ, hi, hlhs, hc, huv⟩ | h
    · have hlen' := hlen.trans huv.symm
      obtain ⟨_, hT⟩ := type_ty hδ hc hls hlen'
      exact .inr (.inr (sound_unfold hδ hi hlhs hc huv hls hlen (body_ty hδ hc hls hlen') hT))
    · exact h
  projIota := projIota
  projEta := projEta

/-! ## The soundness theorem -/

/-- **A type former is semantically typed at its declared type**: each curried shape is
hereditarily typed at an approximant of its telescope (`indConst_named`), which
`LabelledSound.ind_type` moves to the declared type. -/
theorem soundTy_indConst_of [LabelledSound] {Δ Γ : List VExpr} {c : Name} {ls : List VLevel}
    {d t T} (hT : IndSpec c d t T) (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.uvars)
    {cs : TShape} {dom fcs : List Nat → TShape} (D : IndData Δ c d T ls cs dom fcs)
    {σ ρ} {m : TShape} (hAdm : Adm Δ Γ σ ρ) (hle₀ : m.LE Δ cs) :
    ∃ m' a, Interp Δ Γ (.const c ls) σ ρ m' ∧ m.LE Δ m' ∧
      Interp Δ Γ (T.type.instL ls) σ ρ a ∧
      a.Slot Δ ((T.type.instL ls).subst σ) ((VExpr.const c ls).subst σ) m' := by
  have hΔ := hAdm.ctx
  obtain ⟨heqT, hcode⟩ := LabelledSound.ind_type hT hls hlen
  obtain ⟨a, hci, -, -, hnm⟩ := indConst_named hT hls hlen hΔ D (σ₀ := Subst.dflt) (ρ₀ := ρ)
  have hA0 : Interp Δ [] (T.type.instL ls) Subst.dflt ρ _ := ((heqT (Adm.nil hΔ)).2 hci)
  have hwA := hcode (Adm.nil hΔ) hA0
  obtain ⟨_, hty⟩ := hT.defeq
  have htyT : [] ⊢ T.type.instL ls : _ := hty.hasType.1.instL hls
  have hcl : (T.type.instL ls).ClosedN := closed_of_nil htyT
  rw [hcl.subst_eq Subst.Fixes.zero] at hwA
  refine ⟨_, _, D.interp hT hls hlen (.refl D.wf), hle₀, hA0.of_nil hΔ htyT, hnm, ?_⟩
  show TShape.WF Δ _ ((T.type.instL ls).subst σ)
  rw [hcl.subst_eq Subst.Fixes.zero]; exact hwA

theorem soundTy_indConst [LabelledSound] {Γ : List VExpr} {c : Name} {ls : List VLevel}
    {ci : VConstant} {p} (hi : LModel.env.inducts c = some p)
    (hc : LModel.env.constants c = some ci) : SoundTy Γ (.const c ls) (ci.type.instL ls) := by
  intro Δ σ ρ hAdm m hm
  cases hm with
  | bot => exact ⟨_, .bot, .bot, .refl TShape.WF.bot, .bot,
      TShape.Named.bot (.bot (.bot (.sort rfl))), Shape.WF.bot_mem⟩
  | const _ hi' => cases hi.symm.trans hi'
  | indConst hT hls hlen h4 h5 h6 h7 h8 h9 h10 =>
    cases hc.symm.trans hT.const
    exact soundTy_indConst_of hT hls hlen ⟨h4, h5, h6, h7, h8, h9⟩ hAdm h10
  | ctorConst _ _ hi' => cases hi.symm.trans hi'
  | recConst _ _ hi' => cases hi.symm.trans hi'
  | quotConst hq => cases (hq.inducts _ quot_mem).symm.trans hi
  | mkConst hq => cases (hq.inducts _ quotMk_mem).symm.trans hi
  | liftConst hq => cases (hq.inducts _ quotLift_mem).symm.trans hi

/-- **A constructor is semantically typed at its declared type**: its curried shape is
hereditarily typed at an approximant of its telescope (`ctorConst_named`), which
`LabelledSound.ctor_type` moves to the declared type. -/
theorem soundTy_ctorConst_of [LabelledSound] {Δ Γ : List VExpr} {cn : Name} {ls : List VLevel}
    {d t T c} (hc : CtorSpec cn d t T c) (hδ : LModel.δ cn = none)
    (hi : LModel.env.inducts cn = none) (hls : ∀ l ∈ ls, l.WF LModel.U)
    (hlen : ls.length = d.uvars) {cs : TShape} {dom : List Nat → TShape}
    (hcs : CurriedI (ctorOut cn ls d.params.length (Univ.mk (d.level.inst ls)).rel) Δ [] []
      (ctorArgTys d c ls) cs) (hw : cs.WF Δ)
    (hd : ∀ path pre e, cs.follow path = some (pre ++ [e]) →
      Interp Δ (teleCtx (ctorArgTys d c ls) pre.length) (teleEntry (ctorArgTys d c ls) pre.length)
        (pathStage pre) (pathVal pre) (dom path))
    (hs : ∀ path pre e, cs.follow path = some (pre ++ [e]) →
      (dom path).HasType Δ .type ∧
      (dom path).Slot Δ ((teleEntry (ctorArgTys d c ls) pre.length).subst (pathStage pre))
        e.tm e.inp)
    {dcod : List Nat → TShape}
    (hdc : ∀ path es, cs.follow path = some es → es.length = (ctorArgTys d c ls).length →
      Interp Δ (ctorArgTys d c ls).reverse (.appN (.const T.name ls) (ctorResArgs d c ls))
        (pathStage es) (pathVal es) (dcod path))
    (hsc : ∀ path es, cs.follow path = some es → es.length = (ctorArgTys d c ls).length →
      (dcod path).HasType Δ .type ∧
      (dcod path).Slot Δ ((VExpr.appN (.const T.name ls) (ctorResArgs d c ls)).subst (pathStage es))
        (.appN (.const cn ls) (es.map (·.tm))) (cs.leafOf es))
    {σ ρ} {m : TShape} (hAdm : Adm Δ Γ σ ρ) (hle : m.LE Δ cs) :
    ∃ m' a, Interp Δ Γ (.const cn ls) σ ρ m' ∧ m.LE Δ m' ∧
      Interp Δ Γ (c.type.instL ls) σ ρ a ∧
      a.Slot Δ ((c.type.instL ls).subst σ) ((VExpr.const cn ls).subst σ) m' := by
  have hΔ := hAdm.ctx
  obtain ⟨a, haI, _, haw, han⟩ := ctorConst_named hc hls hlen hΔ hcs hw hd hs hdc hsc
    (σ₀ := Subst.dflt) (ρ₀ := ρ)
  have htyC : [] ⊢ VExpr.const cn ls : c.type.instL ls :=
    .constDF hc.1.const hls hls hlen (forall₂_equiv_refl ls)
  obtain ⟨_, htyT⟩ := htyC.LisType (show ⊢ ([] : List VExpr) from trivial)
  have hcl : (c.type.instL ls).ClosedN := closed_of_nil htyT
  have hI : Interp Δ Γ (.const cn ls) σ ρ cs := .ctorConst hc hδ hi hls hlen hcs hw hd hs hdc hsc (.refl hw)
  refine ⟨cs, ?_⟩
  rcases LabelledSound.ctor_type hc hls hlen with he | ⟨heqT, hcode⟩
  · rw [he]
    obtain ⟨_, hpi⟩ := ctorPi_typed hc hls hlen
    have hclp : (ctorPi d T c ls).ClosedN := closed_of_nil hpi
    refine ⟨a, hI, hle, haI.of_nil hΔ hpi, han, ?_⟩
    rw [hclp.subst_eq Subst.Fixes.zero]; exact haw
  · have hA0 : Interp Δ [] (c.type.instL ls) Subst.dflt ρ a := (heqT (Adm.nil hΔ)).2 haI
    have hwA := hcode (Adm.nil hΔ) hA0
    rw [hcl.subst_eq Subst.Fixes.zero] at hwA
    refine ⟨a, hI, hle, hA0.of_nil hΔ htyT, han, ?_⟩
    rw [hcl.subst_eq Subst.Fixes.zero]; exact hwA

/-- **A recursor is semantically typed at its declared type**, which is literally its
telescope. -/
theorem soundTy_recConst_of {Δ Γ : List VExpr} {rn : Name} {ls : List VLevel} {d j Tj}
    (hr : RecSpecG rn d j Tj) (hδ : LModel.δ rn = none) (hi : LModel.env.inducts rn = none)
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hlen : ls.length = d.recUVars) {cs : TShape}
    {dom dcod : List Nat → TShape} {wq wc wfs} (D : RecData Δ rn d j Tj ls cs dom dcod wq wc wfs)
    {σ ρ} {m : TShape} (hAdm : Adm Δ Γ σ ρ) (hle : m.LE Δ cs) :
    ∃ m' a, Interp Δ Γ (.const rn ls) σ ρ m' ∧ m.LE Δ m' ∧
      Interp Δ Γ ((d.recType d.recLevels d.motiveLevel j Tj).instL ls) σ ρ a ∧
      a.Slot Δ (((d.recType d.recLevels d.motiveLevel j Tj).instL ls).subst σ)
        ((VExpr.const rn ls).subst σ) m' := by
  have hΔ := hAdm.ctx
  obtain ⟨a, haI, _, haw, han⟩ := recConst_named hr hls hlen hΔ D (σ₀ := Subst.dflt) (ρ₀ := ρ)
  rw [recType_instL hr hls hlen]
  obtain ⟨_, hpi⟩ := (hr.const_typed hls hlen).LisType (show ⊢ ([] : List VExpr) from trivial)
  have hclp : (VExpr.foralls (recArgTys d j Tj ls) (recCod d j Tj)).ClosedN := closed_of_nil hpi
  refine ⟨cs, a, D.interp hr hδ hi hls hlen (.refl D.wf), hle, haI.of_nil hΔ hpi, han, ?_⟩
  rw [hclp.subst_eq Subst.Fixes.zero]; exact haw

/-- **`Quot` is semantically typed at its declared type**, which is literally its telescope. -/
theorem soundTy_quotConst_of {Δ Γ : List VExpr} {ls : List VLevel} {u : VLevel} (hq : QuotSpec)
    (hls : ls = [u]) (hu : u.WF LModel.U) {c₀ : TShape}
    (hc₀ : Curried (quotOut ls) Δ [] (quotArgTys ls) c₀) (hw₀ : c₀.WF Δ)
    {σ ρ} {m : TShape} (hAdm : Adm Δ Γ σ ρ) (hle₀ : m.LE Δ c₀) :
    ∃ m' a, Interp Δ Γ (.const ``Quot ls) σ ρ m' ∧ m.LE Δ m' ∧
      Interp Δ Γ (quotConst.type.instL ls) σ ρ a ∧
      a.Slot Δ ((quotConst.type.instL ls).subst σ) ((VExpr.const ``Quot ls).subst σ) m' := by
  have hΔ := hAdm.ctx
  obtain ⟨n, x⟩ := c₀
  have e : quotConst.type.instL ls = .foralls (quotArgTys ls) (.sort u) := by
    subst hls; rw [quotConst_type, instL_foralls']; rfl
  have hci := quotCode_interp hq hls hu _ [] rfl (ρ := ρ) hΔ ArgsEq.nil hw₀ hc₀
  have hnm := quotCode_named hq hls hu _ [] rfl hΔ ArgsEq.nil hw₀ hc₀
  have hwA : TShape.WF Δ (Shape.T (sortCode u [] (quotArgTys ls) x))
      ((VExpr.foralls (quotArgTys ls) (.sort u)).subst Subst.dflt) :=
    quotCode_wf hq hls hu _ [] rfl hΔ ArgsEq.nil hw₀ hc₀
  have htyT := (hq.quot_typed hls hu)
  obtain ⟨_, hpi⟩ := htyT.LisType (show ⊢ ([] : List VExpr) from trivial)
  have hcl : (VExpr.foralls (quotArgTys ls) (.sort u)).ClosedN := closed_of_nil hpi
  rw [e]
  refine ⟨_, _, .quotConst hq hls hu hc₀ hw₀ (.refl hw₀), hle₀, hci.of_nil hΔ hpi, hnm, ?_⟩
  rw [hcl.subst_eq Subst.Fixes.zero]
  rwa [hcl.subst_eq Subst.Fixes.zero] at hwA

/-- **`Quot.mk` is semantically typed at its declared type**, which is literally its
telescope. -/
theorem soundTy_mkConst_of {Δ Γ : List VExpr} {ls : List VLevel} {u : VLevel} (hq : QuotSpec)
    (hls : ls = [u]) (hu : u.WF LModel.U) {cs : TShape} {dom : List Nat → TShape}
    (hcs : CurriedI (mkOut ls (Univ.mk u).rel) Δ [] [] (mkArgTys ls) cs) (hw : cs.WF Δ)
    (hd : ∀ path pre e, cs.follow path = some (pre ++ [e]) →
      Interp Δ (teleCtx (mkArgTys ls) pre.length) (teleEntry (mkArgTys ls) pre.length)
        (pathStage pre) (pathVal pre) (dom path))
    (hs : ∀ path pre e, cs.follow path = some (pre ++ [e]) →
      (dom path).HasType Δ .type ∧
      (dom path).Slot Δ ((teleEntry (mkArgTys ls) pre.length).subst (pathStage pre))
        e.tm e.inp)
    {σ ρ} {m : TShape} (hAdm : Adm Δ Γ σ ρ) (hle : m.LE Δ cs) :
    ∃ m' a, Interp Δ Γ (.const ``Quot.mk ls) σ ρ m' ∧ m.LE Δ m' ∧
      Interp Δ Γ (quotMkConst.type.instL ls) σ ρ a ∧
      a.Slot Δ ((quotMkConst.type.instL ls).subst σ) ((VExpr.const ``Quot.mk ls).subst σ) m' := by
  have hΔ := hAdm.ctx
  have e : quotMkConst.type.instL ls =
      .foralls (mkArgTys ls) (.appN (.const ``Quot ls) [.bvar 2, .bvar 1]) := by
    subst hls; rw [quotMkConst_type, instL_foralls']; rfl
  obtain ⟨a, haI, _, haw, han⟩ := mkConst_named hq hls hu hΔ hcs hw hd hs
    (σ₀ := Subst.dflt) (ρ₀ := ρ)
  obtain ⟨_, hpi⟩ := mkPi_typed hq hls hu
  have hclp := closed_of_nil hpi
  rw [e]
  refine ⟨cs, a, .mkConst hq hls hu hcs hw hd hs (.refl hw), hle, haI.of_nil hΔ hpi, han, ?_⟩
  rw [hclp.subst_eq Subst.Fixes.zero]; exact haw

/-- **`Quot.lift` is semantically typed at its declared type**, which is literally its
telescope. -/
theorem soundTy_liftConst_of {Δ Γ : List VExpr} {ls : List VLevel} {u v : VLevel}
    (hq : QuotSpec) (hls : ls = [u, v]) (hu : u.WF LModel.U) (hv : v.WF LModel.U)
    {cs : TShape} {dom dcod : List Nat → TShape} {wa} (D : LiftData Δ ls u cs dom dcod wa)
    {σ ρ} {m : TShape} (hAdm : Adm Δ Γ σ ρ) (hle : m.LE Δ cs) :
    ∃ m' a, Interp Δ Γ (.const ``Quot.lift ls) σ ρ m' ∧ m.LE Δ m' ∧
      Interp Δ Γ (quotLiftConst.type.instL ls) σ ρ a ∧
      a.Slot Δ ((quotLiftConst.type.instL ls).subst σ) ((VExpr.const ``Quot.lift ls).subst σ)
        m' := by
  have hΔ := hAdm.ctx
  have hl : ∀ l ∈ ls, l.WF LModel.U := by subst hls; simp [hu, hv]
  obtain ⟨a, haI, _, haw, han⟩ := liftConst_named hq hls hl hΔ D (σ₀ := Subst.dflt) (ρ₀ := ρ)
  have e : quotLiftConst.type.instL ls = .foralls (liftArgTys ls) (.bvar 3) := by
    rw [quotLiftConst_type, instL_foralls']; rfl
  rw [e]
  obtain ⟨_, hpi⟩ := (hq.lift_typed hl (by simp [hls])).LisType
    (show ⊢ ([] : List VExpr) from trivial)
  have hclp : (VExpr.foralls (liftArgTys ls) (.bvar 3)).ClosedN := closed_of_nil hpi
  refine ⟨cs, a, D.interp hq hls hu hv (.refl D.wf), hle, haI.of_nil hΔ hpi, han, ?_⟩
  rw [hclp.subst_eq Subst.Fixes.zero]; exact haw

theorem soundTy_ctorConst [LabelledSound] {Γ : List VExpr} {c : Name} {ls : List VLevel}
    {ci : VConstant} (hδ : LModel.δ c = none) (hi : LModel.env.inducts c = none)
    (hc : LModel.env.constants c = some ci) : SoundTy Γ (.const c ls) (ci.type.instL ls) := by
  intro Δ σ ρ hAdm m hm
  cases hm with
  | bot => exact ⟨_, .bot, .bot, .refl TShape.WF.bot, .bot,
      TShape.Named.bot (.bot (.bot (.sort rfl))), Shape.WF.bot_mem⟩
  | const hδ' => cases hδ.symm.trans hδ'
  | indConst hT => cases hi.symm.trans hT.inducts
  | ctorConst hcs hδ' hi' hls hlen hc₀ hw₀ hd hs hdc hsc hle =>
    cases hc.symm.trans hcs.1.const
    exact soundTy_ctorConst_of hcs hδ' hi' hls hlen hc₀ hw₀ hd hs hdc hsc hAdm hle
  | recConst hr hδ' hi' hls hlen h6 h7 h8 h9 h10 h11 h12 h13 h14 =>
    cases hc.symm.trans hr.const
    exact soundTy_recConst_of hr hδ' hi' hls hlen ⟨h6, h7, h8, h9, h10, h11, h12, h13⟩ hAdm h14
  | quotConst hq hls hu hc₀ hw₀ hle₀ =>
    cases hc.symm.trans hq.quotC
    exact soundTy_quotConst_of hq hls hu hc₀ hw₀ hAdm hle₀
  | mkConst hq hls hu hcs hw hd hs hle =>
    cases hc.symm.trans hq.mkC
    exact soundTy_mkConst_of hq hls hu hcs hw hd hs hAdm hle
  | liftConst hq hls hu hv h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
    cases hc.symm.trans hq.liftC
    exact soundTy_liftConst_of hq hls hu hv ⟨h5, h6, h7, h8, h9, h10, h11, h12⟩ hAdm h13

theorem sound_const [LabelledSound] {Γ : List VExpr} {c : Name} {ls ls' : List VLevel}
    {ci : VConstant} {u : VLevel} (hΓ : ⊢ Γ) (hc : LModel.env.constants c = some ci)
    (hls : ∀ l ∈ ls, l.WF LModel.U) (hls' : ∀ l ∈ ls', l.WF LModel.U)
    (hlen : ls.length = ci.uvars) (heq : List.Forall₂ (· ≈ ·) ls ls')
    (_hT : [] ⊢ ci.type.instL ls : .sort u) :
    Sound Γ (.const c ls) (.const c ls') (ci.type.instL ls) := by
  have hlen' : ls'.length = ci.uvars := (Lean4Lean.List.Forall₂.length_eq heq).symm.trans hlen
  -- the interpretation is blind to equivalent levels
  have hrel : ∀ {ls₁ ls₂ : List VLevel}, (∀ l ∈ ls₁, l.WF LModel.U) →
      (∀ l ∈ ls₂, l.WF LModel.U) → ls₁.length = ci.uvars → List.Forall₂ (· ≈ ·) ls₁ ls₂ →
      ∀ {Δ σ ρ m}, Adm Δ Γ σ ρ → Interp Δ Γ (.const c ls₁) σ ρ m →
        Interp Δ Γ (.const c ls₂) σ ρ m :=
    fun h1 h2 hl he _ _ _ _ hAdm h =>
      h.relevel LabelledSound.body_levels hAdm.ctx hΓ hΓ (.id hΓ) (fun _ _ hl => ⟨_, hl⟩)
        hAdm.stage (.constDF hc h1 h1 hl (forall₂_equiv_refl _)) (.const h1 h2 he)
  match hi : LModel.env.inducts c with
  | some _ =>
    exact ⟨fun Δ σ ρ hAdm m => ⟨hrel hls hls' hlen heq hAdm,
      hrel hls' hls hlen' (forall₂_equiv_symm heq) hAdm⟩, soundTy_indConst hi hc, trivial, trivial⟩
  | none =>
  refine ⟨fun Δ σ ρ hAdm m => ⟨hrel hls hls' hlen heq hAdm,
    hrel hls' hls hlen' (forall₂_equiv_symm heq) hAdm⟩, ?_, trivial, trivial⟩
  match hδ : LModel.δ c with
  | none => exact soundTy_ctorConst hδ hi hc
  | some _ => exact soundTy_delta hδ hi hc hls hlen

theorem _root_.Lean4Lean.VEnv.IsDefEqStrong.sound [LabelledSound] {Γ : List VExpr} {t t' A : VExpr}
    (hΓ : ⊢ Γ) (H : LModel.env.IsDefEqStrong LModel.U Γ t t' A) : Sound Γ t t' A := by
  induction H with
  | @symm _ _ _ _ hs ih =>
    have ⟨he, hd, hpL, hpR⟩ := ih hΓ
    exact ⟨he.symm, hd.of_eq hs.defeq he, hpR, hpL⟩
  | trans _ _ ih₁ ih₂ =>
    have ⟨he₁, hd₁, hp₁, _⟩ := ih₁ hΓ
    have ⟨he₂, _, _, hp₂⟩ := ih₂ hΓ
    exact ⟨he₁.trans he₂, hd₁, hp₁, hp₂⟩
  | @defeqDF _ _ _ _ _ _ _ hAB _ ihAB ih =>
    have ⟨heAB, _, _, _⟩ := ihAB hΓ
    have ⟨he, hd, hpL, hpR⟩ := ih hΓ
    exact ⟨he, hd.of_tyEq hAB.defeq heAB, hpL, hpR⟩
  | bvar hl =>
    exact ⟨.refl, .bvar hl, trivial, trivial⟩
  | sortDF h1 _ h3 =>
    have h := Univ.sound h3
    exact ⟨fun _ _ _ _ _ => ⟨fun hm => .sort (h ▸ hm.le_sort), fun hm => .sort (h ▸ hm.le_sort)⟩,
      soundTy_sort h1, trivial, trivial⟩
  | constDF h1 h2 h3 h4 h5 _ h7 => exact sound_const hΓ h1 h2 h3 h4 h5 h7.defeq.hasType.1
  | @appDF _ A u B v f f' a a' _ _ hA hB hff' haa' _ ihA ihB ihf iha ihBinst =>
    have hΓA : ⊢ (A :: _) := ⟨hΓ, _, hA.defeq⟩
    have ⟨hef, hd_ihf, hpf, hpf'⟩ := ihf hΓ
    have ⟨hea, hd_iha, hpa, hpa'⟩ := iha hΓ
    refine ⟨sound_app_eq hff'.defeq haa'.defeq hd_ihf hef hea, ?_,
      ⟨.of_sound hd_ihf haa'.defeq.hasType.1, hpf, hpa⟩,
      ⟨.of_sound (hd_ihf.of_eq hff'.defeq hef) haa'.defeq.hasType.2, hpf', hpa'⟩⟩
    exact sound_app_dom (ihB hΓA).pin hΓ hA.defeq hB.defeq haa'.defeq.hasType.1 hd_iha
      hff'.defeq.hasType.1 hd_ihf (ihBinst hΓ).ty
  | @lamDF _ A A' u B v body body' _ _ hAA' hB _ hbody hbody' ihA ihB _ ihbody ihbody' =>
    have hΓA : ⊢ (A :: _) := ⟨hΓ, _, hAA'.defeq.hasType.1⟩
    have hΓA' : ⊢ (A' :: _) := ⟨hΓ, _, hAA'.defeq.hasType.2⟩
    have ⟨heA, hd_ihA, hpA, hpA'⟩ := ihA hΓ
    refine ⟨sound_lam_eq hAA'.defeq heA hd_ihA (ihbody hΓA).eq (ihbody' hΓA').eq, ?_,
      ⟨hd_ihA.isTypeAt hAA'.defeq.hasType.1, hpA, (ihbody hΓA).pin⟩,
      ⟨(hd_ihA.of_eq hAA'.defeq heA).isTypeAt hAA'.defeq.hasType.2, hpA', (ihbody' hΓA').pin'⟩⟩
    exact sound_lam_dom hΓ hAA'.defeq.hasType.1 hB.defeq hbody.defeq.hasType.1 hd_ihA
      (ihB hΓA).ty (ihbody hΓA).ty
  | forallEDF hu hv hAA' hB hB' ihA ihB ihB' =>
    have ⟨heA, hd_ihA, hpA, hpA'⟩ := ihA hΓ
    have ⟨heB, hd_ihB, hpB, _⟩ := ihB ⟨hΓ, _, hAA'.defeq.hasType.1⟩
    have ⟨heB', _, _, hpB'⟩ := ihB' ⟨hΓ, _, hAA'.defeq.hasType.2⟩
    refine ⟨sound_forallE_eq hAA'.defeq hB.defeq hB'.defeq heA hd_ihA heB heB', ?_,
      ⟨hd_ihA.isTypeAt hAA'.defeq.hasType.1, hpA, hpB⟩,
      ⟨(hd_ihA.of_eq hAA'.defeq heA).isTypeAt hAA'.defeq.hasType.2, hpA', hpB'⟩⟩
    exact .of_sort (sound_forallE_typedAt hd_ihA hd_ihB hAA'.defeq.hasType.1)
      (.forallE hAA'.defeq.hasType.1 hB.defeq.hasType.1) ⟨hu, hv⟩
  | @beta _ A u B v e e' _ _ hA hB hbe he' _ _ ihA ihB ihe ihe' _ ihrhs =>
    have hΓA : ⊢ (A :: _) := ⟨hΓ, _, hA.defeq⟩
    have heq := sound_beta (ihe hΓA).pin hΓ hA.defeq hbe.defeq he'.defeq (ihA hΓ).ty (ihe' hΓ).ty
    have hraw : _ ⊢ .app (.lam A e) e' ≡ e.inst e' : B.inst e' :=
      VEnv.IsDefEq.beta hbe.defeq he'.defeq
    have hlam := sound_lam_dom hΓ hA.defeq hB.defeq hbe.defeq (ihA hΓ).ty (ihB hΓA).ty (ihe hΓA).ty
    refine ⟨heq, (ihrhs hΓ).ty.of_eq hraw.symm heq.symm, ?_, (ihrhs hΓ).pin⟩
    exact ⟨.of_sound hlam he'.defeq, ⟨(ihA hΓ).ty.isTypeAt hA.defeq, (ihA hΓ).pin, (ihe hΓA).pin⟩,
      (ihe' hΓ).pin⟩
  | @eta _ A u B v e _ _ hA _ _ he he' _ ihA _ _ ihe ihe' _ =>
    have hΓA : ⊢ (A :: _) := ⟨hΓ, _, hA.defeq⟩
    have heq : SoundEq _ (.lam A (.app e.lift (.bvar 0))) e := fun Δ σ ρ hAdm m =>
      ⟨fun h => sound_eta_to hΓ hA.defeq he.defeq (ihe hΓ).ty hAdm h,
        fun h => sound_eta_of hΓ hA.defeq (ihe hΓ).ty hAdm h⟩
    have hraw : _ ⊢ .lam A (.app e.lift (.bvar 0)) ≡ e : .forallE A B := .eta he.defeq
    refine ⟨heq, (ihe hΓ).ty.of_eq hraw.symm heq.symm, ?_, (ihe hΓ).pin⟩
    exact ⟨(ihA hΓ).ty.isTypeAt hA.defeq, (ihA hΓ).pin,
      ⟨.of_sound (ihe' hΓA).ty (.bvar .zero), (ihe' hΓA).pin, trivial⟩⟩
  | proofIrrel _ _ _ ih₁ ih₂ ih₃ =>
    refine and_pinned (sound_of_bot_at (ih₂ hΓ).ty.typedAt ?_ ?_) (ih₂ hΓ).pin (ih₃ hΓ).pin
      (.of_bot ?_)
    · intro _ _ _ hAdm _ h
      exact h.eq_bot_of_prop (ih₁ hΓ).ty (ih₂ hΓ).ty hAdm
    · intro _ _ _ hAdm _ h
      exact h.eq_bot_of_prop (ih₁ hΓ).ty (ih₃ hΓ).ty hAdm
    intro _ _ _ hAdm _ h
    exact h.eq_bot_of_prop (ih₁ hΓ).ty (ih₂ hΓ).ty hAdm
  | @extra df ls _ _ h1 h2 h3 h4 h5 h6 h7 _ _ ihT ihL ihR ihl ihr =>
    have heq : SoundEq [] (df.lhs.instL ls) (df.rhs.instL ls) := by
      rcases LabelledSound.extra h1 h2 h3 with hc | hc | h
      · exact hc.soundEq h2 h3 (ihL trivial).pin (ihR trivial).pin (ihR trivial).ty
      · exact hc.soundEq h4 h5.defeq (ihT trivial).ty (ihL trivial).ty (ihR trivial).ty
      · exact h
    exact ⟨heq.of_nil h6.defeq h7.defeq, (ihl hΓ).ty, (ihl hΓ).pin, (ihr hΓ).pin⟩
  | projDF h1 h2 h3 h4 h5 h6 h7 h8 _ _ _ _ _ _ he hPT _ ihe ihPT =>
    exact sound_projDF hΓ h1 ((List.getOpt_eq_getElem? _ _).symm.trans h2) h3
      ((List.getOpt_eq_getElem? _ _).symm.trans h4) h5 h6 h7 h8 he.defeq hPT.defeq (ihe hΓ) (ihPT hΓ)
  | projIota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ h12 h13 _ h15 h16 h17 _ ihX ihP iha =>
    have h2' := (List.getOpt_eq_getElem? _ _).symm.trans h2
    have h4' := (List.getOpt_eq_getElem? _ _).symm.trans h4
    have h5' := (List.getOpt_eq_getElem? _ _).symm.trans h5
    have hty := soundTy_proj hΓ h1 h2' h3 h4' h6 h7 h8 h10 h15.defeq h16.defeq (ihX hΓ).ty
      (ihP hΓ).ty (ihP hΓ).pin
    refine ⟨?_, hty, (ihX hΓ).pin, (iha hΓ).pin⟩
    rcases LabelledSound.projIota hΓ h1 h2' h3 h4' h5' h6 h7 h8 h9 h10 h15.defeq h13 h16.defeq
      h17.defeq with h0 | h
    · exact sound_of_proofs h12 h0 h16.defeq (ihP hΓ).ty hty (iha hΓ).ty
    · exact h
  | projEta h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hT he hr ihT ihe ihr =>
    refine ⟨?_, (ihe hΓ).ty, (ihe hΓ).pin, (ihr hΓ).pin⟩
    rcases LabelledSound.projEta hΓ h1 ((List.getOpt_eq_getElem? _ _).symm.trans h2) h3 h4 h5 h6 h7 h8 h9 he.defeq hr.defeq with h0 | h
    · exact sound_of_proofs h10 (h0 _ hT.defeq) hT.defeq (ihT hΓ).ty (ihe hΓ).ty (ihr hΓ).ty
    · exact h

theorem _root_.Lean4Lean.VEnv.IsDefEq.sound [LabelledSound] {Γ : List VExpr} {t t' A : VExpr}
    (hΓ : ⊢ Γ) (H : Γ ⊢ t ≡ t' : A) : Sound Γ t t' A :=
  (H.strong henv hΓ).sound hΓ

end Lean4Lean.Labelled
